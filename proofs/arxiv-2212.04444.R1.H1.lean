import OMAReductions.R_arxiv_2212_04444_R1

/-!
# Strict increase of the first planar transition exponents

For the initial three comparisons use the triangle, a five-vector
competitor, and a uniform deletion estimate starting at size nine.
The averaged deletion preserves an explicit positive margin in the smaller
potential. Shifting the exponent by a small amount proves strict increase.
A two-moment tangent bound makes one 373-leaf certificate sufficient.
This proves H1 directly, including strictness, without any later reduction.

Derived from our standalone proof:
https://github.com/mikkolaaks0/open-math-agents/blob/19a0030f5931767914c45bb395155e7ef33f7cdd/research-appendices/PlanarFrameTransition/PlanarFrameConjecture.lean
Earlier bounds: https://github.com/lefttosolve2/open-math-agents/pull/247596
-/


section

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology

namespace FrameTransition

-- Core
private noncomputable def momentX {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ((X i 0)^2 - (X i 1)^2)

private noncomputable def momentY {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, 2 * X i 0 * X i 1

namespace FrameCore

private def x₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  (X i 0)^2 - (X i 1)^2

private def y₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  2 * X i 0 * X i 1

private def dot {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  X i 0 * X j 0 + X i 1 * X j 1

private def dot₂ {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  x₂ X i * x₂ X j + y₂ X i * y₂ X j

private theorem unit {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (X i 0)^2 + (X i 1)^2 = 1 := by
  simpa only [Fin.sum_univ_two] using hX i

private theorem unit₂ {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (x₂ X i)^2 + (y₂ X i)^2 = 1 := by
  calc
    _ = ((X i 0)^2 + (X i 1)^2)^2 := by unfold x₂ y₂; ring
    _ = _ := by rw [unit hX i]; norm_num

private theorem dot_sq_le_one {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot X i j ^ 2 ≤ 1 := by
  let c := X i 0 * X j 1 - X i 1 * X j 0
  calc
    _ ≤ dot X i j ^ 2 + c^2 := le_add_of_nonneg_right (sq_nonneg c)
    _ = ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by unfold dot c; ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private theorem dot₂_eq {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j = 2 * dot X i j ^ 2 - 1 := by
  calc
    _ = 2 * dot X i j ^ 2 - ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by
      unfold dot₂ dot x₂ y₂
      ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private noncomputable def momentSq {N : ℕ} (X : Configuration N) : ℝ :=
  momentX X ^ 2 + momentY X ^ 2

private noncomputable def defectSum {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2)

private theorem defectSum_nonneg {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    0 ≤ defectSum X := by
  unfold defectSum
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dot_sq_le_one hX i j))

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

/-- Every list of an odd number of sign choices has a nonzero signed sum.
Replacing bounded real numbers by their signs bounds the loss in their first moment. -/
private theorem odd_sign_defect (k : ℕ) (d : Fin (2*k+1) → ℝ)
    (hd : ∀ j, (d j)^2 ≤ 1) : 1 - (∑ j, d j)^2 ≤ 2 * ∑ j, (1 - (d j)^2) := by
  classical
  let bit (j : Fin (2*k+1)) : ℤ := if 0 ≤ d j then 1 else 0
  let sign (j : Fin (2*k+1)) : ℤ := 2 * bit j - 1
  let σ (j : Fin (2*k+1)) : ℝ := sign j
  have hcount : (∑ j, sign j) = 2 * (∑ j, bit j) - ((2*k+1 : ℕ) : ℤ) := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsign : 1 ≤ |∑ j, σ j| := by
    have hne : (∑ j, sign j) ≠ 0 := by
      intro hz
      push_cast at hcount
      omega
    have h : (1 : ℤ) ≤ |∑ j, sign j| := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    change (1 : ℝ) ≤ |∑ j, (sign j : ℝ)|
    exact_mod_cast h
  have herror (j : Fin (2*k+1)) : |σ j - d j| ≤ 1 - (d j)^2 := by
    have ha : |d j| ≤ 1 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
    have hs : (d j)^2 ≤ |d j| := by
      nlinarith [sq_abs (d j), mul_nonneg (abs_nonneg (d j)) (sub_nonneg.mpr ha)]
    by_cases h : 0 ≤ d j
    · have h' : d j ≤ 1 := abs_le.mp ha |>.2
      have hσ : σ j = 1 := by norm_num [σ, sign, bit, h]
      rw [hσ, abs_of_nonneg (sub_nonneg.mpr h')]
      rw [abs_of_nonneg h] at hs
      linarith
    · have h' : -1 ≤ d j := abs_le.mp ha |>.1
      have hσ : σ j = -1 := by simp [σ, sign, bit, h]
      rw [hσ, abs_of_nonpos (by linarith : -1 - d j ≤ 0)]
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  have herr := (Finset.abs_sum_le_sum_abs (fun j => σ j - d j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ => herror j)
  rw [Finset.sum_sub_distrib] at herr
  have htri : |∑ j, σ j| ≤ |(∑ j, σ j) - ∑ j, d j| + |∑ j, d j| := by
    calc
      _ = |((∑ j, σ j) - (∑ j, d j)) + ∑ j, d j| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have habs : 1 - |∑ j, d j| ≤ ∑ j, (1 - (d j)^2) := by linarith
  nlinarith only [habs, sq_abs (∑ j, d j), sq_nonneg (|∑ j, d j| - 1)]

private theorem defect_estimate (k : ℕ) {X : Configuration (2*k+1)} (hX : UnitConfiguration X) :
    ((2*k+1 : ℕ) : ℝ) * (1 - momentSq X) ≤ 8 * defectSum X := by
  have hrow (i : Fin (2*k+1)) :
      1 - momentSq X ≤ 8 * ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2) := by
    have hs (j : Fin (2*k+1)) : (dot₂ X i j)^2 ≤ 1 := by
      rw [dot₂_eq hX]
      nlinarith only [dot_sq_le_one hX i j, sq_nonneg (dot X i j),
        mul_nonneg (sq_nonneg (dot X i j)) (sub_nonneg.mpr (dot_sq_le_one hX i j))]
    have hproj : (∑ j, dot₂ X i j)^2 ≤ momentSq X := by
      rw [sum_dot₂]
      let c := x₂ X i * momentY X - y₂ X i * momentX X
      calc
        _ ≤ (x₂ X i * momentX X + y₂ X i * momentY X)^2 + c^2 :=
          le_add_of_nonneg_right (sq_nonneg c)
        _ = ((x₂ X i)^2 + (y₂ X i)^2) * momentSq X := by unfold c momentSq; ring
        _ = _ := by rw [unit₂ hX i, one_mul]
    have hpoly (j : Fin (2*k+1)) :
        1 - (dot₂ X i j)^2 = 4 * (dot X i j ^ 2 * (1 - dot X i j ^ 2)) := by
      rw [dot₂_eq hX]
      ring
    have h := odd_sign_defect k (dot₂ X i) hs
    simp_rw [hpoly, ← Finset.mul_sum] at h
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*k+1)))) fun i _ => hrow i
  simpa only [defectSum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

private noncomputable def total (p : ℝ) {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, Real.rpow |dot X i j| p

private theorem potential_add_card (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) : framePotential p X + (N : ℝ) = total p X := by
  have hc : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
  unfold framePotential total
  simp only [Fin.sum_univ_two]
  change (∑ i, ∑ j ∈ Finset.univ.erase i, Real.rpow |dot X i j| p) + (N : ℝ) =
    ∑ i, ∑ j, Real.rpow |dot X i j| p
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : Real.rpow |dot X i i| p = 1 := by
    have h : dot X i i = 1 := by
      unfold dot
      rw [← pow_two, ← pow_two, unit hX i]
    rw [h, abs_one]
    exact Real.one_rpow _
  rw [← hdiag]
  exact Finset.sum_erase_add _ _ hi

private theorem dot_rpow_two {N : ℕ} (X : Configuration N) (i j : Fin N) :
    Real.rpow |dot X i j| 2 = dot X i j ^ 2 := by
  calc
    _ = |dot X i j| ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ = _ := sq_abs _

private theorem total_two {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    total 2 X = ((N : ℝ)^2 + momentSq X) / 2 := by
  have hpow (i j : Fin N) : Real.rpow |dot X i j| 2 = (1 + dot₂ X i j) / 2 := by
    rw [dot_rpow_two, dot₂_eq hX]
    ring
  have hterm (i : Fin N) :
      (∑ j, Real.rpow |dot X i j| 2) = ((N : ℝ) + ∑ j, dot₂ X i j) / 2 := by
    simp only [hpow, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [total, hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sum_dot₂]
  simp [nsmul_eq_mul, pow_two]

private theorem power_gain (t p : ℝ) (ht : 0 ≤ t) (htsq : t^2 ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 2) : t^2 + ((2-p)/2) * (t^2 * (1-t^2)) ≤ Real.rpow t p := by
  by_cases hz : t = 0
  · simp [hz, Real.zero_rpow hp.ne']
  have ha : 0 < t^2 := (sq_pos_of_pos (lt_of_le_of_ne ht (Ne.symm hz)))
  let δ : ℝ := (2-p)/2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hb : (t^2 : ℝ) ^ δ ≤ 1 - δ * (1-t^2) := by
    have h := rpow_one_add_le_one_add_mul_self (s := t^2 - 1)
      (by linarith only [sq_nonneg t]) hδ₀ hδ₁
    rw [show 1 + (t^2 - 1) = t^2 by ring] at h
    convert h using 1 <;> ring
  have haq : t^2 ≤ (t^2 : ℝ) ^ (p/2) := by
    calc
      _ = (t^2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha htsq (by linarith)
  have hfactor : (t^2 : ℝ) ^ (p/2) * (t^2 : ℝ) ^ δ = t^2 := by
    rw [← Real.rpow_add ha, show p/2 + δ = 1 by unfold δ; ring, Real.rpow_one]
  have hg := mul_le_mul haq (show δ * (1-t^2) ≤ 1 - (t^2 : ℝ)^δ by linarith)
    (mul_nonneg hδ₀ (sub_nonneg.mpr htsq)) (Real.rpow_nonneg ha.le _)
  have hr : (t^2 : ℝ) ^ (p/2) * (1 - (t^2 : ℝ) ^ δ) =
      (t^2 : ℝ) ^ (p/2) - t^2 := by rw [mul_sub, mul_one, hfactor]
  rw [hr] at hg
  have hpow : (t^2 : ℝ) ^ (p/2) = Real.rpow t p := by
    rw [← Real.rpow_natCast_mul ht 2]
    congr 1 <;> push_cast <;> ring
  rw [hpow] at hg
  dsimp [δ] at hg
  calc
    _ = t^2 + t^2 * ((2-p)/2 * (1-t^2)) := by ring
    _ ≤ t^2 + (Real.rpow t p - t^2) := add_le_add_right hg _
    _ = _ := by ring

private theorem total_gain (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) (hp : 0 < p) (hp' : p ≤ 2) :
    total 2 X + ((2-p)/2) * defectSum X ≤ total p X := by
  have h (i j : Fin N) :
      Real.rpow |dot X i j| 2 + ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2))
        ≤ Real.rpow |dot X i j| p := by
    have hterm := power_gain |dot X i j| p (abs_nonneg _) (by rw [sq_abs]; exact dot_sq_le_one hX i j) hp hp'
    rw [sq_abs] at hterm
    simpa only [dot_rpow_two] using hterm
  have hsum : (∑ i, ∑ j, (Real.rpow |dot X i j| 2 +
      ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2)))) ≤ total p X := by
    unfold total
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simpa only [total, defectSum, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end FrameCore

-- Upper
private theorem axis_pointX (k : ℕ) (i : Fin (2*k+1)) :
    (repeatedAxes k i 0)^2 - (repeatedAxes k i 1)^2 =
      (if i.val ≤ k then (1:ℝ) else -1) := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_pointY (k : ℕ) (i : Fin (2*k+1)) :
    2 * repeatedAxes k i 0 * repeatedAxes k i 1 = 0 := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_unit (k : ℕ) : UnitConfiguration (repeatedAxes k) := by
  intro i
  by_cases h : i.val ≤ k <;> simp [repeatedAxes, h]

private theorem axis_momentX (k : ℕ) : momentX (repeatedAxes k) = 1 := by
  unfold momentX
  simp_rw [axis_pointX]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ k then (1:ℝ) else -1)]
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add]
  have hl (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (if i ≤ k then (1:ℝ) else -1) = 1 :=
    if_pos (by have := Finset.mem_range.mp hi; omega)
  have hr (i : ℕ) : ¬ k+1+i ≤ k := by omega
  rw [Finset.sum_congr rfl hl]
  simp [hr, nsmul_eq_mul]

private theorem axis_momentY (k : ℕ) : momentY (repeatedAxes k) = 0 := by
  simp [momentY,axis_pointY]

private theorem axis_power (k : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes k) = framePotential 2 (repeatedAxes k) := by
  unfold framePotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;>
    simp [repeatedAxes, hi, hj, Real.zero_rpow hp.ne']

private theorem tight_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (2*k+1), UnitConfiguration X ∧ momentX X = 0 ∧ momentY X = 0 := by
  let a : Fin (2*k+1) := ⟨0,by omega⟩
  let b : Fin (2*k+1) := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have ha : a.val ≤ k := by simp [a]
  have hb : b.val ≤ k := by simpa [b] using hk
  let X : Configuration (2*k+1) := fun i c =>
    if i = a then (if c = 0 then Real.sqrt 3 / 2 else 1/2)
    else if i = b then (if c = 0 then Real.sqrt 3 / 2 else -(1/2))
    else repeatedAxes k i c
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx (i : Fin (2*k+1)) : (X i 0)^2-(X i 1)^2 =
      ((repeatedAxes k i 0)^2-(repeatedAxes k i 1)^2) -
      (if i=a then (1/2:ℝ) else 0) - (if i=b then (1/2:ℝ) else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab,axis_pointX,ha] <;> nlinarith only [sq]
    by_cases h' : i=b
    · subst i; simp [X,hab.symm,axis_pointX,hb] <;> nlinarith only [sq]
    · simp [X,h,h']
  have hy (i : Fin (2*k+1)) : 2*X i 0*X i 1 =
      (if i=a then Real.sqrt 3/2 else 0) - (if i=b then Real.sqrt 3/2 else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab] <;> ring
    by_cases h' : i=b
    · subst i; simp [X,hab.symm] <;> ring
    · simp [X,h,h',axis_pointY]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = a
    · subst i; simp [X,Fin.sum_univ_two] <;> nlinarith only [sq]
    by_cases h' : i = b
    · subst i; simp [X,hab.symm,Fin.sum_univ_two] <;> nlinarith only [sq]
    · simpa only [X, if_neg h, if_neg h'] using axis_unit k i
  · unfold momentX
    simp_rw [hx]
    simp only [Finset.sum_sub_distrib]
    have haxis := axis_momentX k
    simp only [momentX, Finset.sum_sub_distrib] at haxis
    rw [haxis]
    simp <;> ring
  · unfold momentY
    simp_rw [hy]
    simp [Finset.sum_sub_distrib]

private theorem transition_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 - 8 / (((2*k+1 : ℕ) : ℝ)) ≤ transition k ∧ transition k ≤ 2 := by
  let S : Set ℝ := {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}
  change _ ≤ sSup S ∧ sSup S ≤ _
  let N : ℝ := ((2*k+1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have axis₂ : framePotential 2 (repeatedAxes k) + N = (N^2+1) / 2 := by
    rw [FrameCore.potential_add_card 2 (axis_unit k), FrameCore.total_two (axis_unit k)]
    simp [FrameCore.momentSq, axis_momentX, axis_momentY, N]
  have hupper : ∀ b ∈ S, b ≤ 2 := by
    intro b hb
    by_contra! h
    obtain ⟨X, hX, hx, hy⟩ := tight_exists k hk
    have hX₂ : framePotential 2 X + N = N^2/2 := by
      rw [FrameCore.potential_add_card 2 hX, FrameCore.total_two hX]
      simp [FrameCore.momentSq, hx, hy, N]
    have hle := hb 2 (by norm_num) h X hX
    linarith only [axis₂, hX₂, hle]
  have hmem : 2 - 8/N ∈ S := by
    intro p hp hlim X hX
    have hp₂ : p ≤ 2 := by linarith [div_nonneg (show (0:ℝ) ≤ 8 by norm_num) hN.le]
    have hδ : 4/N ≤ (2-p)/2 := by
      linarith only [hlim, show 8/N = 2*(4/N) by ring]
    have hd := FrameCore.defectSum_nonneg hX
    have hpairs : N * (1 - FrameCore.momentSq X) ≤ 8 * FrameCore.defectSum X :=
      FrameCore.defect_estimate k hX
    have hg : (1 - FrameCore.momentSq X) / 2 ≤ ((2-p)/2) * FrameCore.defectSum X := by
      calc
        _ ≤ (4 * FrameCore.defectSum X) / N := by
          apply (le_div_iff₀ hN).2
          nlinarith only [hpairs]
        _ = (4/N) * FrameCore.defectSum X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hδ hd
    have hX₂ : FrameCore.total 2 X = (N^2 + FrameCore.momentSq X)/2 :=
      FrameCore.total_two hX
    have hXₚ : framePotential p X + N = FrameCore.total p X :=
      FrameCore.potential_add_card p hX
    rw [axis_power k hp]
    linarith only [hg, FrameCore.total_gain p hX hp hp₂, hX₂, hXₚ, axis₂]
  exact ⟨le_csSup ⟨2, hupper⟩ hmem, csSup_le ⟨2 - 8/N, hmem⟩ hupper⟩


-- Three
private def goodCutoffs (k : ℕ) : Set ℝ :=
  {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}

private theorem zero_good (k : ℕ) : 0 ∈ goodCutoffs k := by
  intro p hp hlt
  exact (not_lt_of_ge hp.le hlt).elim

private theorem three_strict_upper : transition 1 < 8/5 := by
  let Y : Configuration 3 := ![![1, 0], ![1/2, Real.sqrt 3/2], ![-(1/2), Real.sqrt 3/2]]
  have hsqrt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hY : UnitConfiguration Y := by
    intro i
    fin_cases i <;> norm_num [Y, Fin.sum_univ_two] <;> nlinarith only [hsqrt]
  have hdot (i j : Fin 3) (hne : i ≠ j) : |FrameCore.dot Y i j| = 1/2 := by
    fin_cases i <;> fin_cases j
    all_goals try exact (hne rfl).elim
    all_goals
      have h : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3/4 := by nlinarith only [hsqrt]
      norm_num [FrameCore.dot, Y, h]
  -- Since 3^17 < 2^27, this competitor already wins below 8/5.
  let p : ℝ := 27/17
  let b : ℝ := Real.rpow (1/2 : ℝ) p
  have hb : b^17 = (1/2 : ℝ)^27 := by
    calc
      b^17 = ((1/2 : ℝ)^p) ^ ((17 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (1/2 : ℝ) ^ (p*((17 : ℕ) : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = _ := by
        have h : p * ((17 : ℕ) : ℝ) = ((27 : ℕ) : ℝ) := by norm_num [p]
        rw [h, Real.rpow_natCast]
  have hbs : b < 1/3 := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) h 17
    rw [hb] at hpow
    norm_num at hpow
  have hrows (i : Fin 3) :
      (∑ j ∈ Finset.univ.erase i, Real.rpow |∑ c : Fin 2, Y i c * Y j c| p) = 2*b := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, b := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Fin.sum_univ_two]
        change Real.rpow |FrameCore.dot Y i j| p = b
        rw [hdot i j (Finset.mem_erase.mp hj).1.symm]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  have hy : framePotential p Y = 6*b := by
    unfold framePotential
    simp only [hrows, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num <;> ring
  have haxes : framePotential p (repeatedAxes 1) = 2 := by
    rw [axis_power 1 (by norm_num [p])]
    have h := (FrameCore.potential_add_card 2 (axis_unit 1)).trans
      (FrameCore.total_two (axis_unit 1))
    norm_num [FrameCore.momentSq, axis_momentX, axis_momentY] at h
    linarith only [h]
  apply lt_of_le_of_lt ?_ (show p < (8 : ℝ)/5 by norm_num [p])
  change sSup (goodCutoffs 1) ≤ p
  refine csSup_le ⟨0, zero_good 1⟩ ?_
  intro q hq
  by_contra! hpq
  have hopt := hq p (by norm_num [p]) hpq Y hY
  linarith only [hopt, haxes, hy, hbs]



private theorem potential_antitone {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : framePotential q X ≤ framePotential p X := by
  unfold framePotential
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Fin.sum_univ_two]
  change Real.rpow |FrameCore.dot X i j| q ≤ Real.rpow |FrameCore.dot X i j| p
  have hb : |FrameCore.dot X i j| ≤ 1 := by
    nlinarith [sq_abs (FrameCore.dot X i j), abs_nonneg (FrameCore.dot X i j),
      FrameCore.dot_sq_le_one hX i j]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hb hp hpq

private theorem good_bounded (k : ℕ) (hk : 1 ≤ k) : BddAbove (goodCutoffs k) := by
  refine ⟨2, ?_⟩
  intro q hq
  by_contra! hq₂
  obtain ⟨X, hX, hx, hy⟩ := tight_exists k hk
  have hle := hq 2 (by norm_num) hq₂ X hX
  have ha := (FrameCore.potential_add_card 2 (axis_unit k)).trans (FrameCore.total_two (axis_unit k))
  have hb := (FrameCore.potential_add_card 2 hX).trans (FrameCore.total_two hX)
  simp [FrameCore.momentSq, axis_momentX, axis_momentY] at ha
  simp [FrameCore.momentSq, hx, hy] at hb
  linarith only [ha, hb, hle]

-- ScalarFive
private theorem five_root_data (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 ≤ b ∧ b^5 = a ∧ b^4 = a^(4/5 : ℝ) := by
  refine ⟨a^(1/5 : ℝ), Real.rpow_nonneg ha _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast ha]
    norm_num
  · rw [← Real.rpow_mul_natCast ha]
    norm_num

private theorem five_power_gain (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a*(1-a)/5 + (3/25)*a*(1-a)^2 ≤ a^(4/5 : ℝ)-a := by
  obtain ⟨b,hb,h5,h4⟩ := five_root_data a ha
  have hb1 : b ≤ 1 := by
    by_contra! h
    have hp : (1 : ℝ)^5 < b^5 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    rw [h5] at hp
    norm_num at hp
    linarith
  have hdiff : 0 ≤ 1-b := sub_nonneg.mpr hb1
  rw [← h4,← h5]
  apply sub_nonneg.mp
  calc
    0 ≤ b^4*(1-b)^3*(25+42*b+51*b^2+52*b^3+45*b^4+30*b^5+18*b^6+9*b^7+3*b^8)/25 := by
      positivity
    _ = _ := by ring

private theorem five_power_gain_small (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/10) :
    a/2 ≤ a^(4/5 : ℝ)-a := by
  obtain ⟨b,hb,h5,h4⟩ := five_root_data a ha
  have hb' : b ≤ 2/3 := by
    by_contra! h
    have hp : (2/3 : ℝ)^5 ≤ b^5 := pow_le_pow_left₀ (by norm_num) h.le 5
    rw [h5] at hp
    norm_num at hp
    linarith
  rw [← h4,← h5]
  apply sub_nonneg.mp
  calc
    0 ≤ b^4*(1-3/2*b) := mul_nonneg (by positivity) (by linarith)
    _ = _ := by ring

-- FiveDefs
open FrameCore

private noncomputable def fiveB (X : Configuration 5) : ℝ :=
  ∑ i, ∑ j, (1 - dot₂ X i j ^ 2)

private theorem five_sep (a b : Fin 5 → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem five_cube_nonneg (X : Configuration 5) :
    0 ≤ ∑ i, ∑ j, (dot₂ X i j)^3 := by
  let a := x₂ X
  let b := y₂ X
  have h (i j : Fin 5) : (dot₂ X i j)^3 =
      (a i)^3*(a j)^3 + 3*((a i^2*b i)*(a j^2*b j)) +
      3*((a i*b i^2)*(a j*b j^2)) + (b i)^3*(b j)^3 := by
    change (a i*a j+b i*b j)^3 = _
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, (a i)^3), sq_nonneg (∑ i, (a i)^2*b i),
    sq_nonneg (∑ i, a i*(b i)^2), sq_nonneg (∑ i, (b i)^3)]

private theorem five_round (d : Fin 5 → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2) := by
  classical
  let r (i : Fin 5) := 1 - |d i|
  let sign (i : Fin 5) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin 5) : ℝ := sign i
  have ha (i : Fin 5) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin 5) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin 5) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin 5) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin 5) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - 5 := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - 5
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (lt_of_not_ge h)]; omega
    change (1:ℝ) ≤ |∑ i, (sign i : ℝ)|
    exact_mod_cast hh
  have herr := Finset.abs_sum_le_sum_abs (fun i => σ i - d i) Finset.univ
  simp only [Finset.sum_sub_distrib, he] at herr
  have htri : |∑ i, σ i| ≤ |(∑ i, σ i) - ∑ i, d i| + |∑ i, d i| := by
    calc
      _ = |((∑ i, σ i) - ∑ i, d i) + ∑ i, d i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hD : 1 - |∑ i, d i| ≤ ∑ i, r i := by linarith
  have hterm (i : Fin 5) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin 5) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin 5) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith)
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]

private theorem five_gram_bound (X : Configuration 5) (hX : UnitConfiguration X) :
    2*(1-momentSq X)*(5-(1-momentSq X)) ≤ fiveB X := by
  let x := x₂ X
  let y := y₂ X
  let A : ℝ := ∑ i, (y i)^2
  let D : ℝ := ∑ i, (x i)^2
  let C : ℝ := -(∑ i, x i * y i)
  let δ : ℝ := 1-momentSq X
  have hnorm (i : Fin 5) : (x i)^2+(y i)^2=1 := unit₂ hX i
  have trace : A+D=5 := by
    have h : (∑ i, ((x i)^2+(y i)^2)) = ∑ _ : Fin 5, (1:ℝ) :=
      Finset.sum_congr rfl fun i _ => hnorm i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    norm_num at h
    change (∑ i, (y i)^2) + (∑ i, (x i)^2) = 5
    linarith only [h]
  have hgram (i j : Fin 5) : (dot₂ X i j)^2 =
      (x i)^2*(x j)^2 + 2*((x i*y i)*(x j*y j)) + (y i)^2*(y j)^2 := by
    change (x i*x j+y i*y j)^2 = _
    ring
  have hB : fiveB X = 25-(D^2+2*C^2+A^2) := by
    unfold fiveB
    simp only [hgram, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [A, D, C]
    ring
  have ray (a b : ℝ) (hh : a^2+b^2=1) :
      δ ≤ A*a^2 + 2*C*a*b + D*b^2 := by
    let d (i : Fin 5) := a*x i + b*y i
    have hi (i : Fin 5) :
        (d i)^2 + (a*y i-b*x i)^2 = 1 := by
      calc
        _ = (a^2+b^2)*((x i)^2+(y i)^2) := by dsimp [d]; ring
        _ = 1 := by rw [hh, hnorm]; norm_num
    have hr := five_round d fun i => by nlinarith only [hi i, sq_nonneg (a*y i-b*x i)]
    have hproj : (∑ i, d i)^2 ≤ momentSq X := by
      have hs : (∑ i, d i) = a*momentX X+b*momentY X := by
        change (∑ i, (a*x i+b*y i)) = a*(∑ i, x i)+b*(∑ i, y i)
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hs]
      calc
        _ ≤ (a*momentX X+b*momentY X)^2+(a*momentY X-b*momentX X)^2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        _ = (a^2+b^2)*momentSq X := by unfold momentSq; ring
        _ = _ := by rw [hh,one_mul]
    have he (i : Fin 5) : 1-(d i)^2 =
        a^2*(y i)^2 - (2*a*b)*(x i*y i) + b^2*(x i)^2 := by
      nlinarith only [hi i]
    have hval : (∑ i, (1-(d i)^2)) = A*a^2 + 2*C*a*b + D*b^2 := by
      simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [A,C,D]
      ring
    dsimp [δ]
    linarith only [hr, hval, hproj]
  have ray' (u v : ℝ) : 0 ≤ (A-δ)*u^2 + 2*C*u*v+(D-δ)*v^2 := by
    by_cases hz : u^2+v^2=0
    · have hu : u=0 := by nlinarith only [hz, sq_nonneg u, sq_nonneg v]
      have hv : v=0 := by nlinarith only [hz, sq_nonneg u, sq_nonneg v]
      simp [hu,hv]
    let r := Real.sqrt (u^2+v^2)
    have hrp : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))
    have hr : r^2=u^2+v^2 := Real.sq_sqrt (by positivity)
    have hunit : (u/r)^2+(v/r)^2=1 := by field_simp [hrp.ne']; linarith only [hr]
    have he := mul_le_mul_of_nonneg_right (ray (u/r) (v/r) hunit) (sq_nonneg r)
    have hhom :
        (A*(u/r)^2+2*C*(u/r)*(v/r)+D*(v/r)^2)*r^2 =
          A*u^2+2*C*u*v+D*v^2 := by field_simp [hrp.ne']
    rw [hhom,hr] at he
    nlinarith only [he]
  have hD : 0 ≤ D-δ := by simpa using ray' 0 1
  have detQ : 0 ≤ (A-δ)*(D-δ)-C^2 := by
    by_cases hd : D-δ=0
    · have h := ray' (2*C) (-(A-δ+1))
      rw [hd] at h ⊢
      nlinarith only [h]
    · have hDp : 0 < D-δ := lt_of_le_of_ne hD (Ne.symm hd)
      have h := ray' (D-δ) (-C)
      have he : 0 ≤ (D-δ)*((A-δ)*(D-δ)-C^2) := by
        nlinarith only [h]
      exact nonneg_of_mul_nonneg_right he hDp
  change 2*δ*(5-δ) ≤ fiveB X
  rw [hB]
  nlinarith only [detQ, trace, congrArg (fun z : ℝ => z^2) trace,
    congrArg (fun z : ℝ => z*δ) trace]

-- CrossFive
private theorem cross_five_scalar {u v w z : ℝ} (hu : u^2+v^2=1)
    (hw : w^2+z^2=1) (hs : u*w ≤ 0) (hh : v^2+z^2 ≤ 1) :
    1+u*w+v*z ≤ v^2+z^2 := by
  have hid : (u*w)^2-(v*z)^2 = 1-v^2-z^2 := by
    calc
      _ = (u^2)*(w^2) - (v*z)^2 := by ring
      _ = _ := by rw [show u^2=1-v^2 by linarith, show w^2=1-z^2 by linarith]; ring
  have h₁ : v*z ≤ -(u*w) := by
    by_contra! bad
    have hpos : 0 < (v*z - (-(u*w))) * (v*z + (-(u*w))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hpos,hid,hh]
  have h₂ : -(u*w)+v*z ≤ 1 := by
    nlinarith only [hu,hw,sq_nonneg (u+w),sq_nonneg (v-z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),hid]

private theorem cross_five_inner {N : ℕ} (X : Configuration N)
    (A B : Finset (Fin N)) :
    (∑ i ∈ A, ∑ j ∈ B, dot₂ X i j) =
      (∑ i ∈ A, x₂ X i)*(∑ j ∈ B, x₂ X j) +
      (∑ i ∈ A, y₂ X i)*(∑ j ∈ B, y₂ X j) := by
  simp only [dot₂, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_comm

private theorem cross_five_split {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have h (i : Fin N) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [h, Finset.sum_add_distrib]
  ring

private theorem cross_five_dot_le {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j ≤ 1 := by
  rw [dot₂_eq hX]
  linarith [dot_sq_le_one hX i j]

private theorem cross_five_moment (X : Configuration 5) (hX : UnitConfiguration X)
    (A : Finset (Fin 5)) (hA : 1 ≤ A.card) (hA' : A.card ≤ 2) :
    1 - momentSq X ≤
      (∑ i ∈ A, ∑ j ∈ Aᶜ, dot X i j ^ 2) + (∑ i ∈ Aᶜ, ∑ j ∈ A, dot X i j ^ 2) := by
  classical
  let x := fun S : Finset (Fin 5) => ∑ i ∈ S, x₂ X i
  let y := fun S : Finset (Fin 5) => ∑ i ∈ S, y₂ X i
  have he (S T : Finset (Fin 5)) : (∑ i ∈ S, ∑ j ∈ T, dot₂ X i j)
      = x S * x T + y S * y T := cross_five_inner X S T
  have hS (S T : Finset (Fin 5)) : 2 * (∑ i ∈ S, ∑ j ∈ T, dot X i j ^ 2)
      = S.card*T.card + (x S*x T+y S*y T) := by
    rw [← he]
    have h (i j : Fin 5) : 2 * dot X i j ^ 2 = 1+dot₂ X i j := by rw [dot₂_eq hX]; ring
    simp only [Finset.mul_sum, h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hn : x A*x A + y A*y A ≤ (A.card : ℝ)^2 := by
    rw [← he]
    simpa [nsmul_eq_mul, pow_two] using (Finset.sum_le_sum (s := A) fun i _ =>
      Finset.sum_le_sum (s := A) fun j _ => cross_five_dot_le hX i j)
  have hm : momentSq X = (x A + x Aᶜ)^2 + (y A + y Aᶜ)^2 := by
    unfold momentSq momentX momentY
    change (∑ i, x₂ X i)^2 + (∑ i, y₂ X i)^2 = _
    rw [← Finset.sum_add_sum_compl A (x₂ X), ← Finset.sum_add_sum_compl A (y₂ X)]
  have hc : A.card + Aᶜ.card = 5 := by simp
  have hnum : 1 ≤ (A.card : ℝ)*Aᶜ.card - 5*(A.card : ℝ)^2/4 := by
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with ha|ha
    · have hb : Aᶜ.card = 4 := by omega
      norm_num [ha,hb]
    · have hb : Aᶜ.card = 3 := by omega
      norm_num [ha,hb]
  rw [hm]
  nlinarith only [hS A Aᶜ,hS Aᶜ A,hn,hnum,
      sq_nonneg (x Aᶜ + 3*x A/2),sq_nonneg (y Aᶜ + 3*y A/2)]

private theorem cross_five_finish (X : Configuration 5) (hX : UnitConfiguration X)
    (A : Finset (Fin 5)) (hA : 1 ≤ A.card) (hA' : A.card ≤ 2)
    (hsmall : ∀ i ∈ A, ∀ j ∈ Aᶜ, dot X i j ^ 2 ≤ 1/10) :
    1 - momentSq X ≤ 2*(total (8/5) X - total 2 X) := by
  classical
  let g (i j : Fin 5) := Real.rpow |dot X i j| (8/5) - dot X i j ^ 2
  have hg (i j : Fin 5) : g i j = (dot X i j ^ 2) ^ (4/5 : ℝ) - dot X i j ^ 2 := by
    change _ - _ = _ - _
    congr 1
    rw [← sq_abs (dot X i j), ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    norm_num
  have hn (i j : Fin 5) : 0 ≤ g i j := by
    rw [hg]
    have h := five_power_gain (dot X i j ^ 2) (sq_nonneg _) (dot_sq_le_one hX _ _)
    have h₀ := sub_nonneg.mpr (dot_sq_le_one hX i j)
    have h₁ := mul_nonneg (sq_nonneg (dot X i j)) h₀
    have h₂ := mul_nonneg (sq_nonneg (dot X i j)) (sq_nonneg (1-dot X i j^2))
    linarith
  have hs (i j : Fin 5) (h : dot X i j^2 ≤ 1/10) : dot X i j^2 ≤ 2*g i j := by
    rw [hg]
    linarith [five_power_gain_small (dot X i j^2) (sq_nonneg _) h]
  have hh (S T : Finset (Fin 5)) (h : ∀ i ∈ S, ∀ j ∈ T, dot X i j^2 ≤ 1/10) :
      (∑ i ∈ S, ∑ j ∈ T, dot X i j^2) ≤ 2*(∑ i ∈ S, ∑ j ∈ T, g i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hs i j (h i hi j hj)
  have hnS (S : Finset (Fin 5)) : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, g i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
  have hsum : (∑ i, ∑ j, g i j) = total (8/5) X - total 2 X := by
    simp only [g,total,Finset.sum_sub_distrib,dot_rpow_two]
  have rev (i : Fin 5) (hi : i ∈ Aᶜ) (j : Fin 5) (hj : j ∈ A) :
      dot X i j^2 ≤ 1/10 := by
    rw [show dot X i j = dot X j i by unfold dot; ring]
    exact hsmall j hj i hi
  rw [← hsum,cross_five_split A g]
  linarith only [cross_five_moment X hX A hA hA', hh A Aᶜ hsmall, hh Aᶜ A rev,
    hnS A, hnS Aᶜ]

private theorem cross_five_absmin (u v : ℝ) (hu : 0 ≤ u) (hs : u^2+v^2=1)
    (hv : v^2 < 1/5) : 1/2 ≤ u := by
  by_contra! bad
  have h := mul_nonneg (sub_nonneg.mpr bad.le) (by linarith : 0 ≤ 1/2 + u)
  nlinarith

private theorem five_small_gain (X : Configuration 5) (hX : UnitConfiguration X)
    (hδ : 0 < 1 - momentSq X) (hB : fiveB X < 1) :
    1 - momentSq X ≤ 2*(total (8/5) X - total 2 X) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin 5, (∑ j, (1 - dot₂ X r j ^ 2)) < 1/5 := by
    by_contra! bad
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ => bad i
    norm_num [fiveB] at hB h
    linarith
  let u (j : Fin 5) := dot₂ X r j
  let v (j : Fin 5) := x₂ X r * y₂ X j - y₂ X r * x₂ X j
  have rot (i j : Fin 5) : u i*u j + v i*v j = dot₂ X i j := by
    calc
      _ = (x₂ X r ^ 2 + y₂ X r ^ 2) * dot₂ X i j := by dsimp [u,v,dot₂]; ring
      _ = _ := by rw [unit₂ hX r,one_mul]
  have hv (j : Fin 5) : u j^2 + v j^2 = 1 := by
    rw [sq,sq,rot]
    simpa [dot₂, pow_two] using unit₂ hX j
  have hr' : (∑ j, v j^2) < 1/5 := by
    have e (j : Fin 5) : v j^2 = 1 - dot₂ X r j ^ 2 := by
      have h := hv j; dsimp [u] at h; linarith
    simpa only [e] using hr
  have hpoint (j : Fin 5) : v j^2 < 1/5 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => v j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hr'
  have hproj : (∑ j, u j)^2 < 1 := by
    have h : (∑ j, u j)^2 ≤ momentSq X := by
      change (∑ j, dot₂ X r j)^2 ≤ _
      rw [sum_dot₂]
      calc
        _ ≤ _ + (x₂ X r*momentY X-y₂ X r*momentX X)^2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = (x₂ X r^2+y₂ X r^2)*momentSq X := by unfold momentSq; ring
        _ = _ := by rw [unit₂ hX r,one_mul]
    linarith
  let S : Finset (Fin 5) := Finset.univ.filter fun i => 0 ≤ u i
  have mem (i : Fin 5) : i ∈ S ↔ 0 ≤ u i := by simp [S]
  have mem' (i : Fin 5) : i ∈ Sᶜ ↔ u i < 0 := by simp [S]
  have Spos : 0 < S.card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    have bad : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have bound (j : Fin 5) : u j ≤ -(1/2) := by
      have hj : u j < 0 := (mem' j).mp (Finset.mem_compl.mpr (by simpa [bad] : j ∉ S))
      have hm := cross_five_absmin (-u j) (v j) (by linarith) (by simpa using hv j) (hpoint j)
      linarith
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => bound j
    norm_num at h
    nlinarith only [h,hproj,sq_nonneg ((∑ j,u j)+1)]
  have Scpos : 0 < Sᶜ.card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    have bad : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have bound (j : Fin 5) : 1/2 ≤ u j := by
      have hj : ¬ j ∈ Sᶜ := by simp [bad]
      have hpos : 0 ≤ u j := by simpa [mem' j] using hj
      exact cross_five_absmin _ _ hpos (hv j) (hpoint j)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => bound j
    norm_num at h
    nlinarith only [h,hproj,sq_nonneg ((∑ j,u j)-1)]
  have scross (i j : Fin 5) (hne : i ≠ j) (hop : u i * u j ≤ 0) :
      dot X i j ^ 2 ≤ 1/10 := by
    have htotal : v i^2 + v j^2 ≤ ∑ k, v k^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin 5)), v k^2 := by simp [hne]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    have h := cross_five_scalar (hv i) (hv j) hop (by linarith : v i^2+v j^2 ≤ 1)
    have hrot := rot i j
    rw [dot₂_eq hX] at hrot
    linarith
  have small (i : Fin 5) (hi : i ∈ S) (j : Fin 5) (hj : j ∈ Sᶜ) :
      dot X i j ^ 2 ≤ 1/10 := by
    exact scross i j (fun e => Finset.mem_compl.mp hj (e ▸ hi))
      (mul_nonpos_of_nonneg_of_nonpos ((mem i).mp hi) ((mem' j).mp hj).le)
  have hcard : S.card + Sᶜ.card = 5 := by simp
  by_cases h : S.card ≤ 2
  · exact cross_five_finish X hX S Spos h small
  · apply cross_five_finish X hX Sᶜ Scpos (by omega)
    intro i hi j hj
    rw [show dot X i j = dot X j i by unfold dot; ring]
    exact small j (by simpa only [compl_compl] using hj) i hi

-- FiveMain
private theorem five_axis_minimizes : ∀ X : Configuration 5, UnitConfiguration X →
    framePotential (8/5) (repeatedAxes 2) ≤ framePotential (8/5) X := by
  intro X hX
  let t (i j : Fin 5) : ℝ := (dot X i j)^2
  let gain (i j : Fin 5) : ℝ := (t i j)^(4/5:ℝ) - t i j
  let C : ℝ := ∑ i, ∑ j, gain i j
  let δ : ℝ := 1 - momentSq X
  have gaineq (i j : Fin 5) : (t i j)^(4/5:ℝ) = Real.rpow |dot X i j| (8/5) := by
    rw [show t i j = |dot X i j|^2 by simp [t]]
    rw [← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  have hC : C = total (8/5) X - total 2 X := by
    unfold C gain FrameCore.total
    simp only [gaineq, Finset.sum_sub_distrib, dot_rpow_two, t]
  have hsum : 13*fiveB X - 3*momentSq X ≤ 200*C := by
    have hterm (i j : Fin 5) :
        13*(1-dot₂ X i j ^ 2) - 3*dot₂ X i j + 3*dot₂ X i j ^ 3 ≤ 200*gain i j := by
      have h := five_power_gain (t i j) (sq_nonneg _) (dot_sq_le_one hX i j)
      change _ ≤ 200*((t i j)^(4/5:ℝ)-t i j)
      rw [show dot₂ X i j = 2*t i j-1 from dot₂_eq hX i j]
      nlinarith only [h]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => hterm i j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sum_dot₂] at hs
    change 13*(∑ i, ∑ j, (1-dot₂ X i j ^ 2)) - 3*momentSq X ≤ 200*(∑ i, ∑ j, gain i j)
    simp only [Finset.sum_sub_distrib]
    linarith only [hs, five_cube_nonneg X]
  have hC0 : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have ht : 0 ≤ t i j := sq_nonneg _
    have ha := sub_nonneg.mpr (dot_sq_le_one hX i j)
    have h := five_power_gain (t i j) ht (dot_sq_le_one hX i j)
    change 0 ≤ (t i j)^(4/5:ℝ) - t i j
    have hat : 0 ≤ 1 - t i j := ha
    exact le_trans (by positivity) h
  have hδle : δ ≤ 1 := by
    change 1-(momentX X^2+momentY X^2) ≤ 1
    nlinarith only [sq_nonneg (momentX X), sq_nonneg (momentY X)]
  have hgain : δ ≤ 2*C := by
    by_cases hpos : 0 < δ
    · by_cases hbig : 1/10 ≤ δ
      · have hb := five_gram_bound X hX
        change 2*δ*(5-δ) ≤ fiveB X at hb
        have hh := mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr hδle)
        dsimp [δ] at hbig hδle hh hb ⊢
        nlinarith only [hsum,hb,hh,hbig]
      · by_cases hB : 1 ≤ fiveB X
        · dsimp [δ] at hbig ⊢
          linarith only [hsum,hbig,hB]
        · rw [hC]
          exact five_small_gain X hX hpos (lt_of_not_ge hB)
    · linarith
  have hxt := potential_add_card (8/5) hX
  have hx2 := total_two hX
  have hat := potential_add_card 2 (axis_unit 2)
  have ha2 := total_two (axis_unit 2)
  have hma : momentSq (repeatedAxes 2) = 1 := by
    simp [momentSq, axis_momentX, axis_momentY]
  rw [hma] at ha2
  rw [axis_power 2 (by norm_num : (0:ℝ)<8/5)]
  rw [hC] at hgain
  dsimp [δ] at hgain
  norm_num at hxt hx2 hat ha2
  linarith only [hgain, hxt, hx2, hat, ha2]

-- FirstFinish
private theorem five_cutoff_lower : (8 : ℝ)/5 ≤ transition 2 := by
  change _ ≤ sSup (goodCutoffs 2)
  apply le_csSup (good_bounded 2 (by decide))
  intro p hp hlt X hX
  rw [axis_power 2 hp, ← axis_power 2 (show 0 < (8:ℝ)/5 by norm_num)]
  exact (five_axis_minimizes X hX).trans (potential_antitone hX hp.le hlt.le)

end FrameTransition

end

section

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology
open Filter

namespace FrameComparison

private theorem sum_five (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  <;> ring

private theorem erase_five (i : Fin 5) (f : Fin 5 → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i :=
  eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (Finset.mem_univ i))

private theorem power_lt_ninth (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (n : ℕ)
    (h : x^n < u^9) : x ^ ((n:ℝ)/9) < u := by
  by_contra! hle
  have hp := pow_le_pow_left₀ hu hle 9
  have h9 : (x ^ ((n:ℝ)/9))^9 = x^n := by
    rw [← Real.rpow_natCast (x ^ ((n:ℝ)/9)) 9, ← Real.rpow_mul hx]
    rw [show (n:ℝ)/9*((9:ℕ):ℝ) = (n:ℝ) by push_cast; ring, Real.rpow_natCast]
  linarith only [h, hp, h9]

theorem five_competitor_roots :
    (19/47:ℝ)^(8/9:ℝ) + (9/47:ℝ)^(16/9:ℝ) < 1/2 := by
  have h₁ := power_lt_ninth (19/47) (44705470/100000000) (by norm_num) (by norm_num) 8
    (by norm_num)
  have h₂ := power_lt_ninth (9/47) (5294351/100000000) (by norm_num) (by norm_num) 16
    (by norm_num)
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂]

theorem five_strict_upper : transition 2 < (16:ℝ)/9 := by
  let a : ℝ := Real.sqrt (19/47)
  let b : ℝ := Real.sqrt (28/47)
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have aa : a^2 = 19/47 := Real.sq_sqrt (by norm_num)
  have bb : b^2 = 28/47 := Real.sq_sqrt (by norm_num)
  let Y : Configuration 5 := ![![1,0], ![a,b], ![a,b], ![a,-b], ![a,-b]]
  have hY : UnitConfiguration Y := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two,Y] <;> linarith only [aa,bb]
  have h₁ : a*a + b*b = 1 := by nlinarith only [aa,bb]
  have h₂ : a*a + -(b*b) = -(9/47:ℝ) := by nlinarith only [aa,bb]
  let E (p : ℝ) := 8*a^p + 8*(9/47:ℝ)^p + 4
  have hE (p : ℝ) : framePotential p Y = E p := by
    simp only [framePotential,erase_five,sum_five,Fin.sum_univ_two]
    simp [Y,E,neg_mul,mul_neg,h₁,h₂,abs_of_pos ha]
    <;> ring
  have hAx (p : ℝ) (hp : 0 < p) : framePotential p (repeatedAxes 2) = 8 := by
    change (∑ i : Fin 5, ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
      Real.rpow |∑ c : Fin 2, repeatedAxes 2 i c * repeatedAxes 2 j c| p) = 8
    simp only [framePotential,erase_five,sum_five,Fin.sum_univ_two]
    norm_num [repeatedAxes,Real.zero_rpow hp.ne']
  have h₃ : a^(16/9:ℝ) = (19/47:ℝ)^(8/9:ℝ) := by
    rw [← aa, ← Real.rpow_natCast_mul ha.le 2]
    congr 1 <;> push_cast <;> ring
  have hwin : E (16/9) < 8 := by
    dsimp [E]
    rw [h₃]
    linarith only [five_competitor_roots]
  have hcont : Continuous E := by
    unfold E
    fun_prop (disch := positivity)
  have hloc : ∀ᶠ t in 𝓝 ((16:ℝ)/9), E t < 8 :=
    hcont.continuousAt.eventually_lt continuousAt_const hwin
  have hpos : ∀ᶠ t in 𝓝 ((16:ℝ)/9), 0 < t := eventually_gt_nhds (by norm_num)
  have hleft : ∀ᶠ t in 𝓝[<] ((16:ℝ)/9), E t < 8 ∧ 0 < t :=
    (hloc.and hpos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hEt,ht⟩, htp⟩ := (hleft.and self_mem_nhdsWithin).exists
  apply lt_of_le_of_lt ?_ (show t < (16:ℝ)/9 from htp)
  unfold transition
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro p hp hlt
    exact (not_lt_of_ge hp.le hlt).elim
  · intro p hp
    by_contra! bad
    have h := hp t ht bad Y hY
    rw [hAx t ht,hE] at h
    linarith only [h,hEt]

end FrameComparison

namespace FrameSevenBoxes

structure Geometry (s z r μ : ℝ) : Prop where
  hs : 0 ≤ s
  hs₁ : s ≤ 1
  hz : 0 ≤ z
  hzs : z ≤ s
  hr : 0 ≤ r
  hr₁ : r ≤ 1
  hμ : 0 ≤ μ
  hμ₁ : μ ≤ 7 / 2
  defect : 1 - s ^ 2 ≤ μ
  product : (2 - r) * (1 - z) ≤ μ
  projection :
    r * (2 - r) + (max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2))) ^ 2 / 6 ≤ μ
  concentration : 2 * (6 / (7 + s)) ^ 9 ≤ μ

noncomputable def energy (x : ℝ) : ℝ :=
  2 * x * (7 - x) * (8005 / 100000 + (2670 / 100000) * max 0 (1 - 2 * x))

def rationalEnergy (x : ℚ) : ℚ :=
  2 * x * (7 - x) * (8005 / 100000 + (2670 / 100000) * max 0 (1 - 2 * x))

theorem energy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7 / 2) :
    energy x ≤ energy y := by
  have first {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
      energy a ≤ energy b := by
    have hsum : a + b ≤ 1 := by linarith
    have hab₀ : 0 ≤ a * b := mul_nonneg ha (ha.trans hab)
    have hco : 0 ≤ (7 - a - b) * (10675 / 100000) -
        (5340 / 100000) * (7 * (a + b) - (a ^ 2 + a * b + b ^ 2)) := by
      nlinarith only [hsum, hab₀, sq_nonneg a, sq_nonneg b]
    unfold energy
    rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * a),
      max_eq_right (by linarith : 0 ≤ 1 - 2 * b)]
    apply sub_nonneg.mp
    calc
      _ = 2 * (b - a) * ((7 - a - b) * (10675 / 100000) -
          (5340 / 100000) * (7 * (a + b) - (a ^ 2 + a * b + b ^ 2))) := by ring
      _ ≥ 0 := mul_nonneg (by linarith) hco
  have second {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 7 / 2) :
      energy a ≤ energy b := by
    unfold energy
    rw [max_eq_left (by linarith : 1 - 2 * a ≤ 0),
      max_eq_left (by linarith : 1 - 2 * b ≤ 0)]
    apply sub_nonneg.mp
    calc
      _ = (16010 / 100000) * (b - a) * (7 - a - b) := by ring
      _ ≥ 0 := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (by linarith)
  by_cases h : y ≤ 1 / 2
  · exact first hx hxy h
  by_cases h' : 1 / 2 ≤ x
  · exact second h' hxy hy
  exact (first hx (le_of_not_ge h') le_rfl).trans
    (second le_rfl (le_of_not_ge h) hy)

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ

def Box.contains (b : Box) (s z r : ℝ) : Prop :=
  ((b.sl : ℝ) ≤ s ∧ s ≤ b.sh) ∧
  ((b.zl : ℝ) ≤ z ∧ z ≤ b.zh) ∧
  ((b.rl : ℝ) ≤ r ∧ r ≤ b.rh)

inductive Bound where
  | defect
  | product
  | projection (v w : ℚ)
  | concentration

def Bound.valid (b : Box) (m : ℚ) : Bound → Bool
  | .defect => decide (m ≤ 1 - b.sh ^ 2)
  | .product => decide (m ≤ (2 - b.rh) * (1 - min b.zh b.sh))
  | .projection v w => decide (0 ≤ w ∧ v ^ 2 ≤ b.rl * (2 - b.rl) ∧
      b.sh ^ 2 - b.zl ^ 2 ≤ w ^ 2 ∧
      m ≤ b.rl * (2 - b.rl) + (max 0 (v - w)) ^ 2 / 6)
  | .concentration => decide (m ≤ 2 * (6 / (7 + b.sh)) ^ 9)

inductive Certificate where
  | empty
  | leaf (m : ℚ) (bound : Bound)
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => decide (b.sh < b.zl)
  | .leaf m bound =>
      (decide (0 ≤ m ∧ m ≤ 7 / 2 ∧ 0 ≤ b.zl ∧ b.sh ≤ 1 ∧ b.rh ≤ 1) &&
       decide (1 - (97485 / 100000) * (max b.sl b.zl) ^ 2 ≤ rationalEnergy m)) &&
      bound.valid b m
  | .splitS x left right =>
      check { b with sh := x } left && check { b with sl := x } right
  | .splitZ x left right =>
      check { b with zh := x } left && check { b with zl := x } right
  | .splitR x left right =>
      check { b with rh := x } left && check { b with rl := x } right

theorem bound_sound {s z r μ : ℝ} {b : Box} {m : ℚ}
    (hg : Geometry s z r μ) (hrange : b.contains s z r)
    (hZ₀ : (0 : ℝ) ≤ b.zl) (hS₁ : (b.sh : ℝ) ≤ 1) (hR₁ : (b.rh : ℝ) ≤ 1)
    {bound : Bound} (hb : bound.valid b m = true) : (m : ℝ) ≤ μ := by
  rcases hrange with ⟨⟨hs₀, hs₁⟩, ⟨hz₀, hz₁⟩, hr₀, hr₁⟩
  have hsh : (0 : ℝ) ≤ b.sh := hg.hs.trans hs₁
  have hssq : s ^ 2 ≤ (b.sh : ℝ) ^ 2 := pow_le_pow_left₀ hg.hs hs₁ _
  cases bound with
  | defect =>
    have hq : m ≤ 1 - b.sh ^ 2 := of_decide_eq_true hb
    have h : (m : ℝ) ≤ 1 - (b.sh : ℝ) ^ 2 := by exact_mod_cast hq
    exact h.trans (le_trans (by linarith) hg.defect)
  | product =>
    have hq : m ≤ (2 - b.rh) * (1 - min b.zh b.sh) := of_decide_eq_true hb
    have h : (m : ℝ) ≤ (2 - (b.rh : ℝ)) * (1 - ((min b.zh b.sh : ℚ) : ℝ)) := by
      exact_mod_cast hq
    have hzmin : z ≤ ((min b.zh b.sh : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      exact le_min hz₁ (hg.hzs.trans hs₁)
    have hzmin' : ((min b.zh b.sh : ℚ) : ℝ) ≤ 1 := by
      rw [Rat.cast_min]
      exact (min_le_right _ _).trans hS₁
    have hprod : (2 - (b.rh : ℝ)) * (1 - ((min b.zh b.sh : ℚ) : ℝ)) ≤
        (2 - r) * (1 - z) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hg.hr₁])
    exact h.trans (hprod.trans hg.product)
  | projection v w =>
    obtain ⟨hwq, hvq, hwsq, hmq⟩ := of_decide_eq_true hb
    have hw : (0 : ℝ) ≤ w := by exact_mod_cast hwq
    have hv : (v : ℝ) ^ 2 ≤ (b.rl : ℝ) * (2 - (b.rl : ℝ)) := by exact_mod_cast hvq
    have hwl : (b.sh : ℝ) ^ 2 - (b.zl : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
      exact_mod_cast hwsq
    have hm : (m : ℝ) ≤ (b.rl : ℝ) * (2 - (b.rl : ℝ)) +
        ((max 0 (v - w) : ℚ) : ℝ) ^ 2 / 6 := by exact_mod_cast hmq
    have htl : (b.rl : ℝ) * (2 - (b.rl : ℝ)) ≤ r * (2 - r) := by
      nlinarith only [mul_nonneg (show 0 ≤ r - (b.rl : ℝ) by linarith)
        (show 0 ≤ 2 - r - (b.rl : ℝ) by linarith [hg.hr₁])]
    have hzsq : (b.zl : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hZ₀ hz₀ _
    have hxy : 0 ≤ s ^ 2 - z ^ 2 := by
      have hzs : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hg.hz hg.hzs _
      linarith
    have hrq : 0 ≤ r * (2 - r) := mul_nonneg hg.hr (by linarith [hg.hr₁])
    have hsqrtV : (v : ℝ) ≤ Real.sqrt (r * (2 - r)) := by
      by_contra! h
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg (r * (2 - r))) h
      nlinarith only [hsq, hv.trans htl, Real.sq_sqrt hrq]
    have hsqrtW : Real.sqrt (s ^ 2 - z ^ 2) ≤ (w : ℝ) := by
      by_contra! h
      have hsq := mul_self_lt_mul_self hw h
      nlinarith only [hsq, hwl, hssq, hzsq, Real.sq_sqrt hxy]
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub] at hm
    have hclip : max 0 ((v : ℝ) - (w : ℝ)) ≤
        max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2)) :=
      max_le_max le_rfl (sub_le_sub hsqrtV hsqrtW)
    have hclipSq : (max 0 ((v : ℝ) - (w : ℝ))) ^ 2 ≤
        (max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hclip _
    exact hm.trans (le_trans (by linarith) hg.projection)
  | concentration =>
    have hq : m ≤ 2 * (6 / (7 + b.sh)) ^ 9 := of_decide_eq_true hb
    have h : (m : ℝ) ≤ 2 * (6 / (7 + (b.sh : ℝ))) ^ 9 := by exact_mod_cast hq
    have hfrac : (6 : ℝ) / (7 + (b.sh : ℝ)) ≤ 6 / (7 + s) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith [hg.hs]) (by linarith)
    have hpow : (6 / (7 + (b.sh : ℝ))) ^ 9 ≤ (6 / (7 + s)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hfrac _
    exact h.trans (le_trans (by linarith) hg.concentration)

theorem check_sound {s z r μ : ℝ} (hg : Geometry s z r μ)
    (c : Certificate) (b : Box) (hrange : b.contains s z r) (hc : check b c = true) :
    1 - (97485 / 100000) * s ^ 2 ≤ energy μ := by
  induction c generalizing b with
  | empty =>
    have hq : b.sh < b.zl := of_decide_eq_true hc
    have hbad : (b.sh : ℝ) < b.zl := by exact_mod_cast hq
    have hgood := hrange.2.1.1.trans (hg.hzs.trans hrange.1.2)
    exact ((not_lt_of_ge hgood) hbad).elim
  | leaf m e =>
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨hmeta, hval⟩, he⟩ := hc
    obtain ⟨hm₀, hm₁, hz₀, hs₁, hr₁⟩ := of_decide_eq_true hmeta
    have hμ : (m : ℝ) ≤ μ :=
      bound_sound hg hrange (by exact_mod_cast hz₀) (by exact_mod_cast hs₁)
        (by exact_mod_cast hr₁) he
    have hl₀ : (0 : ℝ) ≤ ((max b.sl b.zl : ℚ) : ℝ) := by
      exact_mod_cast hz₀.trans (le_max_right b.sl b.zl)
    have hls : ((max b.sl b.zl : ℚ) : ℝ) ≤ s := by
      rw [Rat.cast_max]
      exact max_le hrange.1.1 (hrange.2.1.1.trans hg.hzs)
    have hlsq : (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hl₀ hls _
    have hrat := of_decide_eq_true hval
    have hnum : 1 - (97485 / 100000) * (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 ≤
        (rationalEnergy m : ℝ) := by
      have hcast : ((1 - (97485 / 100000 : ℚ) * (max b.sl b.zl) ^ 2 : ℚ) : ℝ) ≤
          (rationalEnergy m : ℝ) := Rat.cast_le.mpr hrat
      push_cast at hcast ⊢
      exact hcast
    have heq : (rationalEnergy m : ℝ) = energy m := by
      simp [rationalEnergy, energy, Rat.cast_max]
    rw [heq] at hnum
    calc
      _ ≤ 1 - (97485 / 100000) * (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 := by linarith
      _ ≤ energy m := hnum
      _ ≤ energy μ := energy_mono (by exact_mod_cast hm₀) hμ hg.hμ₁
  | splitS x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : s ≤ (x : ℝ)
    · exact ha { b with sh := x } ⟨⟨hrange.1.1, h⟩, hrange.2⟩ hc.1
    · exact hcc { b with sl := x } ⟨⟨le_of_not_ge h, hrange.1.2⟩, hrange.2⟩ hc.2
  | splitZ x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : z ≤ (x : ℝ)
    · exact ha { b with zh := x } ⟨hrange.1, ⟨hrange.2.1.1, h⟩, hrange.2.2⟩ hc.1
    · exact hcc { b with zl := x } ⟨hrange.1, ⟨le_of_not_ge h, hrange.2.1.2⟩, hrange.2.2⟩ hc.2
  | splitR x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : r ≤ (x : ℝ)
    · exact ha { b with rh := x } ⟨hrange.1, hrange.2.1, ⟨hrange.2.2.1, h⟩⟩ hc.1
    · exact hcc { b with rl := x } ⟨hrange.1, hrange.2.1, ⟨le_of_not_ge h, hrange.2.2.2⟩⟩ hc.2

end FrameSevenBoxes

namespace FrameSevenBoxes

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1⟩

set_option maxRecDepth 4096 in
def planeCertificate : Certificate :=
  (.splitS (8192 / 16384)
  (.splitZ (8192 / 16384)
  (.splitR (8192 / 16384)
  (.splitS (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitZ (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitR (4096 / 16384)
  (.splitS (6144 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitZ (6144 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (2048 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitS (7168 / 16384)
  (.leaf (16128 / 16384) .product)
  (.leaf (14336 / 16384) .product)))))
  (.splitS (6144 / 16384)
  (.splitZ (6144 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitS (5120 / 16384)
  (.leaf (16896 / 16384) .product)
  (.leaf (15360 / 16384) .product)))
  (.leaf (15360 / 16384) .product))
  (.splitZ (6144 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitR (6144 / 16384)
  (.splitS (7168 / 16384)
  (.leaf (14976 / 16384) .product)
  (.splitZ (7168 / 16384)
  (.leaf (14976 / 16384) .product)
  (.splitR (5120 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitS (7680 / 16384)
  (.leaf (14144 / 16384) .product)
  (.leaf (13312 / 16384) .product)))))
  (.splitS (7168 / 16384)
  (.splitZ (7168 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (6656 / 16384)
  (.leaf (15200 / 16384) .product)
  (.leaf (14400 / 16384) .product))
  (.splitS (6656 / 16384)
  (.leaf (14592 / 16384) .product)
  (.splitZ (6656 / 16384)
  (.leaf (14592 / 16384) .product)
  (.splitR (7680 / 16384)
  (.leaf (14112 / 16384) .product)
  (.splitS (6912 / 16384)
  (.leaf (14208 / 16384) .product)
  (.leaf (13824 / 16384) .product))))))
  (.leaf (13824 / 16384) .product))
  (.splitZ (7168 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitR (7168 / 16384)
  (.splitS (7680 / 16384)
  (.leaf (13600 / 16384) .product)
  (.splitZ (7680 / 16384)
  (.leaf (13600 / 16384) .product)
  (.splitR (6656 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitS (7936 / 16384)
  (.leaf (13200 / 16384) .product)
  (.leaf (12800 / 16384) .product)))))
  (.splitS (7680 / 16384)
  (.splitZ (7680 / 16384)
  (.splitR (7680 / 16384)
  (.splitS (7424 / 16384)
  (.leaf (13720 / 16384) .product)
  (.leaf (13328 / 16384) .product))
  (.splitS (7424 / 16384)
  (.splitZ (7424 / 16384)
  (.splitR (7936 / 16384)
  (.leaf (13580 / 16384) .product)
  (.leaf (13518 / 16384) (.projection (14038 / 16384) (1933 / 16384))))
  (.leaf (13719 / 16384) (.projection (13880 / 16384) (0 / 16384))))
  (.splitZ (7424 / 16384)
  (.leaf (13440 / 16384) .product)
  (.splitR (7936 / 16384)
  (.splitS (7552 / 16384)
  (.leaf (13386 / 16384) .product)
  (.leaf (13203 / 16384) (.projection (13880 / 16384) (1967 / 16384))))
  (.leaf (13510 / 16384) (.projection (14038 / 16384) (1967 / 16384)))))))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.splitZ (7680 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitR (7680 / 16384)
  (.splitS (7936 / 16384)
  (.splitZ (7936 / 16384)
  (.splitR (7424 / 16384)
  (.leaf (13068 / 16384) .product)
  (.splitS (7808 / 16384)
  (.leaf (13132 / 16384) .product)
  (.leaf (12936 / 16384) .product)))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.splitZ (7936 / 16384)
  (.leaf (12936 / 16384) .product)
  (.splitR (7424 / 16384)
  (.splitS (8064 / 16384)
  (.leaf (12870 / 16384) .product)
  (.leaf (12672 / 16384) .product))
  (.leaf (12872 / 16384) (.projection (13716 / 16384) (2032 / 16384))))))
  (.leaf (12997 / 16384) (.projection (13880 / 16384) (2851 / 16384)))))))))))))))
  (.splitS (4096 / 16384)
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.splitS (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitZ (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.splitS (3072 / 16384)
  (.splitZ (3072 / 16384)
  (.splitR (11264 / 16384)
  (.leaf (17472 / 16384) .product)
  (.splitS (2560 / 16384)
  (.leaf (17280 / 16384) .product)
  (.splitZ (2560 / 16384)
  (.leaf (17280 / 16384) .product)
  (.leaf (16739 / 16384) (.projection (15563 / 16384) (1699 / 16384))))))
  (.leaf (16640 / 16384) .product))
  (.splitZ (3072 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitR (11264 / 16384)
  (.splitS (3584 / 16384)
  (.leaf (16800 / 16384) .product)
  (.splitZ (3584 / 16384)
  (.leaf (16800 / 16384) .product)
  (.splitR (10752 / 16384)
  (.leaf (16512 / 16384) .product)
  (.leaf (16275 / 16384) (.projection (15385 / 16384) (1983 / 16384))))))
  (.splitS (3584 / 16384)
  (.leaf (16697 / 16384) (.projection (15563 / 16384) (1847 / 16384)))
  (.leaf (16464 / 16384) (.projection (15563 / 16384) (2710 / 16384))))))))))
  (.splitS (2048 / 16384)
  (.leaf (17301 / 16384) (.projection (15863 / 16384) (2048 / 16384)))
  (.splitZ (2048 / 16384)
  (.splitR (14336 / 16384)
  (.splitS (3072 / 16384)
  (.leaf (17024 / 16384) (.projection (15863 / 16384) (3072 / 16384)))
  (.leaf (16768 / 16384) (.projection (15863 / 16384) (4096 / 16384))))
  (.leaf (17631 / 16384) (.projection (16255 / 16384) (4096 / 16384))))
  (.leaf (16902 / 16384) (.projection (15863 / 16384) (3548 / 16384))))))
  (.splitR (12288 / 16384)
  (.splitS (2048 / 16384)
  .empty
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  .empty))
  (.leaf (17919 / 16384) (.projection (15863 / 16384) (0 / 16384)))))
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.splitS (6144 / 16384)
  (.splitZ (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.splitS (5120 / 16384)
  (.splitZ (3072 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitR (11264 / 16384)
  (.leaf (16128 / 16384) .product)
  (.leaf (16121 / 16384) (.projection (15563 / 16384) (4096 / 16384)))))
  (.leaf (15360 / 16384) .product))))
  (.leaf (15360 / 16384) .product))
  (.leaf (15958 / 16384) (.projection (15863 / 16384) (8192 / 16384))))
  (.splitR (12288 / 16384)
  (.splitS (6144 / 16384)
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.splitS (5120 / 16384)
  (.splitZ (5120 / 16384)
  (.splitR (9216 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitS (4608 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitZ (4608 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitR (9728 / 16384)
  (.leaf (15840 / 16384) .product)
  (.splitS (4864 / 16384)
  (.leaf (15840 / 16384) .product)
  (.leaf (15488 / 16384) .product))))))
  (.leaf (15488 / 16384) .product))
  (.splitZ (5120 / 16384)
  (.leaf (15488 / 16384) .product)
  (.splitR (9216 / 16384)
  (.splitS (5632 / 16384)
  (.leaf (15456 / 16384) .product)
  (.splitZ (5632 / 16384)
  (.leaf (15456 / 16384) .product)
  (.splitR (8704 / 16384)
  (.leaf (15040 / 16384) .product)
  (.splitS (5888 / 16384)
  (.leaf (15088 / 16384) .product)
  (.leaf (14720 / 16384) .product)))))
  (.splitS (5632 / 16384)
  (.splitZ (5632 / 16384)
  (.splitR (9728 / 16384)
  (.splitS (5376 / 16384)
  (.leaf (15480 / 16384) .product)
  (.leaf (15120 / 16384) .product))
  (.leaf (15301 / 16384) (.projection (14971 / 16384) (2347 / 16384))))
  (.leaf (15455 / 16384) (.projection (14732 / 16384) (0 / 16384))))
  (.splitZ (5632 / 16384)
  (.splitR (9728 / 16384)
  (.leaf (15120 / 16384) .product)
  (.leaf (15042 / 16384) (.projection (14971 / 16384) (3397 / 16384))))
  (.splitR (9728 / 16384)
  (.splitS (5888 / 16384)
  (.leaf (14970 / 16384) (.projection (14732 / 16384) (1718 / 16384)))
  (.leaf (14781 / 16384) (.projection (14732 / 16384) (2456 / 16384))))
  (.leaf (15273 / 16384) (.projection (14971 / 16384) (2456 / 16384)))))))))
  (.splitS (5120 / 16384)
  (.splitZ (5120 / 16384)
  (.splitR (11264 / 16384)
  (.splitS (4608 / 16384)
  (.splitZ (4608 / 16384)
  (.splitR (10752 / 16384)
  (.splitS (4352 / 16384)
  (.leaf (16168 / 16384) .product)
  (.leaf (15824 / 16384) .product))
  (.leaf (16240 / 16384) (.projection (15385 / 16384) (2112 / 16384))))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  (.splitZ (4608 / 16384)
  (.splitR (10752 / 16384)
  (.leaf (15824 / 16384) .product)
  (.leaf (15990 / 16384) (.projection (15385 / 16384) (3072 / 16384))))
  (.leaf (15787 / 16384) (.projection (15188 / 16384) (2232 / 16384)))))
  (.leaf (16371 / 16384) (.projection (15563 / 16384) (3072 / 16384))))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  (.splitZ (5120 / 16384)
  (.splitR (11264 / 16384)
  (.splitS (5632 / 16384)
  (.leaf (15383 / 16384) (.projection (15188 / 16384) (3866 / 16384)))
  (.leaf (15224 / 16384) (.projection (15188 / 16384) (4580 / 16384))))
  (.leaf (16011 / 16384) (.projection (15563 / 16384) (4580 / 16384))))
  (.leaf (15494 / 16384) (.projection (15188 / 16384) (3397 / 16384))))))
  (.splitR (10240 / 16384)
  (.splitS (5120 / 16384)
  .empty
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.leaf (14720 / 16384) .product)
  (.leaf (15455 / 16384) (.projection (14732 / 16384) (0 / 16384))))
  .empty))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384)))))
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.splitS (7168 / 16384)
  (.splitZ (5120 / 16384)
  (.leaf (15488 / 16384) .product)
  (.splitR (9216 / 16384)
  (.leaf (14720 / 16384) .product)
  (.splitS (6656 / 16384)
  (.splitZ (5632 / 16384)
  (.leaf (14784 / 16384) .product)
  (.leaf (14520 / 16384) (.projection (14732 / 16384) (3548 / 16384))))
  (.leaf (14208 / 16384) (.projection (14732 / 16384) (5017 / 16384))))))
  (.leaf (14080 / 16384) .product))
  (.leaf (14746 / 16384) (.projection (15188 / 16384) (7095 / 16384))))
  (.splitR (10240 / 16384)
  (.splitS (7168 / 16384)
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.splitS (6656 / 16384)
  (.splitZ (6656 / 16384)
  (.splitR (8704 / 16384)
  (.splitS (6400 / 16384)
  (.leaf (14664 / 16384) .product)
  (.leaf (14288 / 16384) .product))
  (.splitS (6400 / 16384)
  (.splitZ (6400 / 16384)
  (.splitR (8960 / 16384)
  (.leaf (14508 / 16384) .product)
  (.leaf (14690 / 16384) (.projection (14605 / 16384) (1792 / 16384))))
  (.leaf (14914 / 16384) (.projection (14472 / 16384) (0 / 16384))))
  (.leaf (14227 / 16384) (.projection (14472 / 16384) (2560 / 16384)))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (6656 / 16384)
  (.leaf (13984 / 16384) .product)
  (.splitR (8704 / 16384)
  (.splitS (6912 / 16384)
  (.splitZ (6912 / 16384)
  (.splitR (8448 / 16384)
  (.leaf (14060 / 16384) .product)
  (.leaf (14121 / 16384) (.projection (14333 / 16384) (1864 / 16384))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (6912 / 16384)
  (.leaf (13912 / 16384) .product)
  (.leaf (13824 / 16384) (.projection (14188 / 16384) (1899 / 16384)))))
  (.leaf (14203 / 16384) (.projection (14472 / 16384) (2661 / 16384))))))
  (.leaf (14487 / 16384) (.projection (14732 / 16384) (3693 / 16384))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.splitS (7680 / 16384)
  (.splitZ (6656 / 16384)
  (.leaf (13984 / 16384) .product)
  (.splitR (8704 / 16384)
  (.leaf (13536 / 16384) .product)
  (.leaf (13935 / 16384) (.projection (14472 / 16384) (3832 / 16384)))))
  (.leaf (13248 / 16384) .product))
  (.leaf (14130 / 16384) (.projection (14732 / 16384) (5419 / 16384))))
  (.splitR (9216 / 16384)
  (.splitS (7680 / 16384)
  (.leaf (13616 / 16384) (.projection (14188 / 16384) (2758 / 16384)))
  (.leaf (13350 / 16384) (.projection (14188 / 16384) (3966 / 16384))))
  (.leaf (14427 / 16384) (.projection (14732 / 16384) (3966 / 16384))))))
  (.leaf (15050 / 16384) (.projection (15188 / 16384) (5419 / 16384))))))
  (.leaf (16142 / 16384) (.projection (15863 / 16384) (7095 / 16384)))))))
  (.splitR (8192 / 16384)
  (.splitS (4096 / 16384)
  .empty
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.leaf (14336 / 16384) .product)
  (.splitS (6144 / 16384)
  .empty
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (13312 / 16384) .product)
  (.splitS (7168 / 16384)
  .empty
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.leaf (12800 / 16384) .product)
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  .empty)))
  .empty)))
  .empty))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384)))))
  (.splitZ (8192 / 16384)
  (.splitR (8192 / 16384)
  (.splitS (12288 / 16384)
  (.splitZ (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitR (4096 / 16384)
  (.leaf (14336 / 16384) .product)
  (.splitS (10240 / 16384)
  (.splitZ (6144 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitR (6144 / 16384)
  (.leaf (13312 / 16384) .product)
  (.splitS (9216 / 16384)
  (.splitZ (7168 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitR (7168 / 16384)
  (.leaf (12800 / 16384) .product)
  (.splitS (8704 / 16384)
  (.splitZ (7680 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitR (7680 / 16384)
  (.leaf (12544 / 16384) .product)
  (.leaf (12733 / 16384) (.projection (13880 / 16384) (4096 / 16384)))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))
  (.splitS (12288 / 16384)
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.leaf (15360 / 16384) .product)
  (.leaf (15490 / 16384) (.projection (15863 / 16384) (12288 / 16384))))
  (.splitR (12288 / 16384)
  (.splitS (10240 / 16384)
  (.leaf (12522 / 16384) (.projection (14188 / 16384) (9386 / 16384)))
  (.leaf (12356 / 16384) (.projection (14188 / 16384) (11586 / 16384))))
  (.leaf (15546 / 16384) (.projection (15863 / 16384) (11586 / 16384)))))
  (.leaf (12288 / 16384) (.projection (14188 / 16384) (16384 / 16384)))))
  (.splitR (8192 / 16384)
  (.splitS (12288 / 16384)
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.splitS (10240 / 16384)
  (.splitZ (10240 / 16384)
  (.splitR (2048 / 16384)
  (.splitS (9216 / 16384)
  (.leaf (13440 / 16384) .product)
  (.leaf (11520 / 16384) .product))
  (.splitS (9216 / 16384)
  (.leaf (12544 / 16384) .product)
  (.splitZ (9216 / 16384)
  (.leaf (12544 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (9728 / 16384)
  (.leaf (12064 / 16384) .product)
  (.leaf (11136 / 16384) .product))
  (.splitS (9728 / 16384)
  (.leaf (11648 / 16384) .product)
  (.leaf (10752 / 16384) .product))))))
  (.leaf (10752 / 16384) .product))
  (.splitZ (10240 / 16384)
  (.leaf (10752 / 16384) .product)
  (.splitR (2048 / 16384)
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (1024 / 16384)
  (.leaf (9920 / 16384) .product)
  (.splitS (10752 / 16384)
  (.leaf (10560 / 16384) .product)
  (.leaf (9600 / 16384) .product)))
  (.leaf (9600 / 16384) .product))
  (.splitZ (11264 / 16384)
  (.leaf (9600 / 16384) .product)
  (.splitR (1024 / 16384)
  (.splitS (11776 / 16384)
  (.leaf (8928 / 16384) .product)
  (.leaf (7936 / 16384) .product))
  (.splitS (11776 / 16384)
  (.leaf (8640 / 16384) .product)
  (.leaf (7680 / 16384) .product)))))
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (3072 / 16384)
  (.splitS (10752 / 16384)
  (.leaf (10208 / 16384) .product)
  (.leaf (9280 / 16384) .product))
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (3584 / 16384)
  (.leaf (10032 / 16384) .product)
  (.splitS (10496 / 16384)
  (.leaf (10304 / 16384) .product)
  (.leaf (9856 / 16384) .product)))
  (.leaf (9856 / 16384) .product))
  (.splitZ (10752 / 16384)
  (.leaf (9856 / 16384) .product)
  (.splitR (3584 / 16384)
  (.splitS (11008 / 16384)
  (.leaf (9576 / 16384) .product)
  (.leaf (9120 / 16384) .product))
  (.splitS (11008 / 16384)
  (.leaf (9408 / 16384) .product)
  (.leaf (8960 / 16384) .product))))))
  (.leaf (8960 / 16384) .product))
  (.splitZ (11264 / 16384)
  (.leaf (8960 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (2560 / 16384)
  (.splitS (11520 / 16384)
  (.leaf (8968 / 16384) .product)
  (.leaf (8496 / 16384) .product))
  (.splitS (11520 / 16384)
  (.leaf (8816 / 16384) .product)
  (.leaf (8352 / 16384) .product)))
  (.leaf (8352 / 16384) .product))
  (.splitZ (11776 / 16384)
  (.leaf (8352 / 16384) .product)
  (.splitR (2560 / 16384)
  (.splitS (12032 / 16384)
  (.leaf (8024 / 16384) .product)
  (.leaf (7552 / 16384) .product))
  (.splitS (12032 / 16384)
  (.leaf (7888 / 16384) .product)
  (.leaf (7424 / 16384) .product)))))
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (3584 / 16384)
  (.splitS (11520 / 16384)
  (.leaf (8664 / 16384) .product)
  (.leaf (8208 / 16384) .product))
  (.splitS (11520 / 16384)
  (.splitZ (11520 / 16384)
  (.splitR (3840 / 16384)
  (.leaf (8588 / 16384) .product)
  (.splitS (11392 / 16384)
  (.leaf (8736 / 16384) .product)
  (.leaf (8512 / 16384) .product)))
  (.leaf (8512 / 16384) .product))
  (.splitZ (11520 / 16384)
  (.leaf (8512 / 16384) .product)
  (.splitR (3840 / 16384)
  (.leaf (8136 / 16384) .product)
  (.splitS (11648 / 16384)
  (.leaf (8288 / 16384) .product)
  (.leaf (8064 / 16384) .product))))))
  (.leaf (8064 / 16384) .product))
  (.splitZ (11776 / 16384)
  (.leaf (8064 / 16384) .product)
  (.splitR (3584 / 16384)
  (.splitS (12032 / 16384)
  (.leaf (7752 / 16384) .product)
  (.leaf (7296 / 16384) .product))
  (.splitS (12032 / 16384)
  (.leaf (7616 / 16384) .product)
  (.leaf (7168 / 16384) .defect)))))))))))
  (.splitS (10240 / 16384)
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.splitS (9216 / 16384)
  (.splitZ (9216 / 16384)
  (.splitR (5120 / 16384)
  (.splitS (8704 / 16384)
  (.leaf (12960 / 16384) .product)
  (.leaf (12096 / 16384) .product))
  (.splitS (8704 / 16384)
  (.leaf (12480 / 16384) .product)
  (.splitZ (8704 / 16384)
  (.leaf (12480 / 16384) .product)
  (.splitR (5632 / 16384)
  (.leaf (11872 / 16384) .product)
  (.splitS (8960 / 16384)
  (.leaf (12064 / 16384) .product)
  (.leaf (11648 / 16384) .product))))))
  (.leaf (11648 / 16384) .product))
  (.splitZ (9216 / 16384)
  (.leaf (11648 / 16384) .product)
  (.splitR (5120 / 16384)
  (.splitS (9728 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitZ (9728 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitR (4608 / 16384)
  (.splitS (9984 / 16384)
  (.leaf (11000 / 16384) .product)
  (.leaf (10560 / 16384) .product))
  (.splitS (9984 / 16384)
  (.leaf (10800 / 16384) .product)
  (.leaf (10368 / 16384) .product)))))
  (.splitS (9728 / 16384)
  (.splitZ (9728 / 16384)
  (.splitR (5632 / 16384)
  (.splitS (9472 / 16384)
  (.leaf (11448 / 16384) .product)
  (.leaf (11024 / 16384) .product))
  (.splitS (9472 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitZ (9472 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitR (5888 / 16384)
  (.leaf (10920 / 16384) .product)
  (.splitS (9600 / 16384)
  (.leaf (11024 / 16384) .product)
  (.leaf (10816 / 16384) .product))))))
  (.leaf (10816 / 16384) .product))
  (.splitZ (9728 / 16384)
  (.leaf (10816 / 16384) .product)
  (.splitR (5632 / 16384)
  (.splitS (9984 / 16384)
  (.leaf (10600 / 16384) .product)
  (.splitZ (9984 / 16384)
  (.leaf (10600 / 16384) .product)
  (.splitR (5376 / 16384)
  (.leaf (10272 / 16384) .product)
  (.splitS (10112 / 16384)
  (.leaf (10388 / 16384) .product)
  (.leaf (10176 / 16384) .product)))))
  (.splitS (9984 / 16384)
  (.splitZ (9984 / 16384)
  (.splitR (5888 / 16384)
  (.splitS (9856 / 16384)
  (.leaf (10710 / 16384) .product)
  (.leaf (10500 / 16384) .product))
  (.leaf (10746 / 16384) (.projection (12580 / 16384) (2247 / 16384))))
  (.leaf (10882 / 16384) (.projection (12362 / 16384) (0 / 16384))))
  (.splitZ (9984 / 16384)
  (.leaf (10400 / 16384) .product)
  (.leaf (10362 / 16384) (.projection (12362 / 16384) (2276 / 16384)))))))))))
  (.splitS (9216 / 16384)
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (8704 / 16384)
  (.splitZ (8704 / 16384)
  (.splitR (6656 / 16384)
  (.splitS (8448 / 16384)
  (.leaf (12648 / 16384) .product)
  (.leaf (12240 / 16384) .product))
  (.splitS (8448 / 16384)
  (.leaf (12400 / 16384) .product)
  (.splitZ (8448 / 16384)
  (.leaf (12400 / 16384) .product)
  (.splitR (6912 / 16384)
  (.leaf (12120 / 16384) .product)
  (.leaf (12200 / 16384) (.projection (13368 / 16384) (2096 / 16384)))))))
  (.leaf (12000 / 16384) .product))
  (.splitZ (8704 / 16384)
  (.leaf (12000 / 16384) .product)
  (.splitR (6656 / 16384)
  (.splitS (8960 / 16384)
  (.leaf (11832 / 16384) .product)
  (.splitZ (8960 / 16384)
  (.leaf (11832 / 16384) .product)
  (.splitR (6400 / 16384)
  (.leaf (11536 / 16384) .product)
  (.splitS (9088 / 16384)
  (.leaf (11638 / 16384) (.projection (12990 / 16384) (1520 / 16384)))
  (.leaf (11493 / 16384) (.projection (12990 / 16384) (2158 / 16384)))))))
  (.splitS (8960 / 16384)
  (.leaf (11851 / 16384) (.projection (13183 / 16384) (2127 / 16384)))
  (.leaf (11656 / 16384) (.projection (13183 / 16384) (3030 / 16384)))))))
  (.splitS (8704 / 16384)
  (.splitZ (8704 / 16384)
  (.splitR (7680 / 16384)
  (.splitS (8448 / 16384)
  (.leaf (12541 / 16384) (.projection (13546 / 16384) (2064 / 16384)))
  (.leaf (12343 / 16384) (.projection (13546 / 16384) (2942 / 16384))))
  (.leaf (12977 / 16384) (.projection (13880 / 16384) (2942 / 16384))))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.leaf (12084 / 16384) (.projection (13546 / 16384) (4223 / 16384)))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (9728 / 16384)
  (.splitZ (8704 / 16384)
  (.leaf (12000 / 16384) .product)
  (.splitR (6656 / 16384)
  (.leaf (11424 / 16384) .product)
  (.leaf (11402 / 16384) (.projection (13183 / 16384) (4345 / 16384)))))
  (.leaf (11200 / 16384) .product))
  (.leaf (11757 / 16384) (.projection (13546 / 16384) (6144 / 16384))))
  (.splitR (7168 / 16384)
  (.splitS (9728 / 16384)
  (.splitZ (9728 / 16384)
  (.splitR (6656 / 16384)
  (.splitS (9472 / 16384)
  (.splitZ (9472 / 16384)
  (.splitR (6400 / 16384)
  (.splitS (9344 / 16384)
  (.leaf (11330 / 16384) .product)
  (.leaf (11127 / 16384) (.projection (12789 / 16384) (2188 / 16384))))
  (.leaf (11486 / 16384) (.projection (12990 / 16384) (2188 / 16384))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.leaf (10936 / 16384) (.projection (12789 / 16384) (3115 / 16384))))
  (.leaf (11639 / 16384) (.projection (13183 / 16384) (3115 / 16384))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.leaf (10689 / 16384) (.projection (12789 / 16384) (4464 / 16384))))
  (.leaf (12039 / 16384) (.projection (13546 / 16384) (4464 / 16384)))))))
  (.leaf (9984 / 16384) .defect))
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (9984 / 16384) .product)
  (.leaf (10118 / 16384) (.projection (12789 / 16384) (9159 / 16384))))
  (.splitR (6144 / 16384)
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (5120 / 16384)
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (4608 / 16384)
  (.splitS (10496 / 16384)
  (.leaf (10120 / 16384) .product)
  (.leaf (9680 / 16384) .product))
  (.splitS (10496 / 16384)
  (.leaf (9936 / 16384) .product)
  (.splitZ (10496 / 16384)
  (.leaf (9936 / 16384) .product)
  (.splitR (4864 / 16384)
  (.leaf (9592 / 16384) .product)
  (.splitS (10624 / 16384)
  (.leaf (9720 / 16384) .product)
  (.leaf (9504 / 16384) .product))))))
  (.leaf (9504 / 16384) .product))
  (.splitZ (10752 / 16384)
  (.leaf (9504 / 16384) .product)
  (.splitR (4608 / 16384)
  (.splitS (11008 / 16384)
  (.leaf (9240 / 16384) .product)
  (.splitZ (11008 / 16384)
  (.leaf (9240 / 16384) .product)
  (.splitR (4352 / 16384)
  (.leaf (8880 / 16384) .product)
  (.splitS (11136 / 16384)
  (.leaf (9020 / 16384) .product)
  (.leaf (8800 / 16384) .product)))))
  (.splitS (11008 / 16384)
  (.splitZ (11008 / 16384)
  (.splitR (4864 / 16384)
  (.splitS (10880 / 16384)
  (.leaf (9374 / 16384) .product)
  (.leaf (9156 / 16384) .product))
  (.splitS (10880 / 16384)
  (.leaf (9298 / 16384) (.projection (11650 / 16384) (1664 / 16384)))
  (.leaf (9161 / 16384) (.projection (11650 / 16384) (2361 / 16384)))))
  (.leaf (9239 / 16384) (.projection (11391 / 16384) (0 / 16384))))
  (.splitZ (11008 / 16384)
  (.leaf (9072 / 16384) .product)
  (.splitR (4864 / 16384)
  (.splitS (11136 / 16384)
  (.leaf (8938 / 16384) .product)
  (.leaf (8744 / 16384) (.projection (11391 / 16384) (2388 / 16384))))
  (.leaf (9156 / 16384) (.projection (11650 / 16384) (2388 / 16384)))))))))
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (5632 / 16384)
  (.splitS (10496 / 16384)
  (.splitZ (10496 / 16384)
  (.splitR (5376 / 16384)
  (.splitS (10368 / 16384)
  (.leaf (10058 / 16384) .product)
  (.leaf (9844 / 16384) .product))
  (.leaf (9971 / 16384) (.projection (12135 / 16384) (2304 / 16384))))
  (.leaf (10079 / 16384) (.projection (11897 / 16384) (0 / 16384))))
  (.splitZ (10496 / 16384)
  (.leaf (9752 / 16384) .product)
  (.leaf (9570 / 16384) (.projection (11897 / 16384) (2333 / 16384)))))
  (.leaf (10167 / 16384) (.projection (12362 / 16384) (3279 / 16384))))
  (.leaf (10079 / 16384) (.projection (11897 / 16384) (0 / 16384))))
  (.splitZ (10752 / 16384)
  (.splitR (5632 / 16384)
  (.leaf (9328 / 16384) .product)
  (.leaf (9926 / 16384) (.projection (12362 / 16384) (4693 / 16384))))
  (.leaf (9381 / 16384) (.projection (11897 / 16384) (3358 / 16384))))))
  (.leaf (8640 / 16384) .defect))
  (.splitZ (11264 / 16384)
  (.splitR (5120 / 16384)
  (.leaf (8640 / 16384) .product)
  (.leaf (8905 / 16384) (.projection (11897 / 16384) (6793 / 16384))))
  (.splitR (5120 / 16384)
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (4608 / 16384)
  (.splitS (11520 / 16384)
  (.splitZ (11520 / 16384)
  (.splitR (4352 / 16384)
  (.splitS (11392 / 16384)
  (.leaf (8658 / 16384) .product)
  (.leaf (8436 / 16384) .product))
  (.splitS (11392 / 16384)
  (.leaf (8580 / 16384) .product)
  (.leaf (8360 / 16384) .product)))
  (.leaf (8362 / 16384) (.projection (10836 / 16384) (0 / 16384))))
  (.splitZ (11520 / 16384)
  (.leaf (8360 / 16384) .product)
  (.splitR (4352 / 16384)
  (.splitS (11648 / 16384)
  (.leaf (8214 / 16384) .product)
  (.leaf (7992 / 16384) .product))
  (.leaf (8313 / 16384) (.projection (11120 / 16384) (2443 / 16384))))))
  (.leaf (8563 / 16384) (.projection (11391 / 16384) (3435 / 16384))))
  (.leaf (8362 / 16384) (.projection (10836 / 16384) (0 / 16384))))
  (.splitZ (11776 / 16384)
  (.leaf (7776 / 16384) .product)
  (.leaf (7713 / 16384) (.projection (10836 / 16384) (3511 / 16384)))))
  (.leaf (9136 / 16384) (.projection (11897 / 16384) (4911 / 16384))))))
  (.leaf (10349 / 16384) (.projection (12789 / 16384) (6793 / 16384)))))))
  (.leaf (7168 / 16384) .defect))
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.leaf (7168 / 16384) .product)
  (.leaf (7168 / 16384) (.projection (10836 / 16384) (14189 / 16384))))
  (.splitR (4096 / 16384)
  (.splitS (14336 / 16384)
  (.splitZ (14336 / 16384)
  (.splitR (2048 / 16384)
  (.splitS (13312 / 16384)
  (.splitZ (13312 / 16384)
  (.splitR (1024 / 16384)
  (.splitS (12800 / 16384)
  (.leaf (6944 / 16384) .product)
  (.leaf (5952 / 16384) .product))
  (.splitS (12800 / 16384)
  (.leaf (6720 / 16384) .product)
  (.leaf (5760 / 16384) .product)))
  (.leaf (5760 / 16384) .product))
  (.splitZ (13312 / 16384)
  (.leaf (5760 / 16384) .product)
  (.splitR (1024 / 16384)
  (.splitS (13824 / 16384)
  (.leaf (4960 / 16384) .product)
  (.leaf (3968 / 16384) .product))
  (.splitS (13824 / 16384)
  (.leaf (4800 / 16384) .product)
  (.splitZ (13824 / 16384)
  (.leaf (4800 / 16384) .product)
  (.splitR (1536 / 16384)
  (.splitS (14080 / 16384)
  (.leaf (4392 / 16384) .product)
  (.leaf (3904 / 16384) .product))
  (.splitS (14080 / 16384)
  (.leaf (4320 / 16384) .product)
  (.leaf (3840 / 16384) .defect))))))))
  (.splitS (13312 / 16384)
  (.splitZ (13312 / 16384)
  (.splitR (3072 / 16384)
  (.splitS (12800 / 16384)
  (.splitZ (12800 / 16384)
  (.splitR (2560 / 16384)
  (.leaf (6608 / 16384) .product)
  (.splitS (12544 / 16384)
  (.leaf (6960 / 16384) .product)
  (.leaf (6496 / 16384) .product)))
  (.leaf (6496 / 16384) .product))
  (.splitZ (12800 / 16384)
  (.leaf (6496 / 16384) .product)
  (.splitR (2560 / 16384)
  (.leaf (5664 / 16384) .product)
  (.splitS (13056 / 16384)
  (.leaf (6032 / 16384) .product)
  (.leaf (5568 / 16384) .defect)))))
  (.splitS (12800 / 16384)
  (.splitZ (12800 / 16384)
  (.splitR (3584 / 16384)
  (.splitS (12544 / 16384)
  (.leaf (6840 / 16384) .product)
  (.leaf (6384 / 16384) .defect))
  (.leaf (6832 / 16384) (.projection (10227 / 16384) (3584 / 16384))))
  (.leaf (6495 / 16384) (.projection (9551 / 16384) (0 / 16384))))
  (.leaf (5767 / 16384) (.projection (9551 / 16384) (5120 / 16384)))))
  (.leaf (5568 / 16384) .defect))
  (.splitZ (13312 / 16384)
  (.leaf (5376 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (13824 / 16384)
  (.splitZ (13824 / 16384)
  (.splitR (2560 / 16384)
  (.splitS (13568 / 16384)
  (.leaf (5192 / 16384) .product)
  (.leaf (4720 / 16384) .defect))
  (.leaf (4980 / 16384) (.projection (8793 / 16384) (3728 / 16384))))
  (.leaf (4720 / 16384) .defect))
  (.splitZ (13824 / 16384)
  (.leaf (4640 / 16384) .product)
  (.leaf (4013 / 16384) (.projection (7931 / 16384) (3798 / 16384)))))
  (.leaf (5750 / 16384) (.projection (9551 / 16384) (5321 / 16384)))))))
  (.leaf (3840 / 16384) .defect))
  (.splitZ (14336 / 16384)
  (.leaf (3584 / 16384) .product)
  (.splitR (2048 / 16384)
  (.splitS (15360 / 16384)
  (.splitZ (15360 / 16384)
  (.splitR (1024 / 16384)
  (.splitS (14848 / 16384)
  (.splitZ (14848 / 16384)
  (.splitR (512 / 16384)
  (.splitS (14592 / 16384)
  (.leaf (3528 / 16384) .product)
  (.leaf (3024 / 16384) .product))
  (.splitS (14592 / 16384)
  (.leaf (3472 / 16384) .product)
  (.leaf (2976 / 16384) .product)))
  (.leaf (2976 / 16384) .product))
  (.leaf (2640 / 16384) .concentration))
  (.splitS (14848 / 16384)
  (.splitZ (14848 / 16384)
  (.splitR (1536 / 16384)
  (.splitS (14592 / 16384)
  (.leaf (3416 / 16384) .product)
  (.leaf (2928 / 16384) .defect))
  (.splitS (14592 / 16384)
  (.leaf (3388 / 16384) .defect)
  (.leaf (3023 / 16384) (.projection (6926 / 16384) (3866 / 16384)))))
  (.leaf (2928 / 16384) .defect))
  (.leaf (2640 / 16384) .concentration)))
  (.leaf (2640 / 16384) .concentration))
  (.leaf (2460 / 16384) .concentration))
  (.leaf (3840 / 16384) (.projection (7931 / 16384) (7932 / 16384))))))
  (.leaf (7168 / 16384) (.projection (10836 / 16384) (10837 / 16384))))))
  (.splitS (12288 / 16384)
  (.leaf (12545 / 16384) (.projection (14188 / 16384) (9159 / 16384)))
  (.leaf (12288 / 16384) (.projection (14188 / 16384) (14189 / 16384)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem planeCertificate_valid : check rootBox planeCertificate = true := by
  decide +kernel

theorem geometry_energy {s z r μ : ℝ} (g : Geometry s z r μ) :
    1 - (1 - 2515 / 100000) * s ^ 2 ≤ energy μ := by
  have hrange : rootBox.contains s z r := by
    have hz₁ := g.hzs.trans g.hs₁
    norm_num [rootBox, Box.contains]
    exact ⟨⟨g.hs, g.hs₁⟩, ⟨g.hz, hz₁⟩, g.hr, g.hr₁⟩
  convert check_sound g planeCertificate rootBox hrange planeCertificate_valid using 1 <;> ring

end FrameSevenBoxes

/-! A finite algebraic moment bound for the planar frame exponent 16/9. -/


open scoped BigOperators
namespace FrameSeven

private def polyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

private def polyLower : List ℤ → ℤ
  | [] => 0
  | a :: p => a + min 0 (polyLower p)

private theorem lower_sound (p : List ℤ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (polyLower p : ℝ) ≤ polyEval p x := by
  induction p with
  | nil => simp [polyLower,polyEval]
  | cons a p ih =>
    simp only [polyLower, polyEval, Int.cast_add, Int.cast_min, Int.cast_zero, add_le_add_iff_left]
    rcases le_total 0 (polyLower p : ℝ) with h | h
    · rw [min_eq_left h]
      exact mul_nonneg h0 (le_trans h ih)
    · rw [min_eq_right h]
      exact le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h)] :
        (polyLower p : ℝ) ≤ x*(polyLower p : ℝ)) (mul_le_mul_of_nonneg_left ih h0)

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: polyAdd p q

private theorem eval_add (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd,polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd,polyEval]
    | cons b q =>
      simp only [polyAdd,polyEval,Int.cast_add,ih]
      ring

private theorem eval_scale (p : List ℤ) (a : ℤ) (x : ℝ) :
    polyEval (p.map (a*·)) x = a*polyEval p x := by
  induction p with
  | nil => simp [polyEval]
  | cons b p ih =>
    simp only [List.map_cons, polyEval, Int.cast_mul, ih]
    ring

private def polyConst (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: p => (a+b) :: p

private theorem eval_const (a : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyConst a p) x = a + polyEval p x := by
  cases p <;> simp [polyConst,polyEval,add_assoc]

/-- In the shifted coordinates, x ranges from zero to one. The first
component clears every power of the positive denominator. -/
private def affineShift (d i : ℤ) : List ℤ → ℤ × List ℤ
  | [] => (1,[])
  | a :: p =>
    let s := affineShift d i p
    (d*s.1, polyConst (a*d*s.1) (polyAdd (s.2.map (i*·)) (0::s.2)))

private theorem shift_positive (d i : ℤ) (hd : 0<d) (p : List ℤ) :
    0 < (affineShift d i p).1 := by
  induction p with
  | nil => change (0:ℤ)<1; decide
  | cons a p ih => exact mul_pos hd ih

private theorem eval_shift (d i : ℤ) (hd : 0<d) (p : List ℤ) (x : ℝ) :
    polyEval (affineShift d i p).2 x = ((affineShift d i p).1 : ℝ) *
      polyEval p (((i:ℝ)+x)/d) := by
  have hd' : (d:ℝ) ≠ 0 := (show (0:ℝ)<d by exact_mod_cast hd).ne'
  induction p with
  | nil => simp [affineShift,polyEval]
  | cons a p ih =>
    simp only [affineShift,eval_const,eval_add,eval_scale,polyEval,
      Int.cast_mul,Int.cast_zero,zero_add,ih]
    field_simp [hd']

private theorem piece (p : List ℤ) (d i : ℤ) (hd : 0<d)
    (hcheck : 0 ≤ polyLower (affineShift d i p).2) (x : ℝ)
    (hl : (i:ℝ) ≤ d*x) (hu : d*x ≤ (i:ℝ)+1) : 0 ≤ polyEval p x := by
  let w := (d:ℝ)*x-i
  have h0 : 0 ≤ w := sub_nonneg.mpr hl
  have h1 : w ≤ 1 := by dsimp [w]; linarith
  have hb := lower_sound (affineShift d i p).2 h0 h1
  have hlo : (0:ℝ) ≤ polyLower (affineShift d i p).2 := by exact_mod_cast hcheck
  have hv := le_trans hlo hb
  rw [eval_shift d i hd] at hv
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hx : ((i:ℝ)+w)/d=x := by dsimp [w]; field_simp [hd'.ne']; ring
  rw [hx] at hv
  have hpos : (0:ℝ) < (affineShift d i p).1 := by exact_mod_cast shift_positive d i hd p
  exact nonneg_of_mul_nonneg_right hv hpos

private def coefficients : List ℤ := [200000,-66756,-66756,-66756,-66756,-66756,-66756,-66756,-66756,-66756,123136,123136,123136,123136,123136,123136,123136,123136,123136,-139632,-139632,-139632,-139632,-139632,-139632,-139632,-139632,-139632,64608,64608,64608,64608,64608,64608,64608,64608,64608]

private theorem polynomial_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ polyEval coefficients x := by
  by_cases h2 : x ≤ (1:ℝ)/2
  · apply piece coefficients 2 0 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h3 : x ≤ (3:ℝ)/4
  · apply piece coefficients 4 2 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h4 : x ≤ (13:ℝ)/16
  · apply piece coefficients 16 12 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h5 : x ≤ (27:ℝ)/32
  · apply piece coefficients 32 26 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h6 : x ≤ (55:ℝ)/64
  · apply piece coefficients 64 54 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h7 : x ≤ (56:ℝ)/64
  · apply piece coefficients 64 55 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h8 : x ≤ (113:ℝ)/128
  · apply piece coefficients 128 112 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h9 : x ≤ (114:ℝ)/128
  · apply piece coefficients 128 113 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h10 : x ≤ (115:ℝ)/128
  · apply piece coefficients 128 114 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h11 : x ≤ (116:ℝ)/128
  · apply piece coefficients 128 115 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h12 : x ≤ (117:ℝ)/128
  · apply piece coefficients 128 116 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h13 : x ≤ (118:ℝ)/128
  · apply piece coefficients 128 117 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h14 : x ≤ (60:ℝ)/64
  · apply piece coefficients 64 59 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  apply piece coefficients 16 15 (by decide) (by decide +kernel) x <;> norm_num <;> linarith

/-- Scalar polynomial minorant at the exponent 16/9 in squared inner products. -/
theorem scalar_gain (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    8005*(1-(2*t-1)^2) + 2670*(2*t-1)^2*(1-(2*t-1)^2)
    + 1976*((2*t-1)^3-(2*t-1)) + 2019*((2*t-1)^5-(2*t-1)) ≤
      200000*(t^(8/9:ℝ)-t) := by
  let u := t^(1/9:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg ht _
  have h9 : u^9=t := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h8 : u^8=t^(8/9:ℝ) := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hu1 : u ≤ 1 := by
    by_contra! h
    have h' : (1:ℝ)^9 < u^9 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    rw [h9] at h'
    norm_num at h'
    linarith only [h',ht1]
  have hpoly := polynomial_positive u hu hu1
  rw [← h8, ← h9]
  apply sub_nonneg.mp
  calc
    0 ≤ u^8*(1-u)*polyEval coefficients u :=
      mul_nonneg (mul_nonneg (pow_nonneg hu _) (sub_nonneg.mpr hu1)) hpoly
    _ = _ := by norm_num [coefficients,polyEval]; ring

def gram {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i*a j+b i*b j

noncomputable def gain (d : ℝ) : ℝ := ((1+d)/2)^(8/9:ℝ)-(1+d)/2

private theorem gram_abs {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1)
    (i j : Fin n) : |gram a b i j| ≤ 1 := by
  have he : (gram a b i j)^2+(a i*b j-b i*a j)^2=1 := by
    calc
      _ = ((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  nlinarith only [he,sq_nonneg (a i*b j-b i*a j), sq_abs (gram a b i j),
    abs_nonneg (gram a b i j)]

private theorem gram_first {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, gram a b i j := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, a i), sq_nonneg (∑ i, b i)]

private theorem gram_cubic {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    3*(∑ i,∑ j,gram a b i j) ≤ 4*(∑ i,∑ j,(gram a b i j)^3) := by
  let x (i : Fin n) := (a i)^3-3*a i*(b i)^2
  let y (i : Fin n) := 3*(a i)^2*b i-(b i)^3
  have hp (i j : Fin n) : 4*(gram a b i j)^3-3*gram a b i j=gram x y i j := by
    calc
      _ = 4*(gram a b i j)^3-3*gram a b i j*((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by simp [h]
      _ = _ := by dsimp [gram,x,y]; ring
  have hh : 0 ≤ ∑ i, ∑ j, (4*(gram a b i j)^3-3*gram a b i j) := by
    simpa only [hp] using (gram_first x y)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  linarith only [hh]

private theorem gram_fifth {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (gram a b i j)^5 := by
  have h (i j : Fin n) : (gram a b i j)^5 =
      (a i)^5*(a j)^5+5*((a i^4*b i)*(a j^4*b j))+
      10*((a i^3*b i^2)*(a j^3*b j^2))+10*((a i^2*b i^3)*(a j^2*b j^3))+
      5*((a i*b i^4)*(a j*b j^4))+(b i)^5*(b j)^5 := by unfold gram; ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, (a i)^5), sq_nonneg (∑ i, (a i)^4*b i),
    sq_nonneg (∑ i, (a i)^3*(b i)^2), sq_nonneg (∑ i, (a i)^2*(b i)^3),
    sq_nonneg (∑ i, a i*(b i)^4), sq_nonneg (∑ i, (b i)^5)]

/-- The first two even moments control the energy correction for N unit
vectors at p=16/9. The constants are integers scaled by 100000. -/
theorem seven_moment {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    8005*(∑ i, ∑ j, (1-(gram a b i j)^2))+
    2670*(∑ i, ∑ j, (gram a b i j)^2*(1-(gram a b i j)^2))-
    2513*(∑ i, ∑ j, gram a b i j) ≤ 200000*(∑ i, ∑ j, gain (gram a b i j)) := by
  have hp (i j : Fin n) :
      8005*(1-(gram a b i j)^2)+2670*((gram a b i j)^2*(1-(gram a b i j)^2))+
      1976*((gram a b i j)^3-gram a b i j)+2019*((gram a b i j)^5-gram a b i j) ≤
      200000*gain (gram a b i j) := by
    let d := gram a b i j
    have ha := abs_le.mp (gram_abs a b h i j)
    have ht : 0≤(1+d)/2 := by dsimp [d]; linarith only [ha.1]
    have ht1 : (1+d)/2≤1 := by dsimp [d]; linarith only [ha.2]
    have hs := scalar_gain ((1+d)/2) ht ht1
    rw [show 2*((1+d)/2)-1=d by ring] at hs
    simpa only [d,gain,mul_assoc] using hs
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh ⊢
  linarith only [hh,gram_cubic a b h,gram_fifth a b]


/-- A unit rotation simultaneously diagonalizes a planar symmetric matrix and
places the greater diagonal coefficient on the first axis. -/
private theorem principal_pair (A B : ℝ) :
    ∃ c t : ℝ, c^2+t^2=1 ∧ (c^2-t^2)*B-2*c*t*A=0 ∧
      0 ≤ (c^2-t^2)*A+2*c*t*B := by
  by_cases hb : B=0
  · subst B
    by_cases ha : 0 ≤ A
    · exact ⟨1,0,by norm_num,by ring,by simpa using ha⟩
    · exact ⟨0,1,by norm_num,by ring,by simpa using (le_of_not_ge ha)⟩
  let R := Real.sqrt (A^2+B^2)
  let u := R+A
  let W := Real.sqrt (u^2+B^2)
  have hr : R^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hb2 : 0 < B^2 := sq_pos_of_ne_zero hb
  have hu : 0 ≤ u := by
    have hr' : -A ≤ R := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg B])
    dsimp [u]; linarith only [hr']
  have hw : 0 < W := Real.sqrt_pos.2 (by linarith only [sq_nonneg u,hb2])
  have hw2 : W^2=u^2+B^2 := Real.sq_sqrt (by positivity)
  have hsub : u^2-B^2=2*A*u := by dsimp [u]; nlinarith only [hr]
  refine ⟨u/W,B/W,?_,?_,?_⟩
  · field_simp [hw.ne']; nlinarith only [hw2]
  · have hh : (u^2-B^2)*B-2*u*B*A=0 := by rw [hsub]; ring
    field_simp [hw.ne']; nlinarith only [hh]
  · have hh : 0 ≤ (u^2-B^2)*A+2*u*B*B := by
      rw [hsub]
      nlinarith only [mul_nonneg hu (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    calc
      0 ≤ ((u^2-B^2)*A+2*u*B*B)/W^2 := div_nonneg hh (sq_nonneg _)
      _ = _ := by field_simp [hw.ne']

theorem exists_principal_coordinates {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i, (a i)^2+(b i)^2=1) :
    ∃ x y : Fin n → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
      (∀ i j, gram x y i j=gram a b i j) ∧
      (∑ i, x i*y i)=0 ∧ (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := by
  let A := (∑ i, (a i)^2) - ∑ i, (b i)^2
  let B := 2*∑ i, a i*b i
  obtain ⟨c,t,hct,hcross,hdiag⟩ := principal_pair A B
  let x (i : Fin n) := c*a i+t*b i
  let y (i : Fin n) := c*b i-t*a i
  have hg (i j : Fin n) : gram x y i j=gram a b i j := by
    calc
      _ = (c^2+t^2)*gram a b i j := by dsimp [gram,x,y]; ring
      _ = _ := by rw [hct,one_mul]
  refine ⟨x,y,?_,hg,?_,?_⟩
  · intro i
    simpa only [gram, ← sq] using (hg i i).trans (by simpa only [gram, ← sq] using h i)
  · have refl (i : Fin n) : 2*(x i*y i) =
        (2*(c^2-t^2))*(a i*b i) - (2*c*t)*((a i)^2-(b i)^2) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hcross
    nlinarith only [he,hcross]
  · have refl (i : Fin n) : (x i)^2-(y i)^2 =
        (c^2-t^2)*((a i)^2-(b i)^2) + (4*c*t)*(a i*b i) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hdiag
    nlinarith only [he,hdiag]


theorem principal_energy (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (hc : (∑ i, x i*y i)=0) (hminor : (∑ i,(y i)^2) ≤ ∑ i,(x i)^2) :
    let μ := ∑ i,(y i)^2
    let S2 := (∑ i,x i)^2+(∑ i,y i)^2
    0 ≤ μ ∧ μ ≤ 7/2 ∧
      2*μ*(7-μ)*(8005+2670*max 0 (1-2*μ))-2515*S2 ≤
      200000*(∑ i,∑ j,gain (gram x y i j)) := by
  intro μ S2
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have tr : (∑ i,(x i)^2)+μ=7 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => h i
    simpa [μ, Finset.sum_add_distrib] using hh
  refine ⟨hμ,by dsimp [μ] at *; linarith only [tr,hminor],?_⟩
  have h1 : (∑ i, ∑ j, gram x y i j)=S2 := by
    simp only [gram,S2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have he (i j : Fin 7) : (gram x y i j)^2 =
      (x i)^2*(x j)^2 + 2*((x i*y i)*(x j*y j)) + (y i)^2*(y j)^2 := by
    unfold gram; ring
  have hB : (∑ i,∑ j, (1-(gram x y i j)^2))=2*μ*(7-μ) := by
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,hc]
    rw [show (∑ i,(x i)^2)=7-μ by linarith only [tr]]
    change 7*(7*(1:ℝ)) - _ = _
    dsimp [μ]; ring
  have hi (i j : Fin 7) : (gram x y i j)^2+(x i*y j-x j*y i)^2=1 := by
    calc
      _ = ((x i)^2+(y i)^2)*((x j)^2+(y j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  have hd (i j : Fin 7) : 1-(gram x y i j)^2 ≤ 2*μ := by
    by_cases hij : i=j
    · subst j
      have hh := hi i i
      nlinarith only [hh,hμ]
    · have hp : (y i)^2+(y j)^2 ≤ μ := by
        calc
          _ = ∑ k ∈ ({i,j} : Finset (Fin 7)), (y k)^2 := by simp [hij]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => sq_nonneg _)
      have hxi : (x i)^2 ≤ 1 := by linarith only [h i,sq_nonneg (y i)]
      have hxj : (x j)^2 ≤ 1 := by linarith only [h j,sq_nonneg (y j)]
      nlinarith only [hi i j, hp, sq_nonneg (x i*y j+x j*y i),
        mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg (y j)),
        mul_nonneg (sub_nonneg.mpr hxj) (sq_nonneg (y i))]
  have point (i j : Fin 7) :
      max 0 (1-2*μ)*(1-(gram x y i j)^2) ≤ (gram x y i j)^2*(1-(gram x y i j)^2) := by
    apply mul_le_mul_of_nonneg_right (max_le (sq_nonneg _) (by linarith only [hd i j]))
    nlinarith only [hi i j,sq_nonneg (x i*y j-x j*y i)]
  have hb4 := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => point i j
  simp only [← Finset.mul_sum,hB] at hb4
  have hh := seven_moment x y h
  rw [hB,h1] at hh
  have hS2 : 0 ≤ S2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hh,hb4,hS2]


private theorem coordinate_rounding (k : ℕ) (d : Fin (2*k+1) → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    (1 - |∑ i, d i| ≤ ∑ i, (1 - |d i|)) ∧ (1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2)) := by
  classical
  let r (i : Fin (2*k+1)) := 1 - |d i|
  let sign (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin (2*k+1)) : ℝ := sign i
  have ha (i : Fin (2*k+1)) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin (2*k+1)) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin (2*k+1)) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin (2*k+1)) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - ((2*k+1:ℕ):ℤ) := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      push_cast
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - (2*(k:ℤ)+1)
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (lt_of_not_ge h)]; omega
    change (1:ℝ) ≤ |∑ i, (sign i : ℝ)|
    exact_mod_cast hh
  have herr := Finset.abs_sum_le_sum_abs (fun i => σ i - d i) Finset.univ
  simp only [Finset.sum_sub_distrib, he] at herr
  have htri : |∑ i, σ i| ≤ |(∑ i, σ i) - ∑ i, d i| + |∑ i, d i| := by
    calc
      _ = |((∑ i, σ i) - ∑ i, d i) + ∑ i, d i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hD : 1 - |∑ i, d i| ≤ ∑ i, r i := by linarith
  refine ⟨hD, ?_⟩
  have hterm (i : Fin (2*k+1)) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin (2*k+1)) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin (2*k+1)) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith)
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]



/-- The horizontal moment and the maximal individual projection defect give
three simultaneous lower bounds for the vertical second moment. -/
theorem coordinate_bounds (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2) :
    let μ := ∑ i,(y i)^2
    ∃ z r : ℝ, 0 ≤ z ∧ z ≤ s ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1-s^2 ≤ μ ∧
      (2-r)*(1-z) ≤ μ ∧ r*(2-r)+(max 0
        (Real.sqrt (r*(2-r))-Real.sqrt (s^2-z^2)))^2/6 ≤ μ := by
  intro μ
  classical
  let d (i : Fin 7) := 1-|x i|
  let z := |∑ i,x i|
  have hx (i : Fin 7) : |x i| ≤ 1 := by
    nlinarith only [h i,sq_nonneg (y i),sq_abs (x i),abs_nonneg (x i)]
  have hdx (i : Fin 7) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hdle (i : Fin 7) : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    d Finset.univ_nonempty
  let r := d j
  have hmax (i : Fin 7) : d i ≤ r := hj i (Finset.mem_univ _)
  have hy2 (i : Fin 7) : (y i)^2=d i*(2-d i) := by
    dsimp [d]; nlinarith only [h i,sq_abs (x i)]
  have hσ := coordinate_rounding 3 x (fun i => by nlinarith only [h i,sq_nonneg (y i)])
  have hz : z^2=(∑ i,x i)^2 := sq_abs _
  have hsum : (∑ i, (1-(x i)^2))=μ := Finset.sum_congr rfl fun i _ =>
    (by linarith only [h i])
  have hδ : 1-s^2 ≤ μ := by
    linarith only [hσ.2,hsum,hs2,sq_nonneg (∑ i,y i)]
  have hzr : z ≤ s := by nlinarith only [hz,hs2,hs,abs_nonneg (∑ i,x i),sq_nonneg (∑ i,y i)]
  have hscaled : (2-r)*(1-z) ≤ μ := by
    calc
      _ ≤ (2-r)*(∑ i,d i) := mul_le_mul_of_nonneg_left hσ.1 (by linarith only [hdle j])
      _ = ∑ i,(2-r)*d i := Finset.mul_sum ..
      _ ≤ μ := Finset.sum_le_sum fun i _ => by
        rw [hy2]; nlinarith only [mul_nonneg (hdx i) (sub_nonneg.mpr (hmax i))]
  refine ⟨z,r,abs_nonneg _,hzr,hdx j,hdle j,hδ,hscaled,?_⟩
  let rest : Finset (Fin 7) := Finset.univ.erase j
  have hc : rest.card=6 := by simp [rest]
  have hrest : (∑ i ∈ rest,y i)+y j=∑ i,y i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hrest2 : (∑ i ∈ rest,(y i)^2)+(y j)^2=μ :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hcs := sq_sum_le_card_mul_sum_sq (s:=rest) (f:=y)
  rw [hc] at hcs
  norm_num only [Nat.cast_ofNat] at hcs
  have hsqrtj : Real.sqrt (r*(2-r))=|y j| := by
    change Real.sqrt (d j*(2-d j))=_
    rw [← hy2,Real.sqrt_sq_eq_abs]
  have hsqrty : Real.sqrt (s^2-z^2)=|∑ i,y i| := by
    rw [show s^2-z^2=(∑ i,y i)^2 by linarith only [hs2,hz],Real.sqrt_sq_eq_abs]
  have htri : |y j| ≤ |∑ i,y i|+|∑ i ∈ rest,y i| := by
    calc
      _ = |(∑ i,y i) - ∑ i ∈ rest,y i| := by congr 1; linarith only [hrest]
      _ ≤ _ := abs_sub _ _
  have hle : max 0 (|y j|-|∑ i,y i|) ≤ |∑ i ∈ rest,y i| :=
    max_le (abs_nonneg _) (by linarith only [htri])
  have hp := mul_self_le_mul_self (le_max_left 0 _) hle
  rw [hsqrtj,hsqrty]
  nlinarith only [hp,sq_abs (∑ i ∈ rest,y i),hcs,hrest2,hy2 j]

private theorem cross_unit_bound {u v w z : ℝ} (hu : u^2+v^2=1)
    (hw : w^2+z^2=1) (hs : u*w ≤ 0) (hh : v^2+z^2 ≤ 1) :
    1+u*w+v*z ≤ v^2+z^2 := by
  have hid : (u*w)^2-(v*z)^2 = 1-v^2-z^2 := by
    calc
      _ = (u^2)*(w^2) - (v*z)^2 := by ring
      _ = _ := by rw [show u^2=1-v^2 by linarith, show w^2=1-z^2 by linarith]; ring
  have h₁ : v*z ≤ -(u*w) := by
    by_contra! bad
    have hpos : 0 < (v*z - (-(u*w))) * (v*z + (-(u*w))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hpos,hid,hh]
  have h₂ : -(u*w)+v*z ≤ 1 := by
    nlinarith only [hu,hw,sq_nonneg (u+w),sq_nonneg (v-z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),hid]

private theorem small_scalar {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsmall : t ≤ (6/(7+s))^9) : (1+s)*t ≤ 6*(t^(8/9:ℝ)-t) := by
  let u := t^(1/9:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg ht _
  have h9 : u^9=t := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h8 : u^8=t^(8/9:ℝ) := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hpos : 0 < 7+s := by linarith only [hs]
  have hu' : u ≤ 6/(7+s) := by
    by_contra! hl
    have hp : (6/(7+s))^9 < u^9 := pow_lt_pow_left₀ hl (by positivity) (by decide)
    linarith only [hp,h9,hsmall]
  have hm := (le_div_iff₀ hpos).mp hu'
  rw [← h8, ← h9]
  nlinarith only [mul_nonneg (show 0 ≤ u^8 by positivity) (sub_nonneg.mpr hm)]

private theorem small_partition (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) < 1) :
    ∃ A : Finset (Fin 7), A.card=3 ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ, x i*x j ≤ 0 := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let σ (i : Fin 7) : ℝ := if i ∈ A then 1 else -1
  have mem (i : Fin 7) : i ∈ A ↔ 0 ≤ x i := by simp [A]
  have mem' (i : Fin 7) : i ∈ Aᶜ ↔ x i < 0 := by simp [A]
  have hx (i : Fin 7) : |x i| ≤ 1 := by
    exact abs_le_of_sq_le_sq (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hm (i : Fin 7) : |σ i - x i| ≤ (y i)^2 := by
    have hb := abs_le.mp (hx i)
    have he : |σ i - x i| = 1 - |x i| := by
      by_cases hp : i ∈ A
      · simp [σ,hp,abs_of_nonneg ((mem i).mp hp), abs_of_nonneg (sub_nonneg.mpr hb.2)]
      · have hn := (mem' i).mp (Finset.mem_compl.mpr hp)
        simp [σ,hp,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [he]
    nlinarith only [h i,sq_abs (x i),
      mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr (hx i))]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => σ i - x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i)
  rw [Finset.sum_sub_distrib] at herr
  have hb : |∑ i, x i| ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hs2,sq_nonneg (∑ i,y i)]) hs
  have ha : |∑ i, σ i| < 2 := by
    have ht := abs_add_le ((∑ i,σ i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at ht
    linarith only [ht,herr,hμ,hb,hs1]
  have e : (∑ i,σ i) = (A.card:ℝ) - Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A σ]
    have ep (i : Fin 7) (hi : i ∈ A) : σ i=1 := if_pos hi
    have en (i : Fin 7) (hi : i ∈ Aᶜ) : σ i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl ep,Finset.sum_congr rfl en]
    <;> ring
  rw [e, abs_lt] at ha
  have hp : A.card < Aᶜ.card + 2 := by
    exact_mod_cast (show (A.card:ℝ) < Aᶜ.card+2 by linarith only [ha.2])
  have hn : Aᶜ.card < A.card + 2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ) < A.card+2 by linarith only [ha.1])
  have hc : A.card + Aᶜ.card = 7 := by simp
  by_cases hh : A.card=3
  · exact ⟨A,hh,fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos
      ((mem i).mp hi) ((mem' j).mp hj).le⟩
  · refine ⟨Aᶜ,by omega,?_⟩
    intro i hi j hj
    have hj' : j ∈ A := by simpa using hj
    exact mul_nonpos_of_nonpos_of_nonneg ((mem' i).mp hi).le ((mem j).mp hj')

private theorem small_cross_moment (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (A : Finset (Fin 7)) (hA : A.card=3) :
    3*(1-s) ≤ (∑ i ∈ A, ∑ j ∈ Aᶜ, (1+gram x y i j)/2) +
      ∑ i ∈ Aᶜ, ∑ j ∈ A, (1+gram x y i j)/2 := by
  classical
  let ax := ∑ i ∈ A, x i
  let ay := ∑ i ∈ A, y i
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have he (S U : Finset (Fin 7)) : (∑ i ∈ S, ∑ j ∈ U, gram x y i j) =
      (∑ i ∈ S, x i)*(∑ j ∈ U, x j) + (∑ i ∈ S,y i)*(∑ j ∈ U,y j) := by
    simp only [gram,Finset.sum_add_distrib, Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  have hnorm : ax^2+ay^2 ≤ 9 := by
    change (∑ i ∈ A,x i)^2+(∑ i ∈ A,y i)^2 ≤ 9
    rw [sq,sq,← he]
    have hh := Finset.sum_le_sum (s:=A) fun i _ =>
      Finset.sum_le_sum (s:=A) fun j _ => (abs_le.mp (gram_abs x y h i j)).2
    norm_num [hA] at hh
    exact hh
  have hdet : (X*ax+Y*ay)^2 + (X*ay-Y*ax)^2 = s^2*(ax^2+ay^2) := by
    change _ = _ * _
    rw [hs2]
    dsimp [X,Y]
    ring
  have hdot : -(3*s) ≤ X*ax+Y*ay := (abs_le_of_sq_le_sq'
      (by nlinarith only [hdet,sq_nonneg (X*ay-Y*ax),
                  mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hnorm)] :
        (X*ax+Y*ay)^2 ≤ (3*s)^2) (by linarith only [hs])).1
  have hx : (∑ i ∈ Aᶜ, x i) = X-ax := by
    have := Finset.sum_add_sum_compl A x
    dsimp [X,ax]; linarith
  have hy : (∑ i ∈ Aᶜ, y i) = Y-ay := by
    have := Finset.sum_add_sum_compl A y
    dsimp [Y,ay]; linarith
  have hc : Aᶜ.card=4 := by
    have hn : A.card + Aᶜ.card = 7 := by simp
    omega
  have e (U V : Finset (Fin 7)) :
      (∑ i ∈ U, ∑ j ∈ V, (1+gram x y i j)/2) =
      ((U.card:ℝ)*V.card + (∑ i ∈ U,x i)*(∑ j ∈ V,x j)
        + (∑ i ∈ U,y i)*(∑ j ∈ V,y j))/2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul,he]
    ring
  rw [e,e,hA,hc,hx,hy]
  change _ ≤ (((3:ℕ):ℝ)*((4:ℕ):ℝ) + ax*(X-ax) + ay*(Y-ay))/2 +
    (((4:ℕ):ℝ)*((3:ℕ):ℝ) + (X-ax)*ax + (Y-ay)*ay)/2
  nlinarith only [hnorm,hdot]

private theorem small_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have hh (i : Fin n) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [hh, Finset.sum_add_distrib]
  ring

theorem seven_small (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) ≤ 2*(6/(7+s))^9) :
    1-s^2 ≤ 2*(∑ i,∑ j,gain (gram x y i j)) := by
  classical
  let T (i j : Fin 7) := (1+gram x y i j)/2
  let G (i j : Fin 7) := gain (gram x y i j)
  have rbound : 6/(7+s) ≤ (6/7 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0<7+s)).mpr
    linarith only [hs]
  have small : (∑ i,(y i)^2) < 1 := by
    have eh := pow_le_pow_left₀ (by positivity : 0 ≤ 6/(7+s)) rbound 9
    norm_num at eh
    linarith only [hμ,eh]
  obtain ⟨A,hA,hopp⟩ := small_partition x y h s hs hs1 hs2 small
  have hT (i j : Fin 7) : 0 ≤ T i j ∧ T i j ≤ 1 := by
    have hh := abs_le.mp (gram_abs x y h i j)
    dsimp [T]
    constructor <;> linarith only [hh.1,hh.2]
  have gg (i j : Fin 7) : 0 ≤ G i j :=
    sub_nonneg.mpr (Real.self_le_rpow_of_le_one (hT i j).1 (hT i j).2 (by norm_num))
  have cross (i j : Fin 7) (hh : i≠j) (ho : x i*x j ≤ 0) : (1+s)*T i j ≤ 6*G i j := by
    have hy : (y i)^2+(y j)^2 ≤ ∑ k,(y k)^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin 7)), (y k)^2 := by simp [hh]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    have bh := cross_unit_bound (h i) (h j) ho (hy.trans small.le)
    apply small_scalar hs (hT i j).1
    change (1+(x i*x j+y i*y j))/2 ≤ _
    linarith only [bh,hy,hμ]
  have sumCross (U V : Finset (Fin 7)) (hd : ∀ i ∈ U, ∀ j ∈ V, i≠j ∧ x i*x j≤0) :
      (1+s)*(∑ i ∈ U,∑ j ∈ V,T i j) ≤ 6*(∑ i ∈ U,∑ j ∈ V,G i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      cross i j (hd i hi j hj).1 (hd i hi j hj).2
  have dis (i : Fin 7) (hi : i ∈ A) (j : Fin 7) (hj : j ∈ Aᶜ) : i≠j :=
    fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hab := sumCross A Aᶜ (fun i hi j hj => ⟨dis i hi j hj,hopp i hi j hj⟩)
  have hba := sumCross Aᶜ A (fun i hi j hj => ⟨(dis j hj i hi).symm,by rw [mul_comm]; exact hopp j hj i hi⟩)
  have hm := mul_le_mul_of_nonneg_left (small_cross_moment x y h s hs hs2 A hA)
    (show 0≤1+s by linarith only [hs])
  change (1+s)*(3*(1-s)) ≤ (1+s)*((∑ i ∈ A,∑ j ∈ Aᶜ,T i j)+(∑ i ∈ Aᶜ,∑ j ∈ A,T i j)) at hm
  have self (S : Finset (Fin 7)) : 0 ≤ ∑ i ∈ S,∑ j ∈ S,G i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gg i j
  change 1-s^2 ≤ 2*(∑ i,∑ j,G i j)
  rw [small_split A G]
  nlinarith only [hab,hba,hm,self A,self Aᶜ]

private theorem first_gram_eq (x y : Fin 7 → ℝ) :
    (∑ i,∑ j,gram x y i j)=(∑ i,x i)^2+(∑ i,y i)^2 := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem seven_gap (a b : Fin 7 → ℝ) (hu : ∀ i,(a i)^2+(b i)^2=1) :
    1-((∑ i,a i)^2+(∑ i,b i)^2) ≤ 2*(∑ i,∑ j,gain (gram a b i j)) := by
  obtain ⟨x,y,h,hgram,hxy,hminor⟩ := exists_principal_coordinates a b hu
  let μ := ∑ i,(y i)^2
  let s := Real.sqrt ((∑ i,x i)^2+(∑ i,y i)^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2 := Real.sq_sqrt (by positivity)
  have hs2' : s^2=(∑ i,a i)^2+(∑ i,b i)^2 := by
    rw [hs2,← first_gram_eq x y,← first_gram_eq a b]
    simp only [hgram]
  rw [← hs2']
  have htarget : 1-s^2 ≤ 2*(∑ i,∑ j,gain (gram x y i j)) := by
    by_cases hlarge : 1 ≤ s
    · have hpoint (i j : Fin 7) : 0 ≤ gain (gram x y i j) := by
        let t := (1+gram x y i j)/2
        have hh := abs_le.mp (gram_abs x y h i j)
        have ht : 0 ≤ t := by dsimp [t]; linarith only [hh.1]
        have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hh.2]
        change 0 ≤ t^(8/9:ℝ)-t
        apply sub_nonneg.mpr
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0:ℝ) ≤ 8/9)
            (by norm_num : (8/9:ℝ) ≤ 1))
      have hsum : 0 ≤ ∑ i,∑ j,gain (gram x y i j) := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hpoint i j
      nlinarith only [hsum,hlarge,sq_nonneg (s-1)]
    have hs1 := le_of_not_ge hlarge
    by_cases hsmall : μ ≤ 2*(6/(7+s))^9
    · exact seven_small x y h s hs hs1 hs2 hsmall
    obtain ⟨hμ,hμ1,hen⟩ := principal_energy x y h hxy hminor
    obtain ⟨z,r,hz,hzs,hr,hr1,hδ,hrz,hrp⟩ := coordinate_bounds x y h s hs hs2
    have hg : FrameSevenBoxes.Geometry s z r μ :=
      ⟨hs,hs1,hz,hzs,hr,hr1,hμ,hμ1,hδ,hrz,hrp,le_of_not_ge hsmall⟩
    have hbox := FrameSevenBoxes.geometry_energy hg
    unfold FrameSevenBoxes.energy at hbox
    rw [← hs2] at hen
    change 2*μ*(7-μ)*(8005+2670*max 0 (1-2*μ))-2515*s^2 ≤ _ at hen
    nlinarith only [hen,hbox]
  simpa only [hgram] using htarget

end FrameSeven

namespace FrameTransition

open FrameCore

theorem seven_axis_minimizes (X : Configuration 7) (hX : UnitConfiguration X) :
    framePotential (16/9) (repeatedAxes 3) ≤ framePotential (16/9) X := by
  let a := x₂ X
  let b := y₂ X
  have hu (i : Fin 7) : (a i)^2+(b i)^2=1 := unit₂ hX i
  have hgain := FrameSeven.seven_gap a b hu
  have hmoment : (∑ i,a i)^2+(∑ i,b i)^2=momentSq X := rfl
  have he (i j : Fin 7) : FrameSeven.gain (FrameSeven.gram a b i j)=
      Real.rpow |dot X i j| (16/9)-dot X i j^2 := by
    change ((1+dot₂ X i j)/2)^(8/9:ℝ)-(1+dot₂ X i j)/2=_
    rw [dot₂_eq hX,show (1+(2*dot X i j^2-1))/2=dot X i j^2 by ring]
    congr 1
    rw [← sq_abs (dot X i j), ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  have htotal : (∑ i,∑ j,FrameSeven.gain (FrameSeven.gram a b i j))=
      total (16/9) X - total 2 X := by
    simp only [he,total,Finset.sum_sub_distrib,dot_rpow_two]
  rw [hmoment,htotal] at hgain
  have hxt := potential_add_card (16/9) hX
  have hx2 := total_two hX
  have hat := potential_add_card 2 (axis_unit 3)
  have ha2 := total_two (axis_unit 3)
  have hma : momentSq (repeatedAxes 3) = 1 := by
    simp [momentSq, axis_momentX, axis_momentY]
  rw [hma] at ha2
  rw [axis_power 3 (by norm_num : (0:ℝ)<16/9)]
  norm_num at hxt hx2 hat ha2
  linarith only [hgain,hxt,hx2,hat,ha2]

theorem seven_cutoff_lower : (16 : ℝ)/9 ≤ transition 3 := by
  change _ ≤ sSup (goodCutoffs 3)
  apply le_csSup (good_bounded 3 (by decide))
  intro p hp hlt X hX
  rw [axis_power 3 hp, ← axis_power 3 (show 0 < (16:ℝ)/9 by norm_num)]
  exact (seven_axis_minimizes X hX).trans (potential_antitone hX hp.le hlt.le)

end FrameTransition

end


section

open scoped BigOperators

namespace FrameCompetitor

/-- The diagonal [1/1] Padé upper estimate, before division. -/
private theorem exp_linear_bound {x : ℝ} (hx : 0 ≤ x) :
    (2 - x) * Real.exp x ≤ 2 + x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  let f : ℝ → ℝ := fun t => (2 - t) * Real.exp t - (2 + t)
  let g : ℝ → ℝ := fun t => (1 - t) * Real.exp t - 1
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hl : HasDerivAt (fun s : ℝ => 2 - s) (0 - 1) t :=
      (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
    have hr : HasDerivAt (fun s : ℝ => 2 + s) 1 t := (hasDerivAt_id t).const_add 2
    convert! (hl.mul (Real.hasDerivAt_exp t)).sub hr using 1 <;> try rfl
    dsimp [g]
    ring
  have hc : ContinuousOn f (Set.Icc 0 x) := fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope f g h hc (fun t _ => hd t)
  have he' : g c * (x - 0) = f x - f 0 :=
    (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  have hneg : g c ≤ 0 := by
    have h₀ : 1 - c ≤ Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
    have h₁ := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos c).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₁
    exact sub_nonpos.mpr h₁
  have hf : f 0 = 0 := by norm_num [f]
  have hfx : f x ≤ 0 := by
    linarith only [he', hf, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr h.le)]
  exact sub_nonpos.mp hfx

private theorem exp_scaled_bound {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hx : x ≤ 2 * a / b) :
    (b - a) * (Real.exp x - 1) ≤ 2 * a := by
  let t := 2 * a / b
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h := mul_le_mul_of_nonneg_left (exp_linear_bound ht) hb.le
  have hbt : t * b = 2 * a := div_mul_cancel₀ _ hb.ne'
  have he : Real.exp x ≤ Real.exp t := Real.exp_le_exp.mpr hx
  have h' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)
  linarith only [h, hbt, congrArg (fun z : ℝ => z * Real.exp t) hbt, h']

private theorem log_twenty_lt_three : Real.log 20 < 3 := by
  have h : Real.log ((20 : ℝ) ^ (31 : ℕ)) < Real.log ((2 : ℝ) ^ (134 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

private theorem log_n_bound {n : ℝ} (hn : 0 < n) :
    Real.log n ≤ 2 + n / 20 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < n / 20 by positivity)
  rw [Real.log_div hn.ne' (by norm_num)] at h
  linarith only [h, log_twenty_lt_three]

private theorem log_half_bound {n : ℝ} (hn : 9 ≤ n) :
    -Real.log ((1 - 1 / n) / 2) ≤ 52 / 75 + 1 / (n - 1) := by
  have hn₀ : 0 < n := by linarith only [hn]
  have hn₁ : 0 < n - 1 := by linarith only [hn]
  have hb : 0 < (1 - 1 / n) / 2 := by
    have h₁ : 1 / n < 1 := (div_lt_iff₀ hn₀).mpr (by linarith only [hn])
    linarith only [h₁]
  have he : 1 / ((1 - 1 / n) / 2) = 2 * (1 + 1 / (n - 1)) := by
    apply (div_eq_iff hb.ne').mpr
    field_simp [hn₀.ne', hn₁.ne'] <;> ring
  calc
    _ = Real.log (1 / ((1 - 1 / n) / 2)) := by
      simpa only [one_div] using (Real.log_inv ((1 - 1 / n) / 2)).symm
    _ = Real.log 2 + Real.log (1 + 1 / (n - 1)) := by
      rw [he, Real.log_mul (by norm_num) (by positivity)]
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n - 1) by positivity)
      linarith only [h, Real.log_two_lt_d9]

set_option maxHeartbeats 900000 in
/-- A positive quartic remainder handles every size, including the first
comparison at upper size nine. -/
private theorem exponential_comparison {n x y : ℝ} (hn : 9 ≤ n)
    (hx : x ≤ 2 * (52 * n + 23) / (225 * n * (n - 1)))
    (hy : y ≤ 2 * (n + 40) / (30 * n)) :
    2 * n * (n - 1) * (Real.exp x - 1) + (n - 3) * Real.exp y < 2 * n := by
  have hn₀ : 0 < n := by linarith only [hn]
  have hn₁ : 0 < n - 1 := by linarith only [hn]
  have hn₃ : 0 < n - 3 := by linarith only [hn]
  let d := 225 * n * (n - 1) - (52 * n + 23)
  let v := 30 * n - (n + 40)
  have hd : 0 < d := by
    dsimp [d]
    nlinarith only [hn, mul_nonneg hn₀.le (sub_nonneg.mpr hn)]
  have hv : 0 < v := by dsimp [v]; linarith only [hn]
  have hx' : d * (Real.exp x - 1) ≤ 2 * (52 * n + 23) :=
    exp_scaled_bound (by positivity) (by positivity) (sub_pos.mp hd) hx
  have hy' : v * Real.exp y ≤ 31 * n + 40 := by
    have h := exp_scaled_bound (by positivity) (by positivity) (sub_pos.mp hv) hy
    dsimp [v]
    linarith only [h]
  have hfirst := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*n*(n-1)*v by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (n-3)*d by positivity)
  let t := n - 9
  have ht : 0 ≤ t := sub_nonneg.mpr hn
  have hpoly : 2*n*(n-1)*v * (2 * (52*n+23)) + (n-3)*d * (31*n+40) < 2*n*d*v := by
    have hpos : 0 < 1172208 + 208627*t + t^2*(43*(t-4)^2+22*t+1606) := by positivity
    dsimp [t] at hpos
    dsimp [d, v]
    linarith only [hpos]
  apply (mul_lt_mul_iff_right₀ (mul_pos hd hv)).mp
  linarith only [hfirst, hsecond, hpoly]

theorem threeDirection_inequality {n : ℝ} (hn : 9 ≤ n) :
    let r : ℝ := 1 / n
    let b := (1 - r) / 2
    let q := 1 - (2 / 3) / n
    2 * b ^ q + (n - 3) / 2 * r ^ (2 * q) < 1 := by
  let r : ℝ := 1 / n
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (2 / 3) / n
  change 2 * b ^ q + (n - 3) / 2 * r ^ (2 * q) < 1
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; rw [div_lt_iff₀ hn₀]; linarith
  have hb₀ : 0 < b := by dsimp [b]; linarith
  let x : ℝ := (2 / 3) * (-Real.log b) / n
  let y : ℝ := (4 / 3) * Real.log n / n
  have hx : x ≤ 2 * (52 * n + 23) / (225 * n * (n - 1)) := by
    calc
      _ ≤ (2 / 3) * (52 / 75 + 1 / (n - 1)) / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (log_half_bound hn) (by norm_num)) hn₀.le
      _ = _ := by field_simp [hn₀.ne', hn₁.ne'] <;> ring
  have hy : y ≤ 2 * (n + 40) / (30 * n) := by
    calc
      _ ≤ (4 / 3) * (2 + n / 20) / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (log_n_bound hn₀) (by norm_num)) hn₀.le
      _ = _ := by field_simp [hn₀.ne'] <;> ring
  have hbp : b ^ q = b * Real.exp x := by
    rw [Real.rpow_def_of_pos hb₀]
    have heq : Real.log b * q = Real.log b + x := by dsimp [q, x]; ring
    rw [heq, Real.exp_add, Real.exp_log hb₀]
  have hrp : r ^ (2 * q) = r ^ (2 : ℕ) * Real.exp y := by
    have hsq : r ^ (2 : ℕ) = Real.exp (Real.log r * 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr₀] <;> norm_num
    have hrl : Real.log r = -Real.log n := by dsimp [r]; simp [one_div, Real.log_inv]
    have heq : Real.log r * (2 * q) = Real.log r * (2 : ℝ) + y := by
      rw [hrl]
      dsimp [q, y]
      ring
    rw [hsq, Real.rpow_def_of_pos hr₀, heq, Real.exp_add]
  have h := exponential_comparison hn hx hy
  rw [hbp, hrp]
  apply (mul_lt_mul_iff_right₀ (show 0 < 2 * n^2 by positivity)).mp
  calc
    _ = 2 * n * (n - 1) * Real.exp x + (n - 3) * Real.exp y := by
      dsimp [b,r]
      field_simp [hn₀.ne'] <;> ring
    _ < _ := by linarith only [h]

end FrameCompetitor

namespace FrameTransition
open OMA.S_arxiv_2212_04444

private abbrev CompetitorIndex (m : ℕ) := Fin 1 ⊕ (Fin m ⊕ Fin m)

private def competitorIndexEquiv (m : ℕ) : Fin (2 * m + 1) ≃ CompetitorIndex m :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1))
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin (m + m) ≃ Fin (1 + (m + m))).trans
        (finCongr (by omega)))).symm

private def competitorRow {m : ℕ} (a c : ℝ) : CompetitorIndex m → Fin 2 → ℝ
  | Sum.inl _ => ![1, 0]
  | Sum.inr (Sum.inl _) => ![a, c]
  | Sum.inr (Sum.inr _) => ![a, -c]

private def competitorDot {m : ℕ} (a c : ℝ) (i j : CompetitorIndex m) : ℝ :=
  competitorRow a c i 0 * competitorRow a c j 0 +
  competitorRow a c i 1 * competitorRow a c j 1

private theorem competitor_axes (m : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes m) = 2 * (m : ℝ) ^ 2 := by
  rw [axis_power m hp]
  have h := (FrameCore.potential_add_card 2 (axis_unit m)).trans
    (FrameCore.total_two (axis_unit m))
  simp [FrameCore.momentSq, axis_momentX, axis_momentY, Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

private theorem competitor_total {m : ℕ} {a c r p : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ha2 : a ^ 2 = (1 - r) / 2)
    (hc2 : c ^ 2 = (1 + r) / 2) :
    (∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
      Real.rpow |competitorDot a c i j| p) =
    1 + 2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) * a ^ p + 2 * (m : ℝ) ^ 2 * r ^ p := by
  have hn : a * a + c * c = 1 := by nlinarith only [ha2, hc2]
  have hm : a * a + -c * -c = 1 := by nlinarith only [ha2, hc2]
  have hcross₁ : a * a + c * -c = -r := by nlinarith only [ha2, hc2]
  have hcross₂ : a * a + -c * c = -r := by nlinarith only [ha2, hc2]
  have hcrossSq : a ^ 2 - c ^ 2 = -r := by linarith only [ha2, hc2]
  have hcrossVal : |a ^ 2 - c ^ 2| = r := by rw [hcrossSq, abs_neg, abs_of_nonneg hr]
  simp only [Fintype.sum_sum_type, competitorDot, competitorRow]
  simp [hn, hm, hcross₁, hcross₂, abs_of_nonneg ha, abs_of_nonneg hr,
    hcrossVal, nsmul_eq_mul, Real.one_rpow]
  <;> ring_nf <;> rw [hcrossVal]

set_option maxHeartbeats 1000000 in
private theorem configuration_energy (m : ℕ) {p r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ X : Configuration (2 * m + 1), UnitConfiguration X ∧
      framePotential p X = 2 * (m : ℝ) * ((m : ℝ) - 1) +
        4 * (m : ℝ) * ((1 - r) / 2) ^ (p / 2) + 2 * (m : ℝ) ^ 2 * r ^ p := by
  let a := Real.sqrt ((1 - r) / 2)
  let c := Real.sqrt ((1 + r) / 2)
  let e := competitorIndexEquiv m
  let X : Configuration (2 * m + 1) := fun i => competitorRow a c (e i)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hunit : UnitConfiguration X := by
    intro i
    change (∑ j, (competitorRow a c (e i) j) ^ 2) = 1
    rw [Fin.sum_univ_two]
    rcases e i with _ | (_ | _) <;>
      simp [competitorRow] <;> nlinarith only [ha2, hc2]
  have hb : a ^ p = ((1 - r) / 2) ^ (p / 2) := by
    calc
      _ = a ^ (2 * (p / 2)) := by rw [show (2 : ℝ) * (p / 2) = p by ring]
      _ = (a ^ (2 : ℕ)) ^ (p / 2) := by rw [Real.rpow_mul ha, show (2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      _ = _ := by rw [ha2]
  have hunfold : FrameCore.total p X =
      ∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
        Real.rpow |competitorDot a c i j| p := by
    change (∑ i, ∑ j, Real.rpow |competitorDot a c (e i) (e j)| p) = _
    calc
      _ = ∑ i, ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c (e i) j| p := by
        exact Finset.sum_congr rfl fun i _ =>
          e.sum_comp (fun j : CompetitorIndex m => Real.rpow |competitorDot a c (e i) j| p)
      _ = _ := e.sum_comp (fun i : CompetitorIndex m =>
        ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c i j| p)
  refine ⟨X, hunit, ?_⟩
  have h := (FrameCore.potential_add_card p hunit).trans
    (hunfold.trans (competitor_total ha hr ha2 hc2))
  rw [hb] at h
  simp [Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

theorem explicit_competitor : ∀ k : ℕ, 3 ≤ k →
    ∃ X : Configuration (2 * k + 1), UnitConfiguration X ∧
      framePotential (2 - (4/3) / (2 * (k : ℝ) + 3)) X <
      framePotential (2 - (4/3) / (2 * (k : ℝ) + 3)) (repeatedAxes k) := by
  intro k hk
  let m := k
  let n : ℝ := 2 * (k : ℝ) + 3
  let r : ℝ := 1 / n
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (2/3) / n
  let p : ℝ := 2 - (4/3) / n
  have hn : 9 ≤ n := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]
    linarith
  have hn₀ : 0 < n := by linarith
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ hn₀]; linarith
  have hp : 0 < p := by
    dsimp [p]
    rw [sub_pos, div_lt_iff₀ hn₀]
    linarith
  have hm : (m : ℝ) = (n - 3) / 2 := by
    dsimp [m, n]
    push_cast
    ring
  have hhalf : p / 2 = q := by dsimp [p, q]; ring
  have hq : p = 2 * q := by linarith only [hhalf]
  have hgain : 2 * b ^ q + (m : ℝ) * r ^ (2 * q) < 1 := by
    rw [hm]
    exact FrameCompetitor.threeDirection_inequality hn
  obtain ⟨X, hX, hE⟩ := configuration_energy m (p := p) hr₀ hr₁
  refine ⟨X, hX, ?_⟩
  change framePotential p X < framePotential p (repeatedAxes m)
  rw [hE, competitor_axes m hp, hhalf, hq]
  change 2 * (m : ℝ) * ((m : ℝ) - 1) + 4 * (m : ℝ) * b ^ q +
    2 * (m : ℝ) ^ 2 * r ^ (2 * q) < 2 * (m : ℝ) ^ 2
  have hm₀ : (0 : ℝ) < 2 * (m : ℝ) := by
    have hp : (3:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [m]; linarith
  nlinarith only [mul_lt_mul_of_pos_left hgain hm₀]

end FrameTransition

end


section

open scoped BigOperators

namespace FrameDeletion

noncomputable def entropy (d : ℝ) : ℝ :=
  -(1 + d) * Real.log ((1 + d) / 2)

noncomputable def correction (h d : ℝ) : ℝ :=
  2 * (((1 + d) / 2) ^ (1 - h) - (1 + d) / 2)

theorem correction_entropy {h d : ℝ} (hd : -1 ≤ d) (hh : h < 1) :
    h * entropy d ≤ correction h d := by
  by_cases he : d = -1
  · subst d
    have hp : (1 - h : ℝ) ≠ 0 := (sub_pos.mpr hh).ne'
    norm_num [entropy, correction, Real.zero_rpow hp]
  let t : ℝ := (1 + d) / 2
  have ht : 0 < t := by
    have hlt : -1 < d := lt_of_le_of_ne hd (Ne.symm he)
    dsimp [t]
    linarith
  have hgain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h * Real.log t)) ht.le
  have hpower : t ^ (1 - h) = t * Real.exp (-h * Real.log t) := by
    rw [Real.rpow_def_of_pos ht, show Real.log t * (1 - h) = Real.log t + (-h * Real.log t) by ring,
      Real.exp_add, Real.exp_log ht]
  have hT : 1 + d = 2 * t := by dsimp [t]; ring
  change h * (-(1 + d) * Real.log t) ≤ 2 * (t ^ (1 - h) - t)
  rw [hpower, hT]
  nlinarith only [hgain]

end FrameDeletion

open scoped BigOperators

namespace FrameDeletion

def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

noncomputable def quadraticChange (s u v : ℝ × ℝ) : ℝ :=
  -s.1 * (u.1 + v.1) - s.2 * (u.2 + v.2) +
    ((u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2) / 2

noncomputable def vectorSum {k : ℕ} (u : Fin k → ℝ × ℝ) : ℝ × ℝ :=
  (∑ i, (u i).1, ∑ i, (u i).2)

theorem sum_change {k : ℕ} (s : ℝ × ℝ) (u v : Fin k → ℝ × ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) =
      -(k : ℝ) * (dot s (vectorSum u) + dot s (vectorSum v)) +
      (k : ℝ) ^ 2 + dot (vectorSum u) (vectorSum v) := by
  have hpoint (i j : Fin k) :
      quadraticChange s (u i) (v j) =
        -(s.1 * (u i).1) - s.2 * (u i).2 - s.1 * (v j).1 - s.2 * (v j).2 +
          1 + (u i).1 * (v j).1 + (u i).2 * (v j).2 := by
    have hui := hu i
    have hvj := hv j
    unfold dot at hui hvj
    unfold quadraticChange
    nlinarith only [hui, hvj]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, dot, vectorSum]
  ring

theorem sum_change_upper {k : ℕ} (hk : 1 ≤ k)
    {s e : ℝ × ℝ} (u v : Fin k → ℝ × ℝ) {D ρ : ℝ}
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1)
    (he : dot e e = 1)
    (hs₁ : s.1 = (vectorSum u).1 + (vectorSum v).1 + e.1)
    (hs₂ : s.2 = (vectorSum u).2 + (vectorSum v).2 + e.2)
    (hρ : dot s e ≤ ρ)
    (hD : 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) * D ≤
      dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v)) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) ≤
      (k : ℝ) * (D + ρ - dot s s) + (1 + dot s s - 2 * ρ) / 2 := by
  have hsum_id : dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v) +
      2 * dot (vectorSum u) (vectorSum v) = 1 + dot s s - 2 * dot s e := by
    unfold dot at he ⊢
    rw [hs₁, hs₂]
    nlinarith only [he]
  have hsproj : dot s (vectorSum u) + dot s (vectorSum v) = dot s s - dot s e := by
    unfold dot
    rw [hs₁, hs₂]
    ring
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ' := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hρ)
  rw [sum_change s u v hu hv, hsproj]
  nlinarith only [hD, hsum_id, hρ']

theorem pair_from_total {k : ℕ} (hk : 1 ≤ k) {s : ℝ × ℝ} (u v : Fin k → ℝ × ℝ)
    (g₁ g₂ : Fin k → ℝ)
    (htotal : (∑ i, ∑ j, quadraticChange s (u i) (v j)) + (k:ℝ)*(1/1000000) <
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j))) :
    ∃ i j, quadraticChange s (u i) (v j) + (1/1000000)/(k:ℝ) < g₁ i + g₂ j := by
  by_contra! h
  have hsum : (∑ i, ∑ j, (g₁ i + g₂ j)) ≤
      ∑ i, ∑ j, (quadraticChange s (u i) (v j) + (1/1000000)/(k:ℝ)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hgain : (∑ i, ∑ j, (g₁ i + g₂ j)) =
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he : (∑ i, ∑ j, (quadraticChange s (u i) (v j) + (1/1000000)/(k:ℝ))) =
      (∑ i, ∑ j, quadraticChange s (u i) (v j)) + (k:ℝ)*(1/1000000) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hk0] <;> ring
  rw [hgain,he] at hsum
  exact (not_lt_of_ge hsum) htotal

end FrameDeletion

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameTransition

def doubled {n : ℕ} (X : Configuration n) (i : Fin n) : ℝ × ℝ :=
  ((X i 0)^2-(X i 1)^2,2*X i 0*X i 1)

theorem doubled_unit {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i : Fin n) :
    dot (doubled X i) (doubled X i)=1 := by
  simpa only [dot,doubled,FrameCore.x₂,FrameCore.y₂,pow_two] using FrameCore.unit₂ hX i

theorem doubled_inner {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) :
    dot (doubled X i) (doubled X j) = 2*(∑ c,X i c*X j c)^2-1 := by
  simpa only [Fin.sum_univ_two,dot,doubled,FrameCore.dot₂,FrameCore.x₂,FrameCore.y₂,FrameCore.dot]
    using FrameCore.dot₂_eq hX i j

private theorem quadraticChange_sum {n : ℕ} (u : Fin n → ℝ × ℝ) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j) =
      -(∑ t,(dot (u t) (u i)+dot (u t) (u j)))+
      (dot (u i) (u i)+2*dot (u i) (u j)+dot (u j) (u j))/2 := by
  simp only [quadraticChange,vectorSum,dot, Finset.sum_add_distrib,← Finset.sum_mul]
  ring

theorem quadraticChange_congr {n : ℕ} (u v : Fin n → ℝ × ℝ)
    (h : ∀ i j,dot (u i) (u j)=dot (v i) (v j)) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j)=quadraticChange (vectorSum v) (v i) (v j) := by
  rw [quadraticChange_sum u,quadraticChange_sum v]
  simp only [h]

private noncomputable def gainAt {n : ℕ} (p : ℝ) (X : Configuration n) (i j : Fin n) : ℝ :=
  Real.rpow |FrameCore.dot X i j| p - (FrameCore.dot X i j)^2

private theorem gainAt_nonneg {n : ℕ} (p : ℝ) (hp : 0≤p) (hp2 : p≤2)
    {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) : 0≤gainAt p X i j := by
  have ha : |FrameCore.dot X i j|≤1 := by
    nlinarith only [FrameCore.dot_sq_le_one hX i j,sq_abs (FrameCore.dot X i j),
      abs_nonneg (FrameCore.dot X i j)]
  have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ha hp hp2
  change Real.rpow |FrameCore.dot X i j| 2 ≤ Real.rpow |FrameCore.dot X i j| p at hh
  rw [FrameCore.dot_rpow_two] at hh
  exact sub_nonneg.mpr hh

private theorem correction_eq_gain {n : ℕ} (p : ℝ) {X : Configuration n}
    (hX : UnitConfiguration X) (i j : Fin n) :
    correction (1-p/2) (dot (doubled X i) (doubled X j))=2*gainAt p X i j := by
  have h : dot (doubled X i) (doubled X j)=2*(FrameCore.dot X i j)^2-1 :=
    FrameCore.dot₂_eq hX i j
  have hsq : ((1+dot (doubled X i) (doubled X j))/2)=(FrameCore.dot X i j)^2 := by rw [h];ring
  unfold correction gainAt
  rw [hsq,show 1-(1-p/2)=p/2 by ring]
  have hr : ((FrameCore.dot X i j)^2)^(p/2)=|FrameCore.dot X i j|^p := by
    rw [← sq_abs (FrameCore.dot X i j),← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  change 2 * (((FrameCore.dot X i j)^2)^(p/2)-(FrameCore.dot X i j)^2) =
    2 * (|FrameCore.dot X i j|^p-(FrameCore.dot X i j)^2)
  rw [hr]

private theorem discrepancy (k : ℕ) {p : ℝ} (hp : 0<p) (X : Configuration (2*k+1))
    (hX : UnitConfiguration X) :
    framePotential p X-framePotential p (repeatedAxes k) =
      (∑ i,∑ j,gainAt p X i j) +
      (dot (vectorSum (doubled X)) (vectorSum (doubled X))-1)/2 := by
  have hg : (∑ i,∑ j,gainAt p X i j) = FrameCore.total p X-FrameCore.total 2 X := by
    simp only [gainAt,FrameCore.total, FrameCore.dot_rpow_two, Finset.sum_sub_distrib]
  have hv : dot (vectorSum (doubled X)) (vectorSum (doubled X))=FrameCore.momentSq X := by
    simp only [dot,vectorSum,doubled,FrameCore.momentSq,momentX,momentY,pow_two]
  have haxis : FrameCore.momentSq (repeatedAxes k)=1 := by
    simp [FrameCore.momentSq,axis_momentX,axis_momentY]
  have hpX := FrameCore.potential_add_card p hX
  have h₂X := FrameCore.total_two hX
  have hpA := FrameCore.potential_add_card 2 (axis_unit k)
  have h₂A := FrameCore.total_two (axis_unit k)
  rw [haxis] at h₂A
  rw [axis_power k hp,hg,hv]
  linarith only [hpX,h₂X,hpA,h₂A]

/-- A strict competitor has moment norm below one and its total correction
is strictly below the moment defect. -/
theorem strict_competitor_correction (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p≤2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k)) :
    let s := vectorSum (doubled X)
    let C := ∑ i,∑ j,correction (1-p/2) (dot (doubled X i) (doubled X j))
    0≤C ∧ C < 1-dot s s ∧ dot s s < 1 := by
  intro s C
  have hg : 0≤∑ i,∑ j,gainAt p X i j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => gainAt_nonneg p hp.le hp2 hX i j
  have hc : C=2*(∑ i,∑ j,gainAt p X i j) := by
    simp only [C,correction_eq_gain p hX,← Finset.mul_sum]
  have hd := discrepancy k hp X hX
  change _ = _ + (dot s s-1)/2 at hd
  constructor
  · linarith only [hg,hc]
  constructor <;> linarith only [hbad,hd,hc,hg]

end FrameDeletion

end


section

namespace FrameHermite

theorem planar_gram_power_sum {n : ℕ} (a b : Fin n → ℝ) (m : ℕ) :
    0 ≤ ∑ i,∑ j,(a i * a j+b i * b j)^m := by
  let w (k : ℕ) (i : Fin n) := (a i)^k*(b i)^(m-k)
  let g (k : ℕ) (i j : Fin n) := (m.choose k:ℝ)*(w k i*w k j)
  have he (i j : Fin n) :
      (a i*a j+b i*b j)^m=∑ k ∈ Finset.range (m+1),g k i j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g,w]
    rw [mul_pow,mul_pow]
    ring
  have hs (k : ℕ) : (∑ i,∑ j,g k i j)=(m.choose k:ℝ)*(∑ i,w k i)^2 := by
    simp only [g,← Finset.mul_sum,← Finset.sum_mul]
    ring
  calc
    0 ≤ ∑ k ∈ Finset.range (m+1),(m.choose k:ℝ)*(∑ i,w k i)^2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    _ = ∑ k ∈ Finset.range (m+1),∑ i,∑ j,g k i j := by simp only [hs]
    _ = ∑ i,∑ k ∈ Finset.range (m+1),∑ j,g k i j := Finset.sum_comm
    _ = ∑ i,∑ j,∑ k ∈ Finset.range (m+1),g k i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [he]


end FrameHermite

end


section

namespace FrameUniformCertificate

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ
  ml : ℚ
  mh : ℚ

def grid : Nat := 8192
def Nmin : ℚ := 9
def gainScale : ℚ := 2 / 3
def tangentBase : ℚ := 675 / 1000

def sqrtLower (x : ℚ) : ℚ :=
  let k := Nat.sqrt ((x.num.natAbs * grid ^ 2) / x.den)
  (k : ℚ) / grid

def sqrtUpper (x : ℚ) : ℚ :=
  let l := sqrtLower x
  if l ^ 2 = x then l else l + 1 / grid

def clip (b : Box) : Box :=
  let sl := max b.sl b.zl
  let zh := min b.zh b.sh
  let mh := min b.mh (2)
  let tl := b.rl * (2 - b.rl)
  let g := max 0 (max (b.zl + b.rl - 1) (1 - zh - b.rh))
  let ml := max b.ml (max (1 / 15)
    (max (1 - b.sh ^ 2) (max ((2 - b.rh) * (1 - zh)) (tl + g * (2 - g)))))
  { b with sl, zh, ml, mh }

def infeasible (b : Box) : Bool :=
  decide (b.sh < b.zl ∨ (clip b).mh < (clip b).ml)

def lowerEnergy (b : Box) : ℚ :=
  let tl := b.rl * (2 - b.rl)
  let th := b.rh * (2 - b.rh)
  let ul := max 0 (b.ml - th)
  let uh := max 0 (b.mh - tl)
  let b₀ := 2 * b.ml * (1 - b.ml / Nmin)
  let J := max 0 (max ((1 - th) * b.ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * b.mh) * b₀) (2 * (1 - 4 * b.mh / Nmin) * J))
  gainScale * (tangentBase * b₀ + (291 / 1000) * b₁ - (182 / 1000) * b.sh ^ 2 / Nmin)

def energyTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (1 - b.sl ^ 2 ≤ lowerEnergy b)

def tLower (b : Box) : ℚ := b.rl * (2 - b.rl)

def tUpper (b : Box) : ℚ := b.rh * (2 - b.rh)

def upperU (b : Box) : ℚ := max 0 (b.mh - tLower b)

def upperRho (b : Box) : ℚ :=
  min b.sh ((1 - b.rl) * b.zh +
    sqrtUpper (tUpper b) * sqrtUpper (max 0 (b.sh ^ 2 - b.zl ^ 2)))

def upperDisplacement (b : Box) : ℚ :=
  upperU b / (1 + sqrtLower (1 - upperU b))

def removalTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (upperU b < 1 ∧ b.zh + 1 - b.rl + upperU b < 2 ∧
    upperDisplacement b + 1 / 1000000 < (3 / 8) * (1 + b.sl ^ 2 - 2 * upperRho b))

inductive Certificate where
  | empty
  | energy
  | removal
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)
  | splitM (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => infeasible b
  | .energy => energyTest b
  | .removal => removalTest b
  | .splitS x left right =>
      check { b with sh := min b.sh x } left && check { b with sl := max b.sl x } right
  | .splitZ x left right =>
      check { b with zh := min b.zh x } left && check { b with zl := max b.zl x } right
  | .splitR x left right =>
      check { b with rh := min b.rh x } left && check { b with rl := max b.rl x } right
  | .splitM x left right =>
      check { b with mh := min b.mh x } left && check { b with ml := max b.ml x } right

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1, 0, 2⟩

def Box.contains (b : Box) (s z r μ : ℝ) : Prop :=
  ((b.sl : ℝ) ≤ s ∧ s ≤ b.sh) ∧ ((b.zl : ℝ) ≤ z ∧ z ≤ b.zh) ∧
  ((b.rl : ℝ) ≤ r ∧ r ≤ b.rh) ∧ ((b.ml : ℝ) ≤ μ ∧ μ ≤ b.mh)

def Box.insideUnit (b : Box) : Prop :=
  0 ≤ b.sl ∧ b.sh ≤ 1 ∧ 0 ≤ b.zl ∧ b.zh ≤ 1 ∧ 0 ≤ b.rl ∧ b.rh ≤ 1

theorem coordinate_left {a b x : ℝ} (hb : x ≤ b) (ha : x ≤ a) : x ≤ min b a :=
  le_min hb ha

theorem coordinate_right {a b x : ℝ} (hb : b ≤ x) (ha : ¬ x ≤ a) : max b a ≤ x :=
  max_le hb (le_of_not_ge ha)

theorem cover {s z r μ : ℝ} (c : Certificate) (b : Box)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : check b c = true) :
    ∃ cell : Box, cell.insideUnit ∧ cell.contains s z r μ ∧
      (infeasible cell = true ∨ energyTest cell = true ∨ removalTest cell = true) := by
  induction c generalizing b with
  | empty => exact ⟨b, hb, hp, Or.inl hc⟩
  | energy => exact ⟨b, hb, hp, Or.inr (Or.inl hc)⟩
  | removal => exact ⟨b, hb, hp, Or.inr (Or.inr hc)⟩
  | splitS x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : s ≤ (x : ℝ)
    · apply ha { b with sh := min b.sh x } _ _ hc.1
      · exact ⟨s₀, (min_le_left _ _).trans s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨hp.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.1.2 h⟩, hp.2⟩
    · apply hcc { b with sl := max b.sl x } _ _ hc.2
      · exact ⟨s₀.trans (le_max_left _ _), s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨by simpa only [Rat.cast_max] using coordinate_right hp.1.1 h, hp.1.2⟩, hp.2⟩
  | splitZ x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : z ≤ (x : ℝ)
    · apply ha { b with zh := min b.zh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, (min_le_left _ _).trans z₁, r₀, r₁⟩
      · exact ⟨hp.1, ⟨hp.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.1.2 h⟩,
          hp.2.2⟩
    · apply hcc { b with zl := max b.zl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀.trans (le_max_left _ _), z₁, r₀, r₁⟩
      · exact ⟨hp.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.1.1 h, hp.2.1.2⟩, hp.2.2⟩
  | splitR x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : r ≤ (x : ℝ)
    · apply ha { b with rh := min b.rh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, z₁, r₀, (min_le_left _ _).trans r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨hp.2.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.1.2 h⟩,
          hp.2.2.2⟩
    · apply hcc { b with rl := max b.rl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀, z₁, r₀.trans (le_max_left _ _), r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.1.1 h, hp.2.2.1.2⟩,
          hp.2.2.2⟩
  | splitM x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : μ ≤ (x : ℝ)
    · exact ha { b with mh := min b.mh x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨hp.2.2.2.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.2.2 h⟩⟩
        hc.1
    · exact hcc { b with ml := max b.ml x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.2.1 h, hp.2.2.2.2⟩⟩
        hc.2

structure Geometry (s z r μ : ℝ) : Prop where
  hs : 0 ≤ s
  hs₁ : s ≤ 1
  hz : 0 ≤ z
  hzs : z ≤ s
  hr : 0 ≤ r
  hr₁ : r ≤ 1
  lower : 1 / 15 ≤ μ
  upper : μ ≤ 2
  defect : 1 - s ^ 2 ≤ μ
  product : (2 - r) * (1 - z) ≤ μ
  parity : r * (2 - r) + |z + r - 1| * (2 - |z + r - 1|) ≤ μ

theorem interval_square {s lo hi : ℝ} (h₀ : 0 ≤ lo) (hL : lo ≤ s) (hU : s ≤ hi) :
    lo ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ hi ^ 2 :=
  ⟨pow_le_pow_left₀ h₀ hL _, pow_le_pow_left₀ (h₀.trans hL) hU _⟩

theorem quadratic_mono {l x : ℝ} (hlx : l ≤ x) (hx : x ≤ 1) :
    l * (2 - l) ≤ x * (2 - x) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlx) (show 0 ≤ 2 - x - l by linarith)]

theorem clip_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    (clip b).contains s z r μ := by
  have hzUpper : z ≤ min (b.zh : ℝ) (b.sh : ℝ) :=
    le_min hp.2.1.2 (domain.hzs.trans hp.1.2)
  have hzUpper₁ : min (b.zh : ℝ) (b.sh : ℝ) ≤ 1 := by
    exact (min_le_left _ _).trans (by exact_mod_cast hb.2.2.2.1)
  have hrUpper₁ : (b.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hdefect : 1 - (b.sh : ℝ) ^ 2 ≤ μ := by
    have h := pow_le_pow_left₀ domain.hs hp.1.2 2
    linarith only [h, domain.defect]
  have hproduct : (2 - (b.rh : ℝ)) * (1 - min (b.zh : ℝ) (b.sh : ℝ)) ≤ μ := by
    apply (mul_le_mul _ _ (sub_nonneg.mpr hzUpper₁) (by linarith [domain.hr₁])).trans domain.product
    · linarith [hp.2.2.1.2]
    · linarith
  let g : ℝ := max 0 (max ((b.zl : ℝ) + (b.rl : ℝ) - 1)
    (1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ)))
  have hg : g ≤ |z + r - 1| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact (show (b.zl : ℝ) + (b.rl : ℝ) - 1 ≤ z + r - 1 by
        linarith [hp.2.1.1, hp.2.2.1.1]).trans (le_abs_self _)
    · exact (show 1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ) ≤ -(z + r - 1) by
        linarith [hp.2.2.1.2]).trans (neg_le_abs _)
  have hg₁ : |z + r - 1| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
  have hparity : (b.rl : ℝ) * (2 - (b.rl : ℝ)) + g * (2 - g) ≤ μ :=
    (add_le_add (quadratic_mono hp.2.2.1.1 domain.hr₁) (quadratic_mono hg hg₁)).trans domain.parity
  have hleft : ((clip b).ml : ℝ) ≤ μ := by
    unfold clip
    dsimp
    push_cast
    exact max_le hp.2.2.2.1 (max_le domain.lower (max_le hdefect (max_le hproduct hparity)))
  have hright : μ ≤ ((clip b).mh : ℝ) := by
    unfold clip
    dsimp
    push_cast
    exact le_min hp.2.2.2.2 domain.upper
  refine ⟨⟨?_, hp.1.2⟩, ⟨hp.2.1.1, ?_⟩, hp.2.2.1, ⟨hleft, hright⟩⟩
  · simpa only [clip, Rat.cast_max] using max_le hp.1.1 (hp.2.1.1.trans domain.hzs)
  · simpa only [clip, Rat.cast_min] using hzUpper

theorem feasible_for_point {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    infeasible b = false := by
  apply decide_eq_false_iff_not.mpr
  intro h
  rcases h with hz | hμ
  · have hlt : (b.sh : ℝ) < (b.zl : ℝ) := by exact_mod_cast hz
    exact (not_lt_of_ge (hp.2.1.1.trans (domain.hzs.trans hp.1.2))) hlt
  · have hlt : ((clip b).mh : ℝ) < ((clip b).ml : ℝ) := by exact_mod_cast hμ
    have hclip := clip_sound domain hb hp
    exact (not_lt_of_ge (hclip.2.2.2.1.trans hclip.2.2.2.2)) hlt

end FrameUniformCertificate


namespace FrameUniformCertificate

noncomputable def realLowerEnergy (sh rl rh ml mh : ℝ) : ℝ :=
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let b₀ := 2 * ml * (1 - ml / 9)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 9) * J))
  (2 / 3) * ((675 / 1000) * b₀ + (291 / 1000) * b₁ - (182 / 1000) * sh ^ 2 / 9)

theorem cast_lowerEnergy (b : Box) :
    ((lowerEnergy b : ℚ) : ℝ) = realLowerEnergy b.sh b.rl b.rh b.ml b.mh := by
  simp [lowerEnergy, realLowerEnergy, gainScale, tangentBase, Nmin,
    Rat.cast_max, Rat.cast_min]

theorem concave_min {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (l * (1 - l)) (h * (1 - h)) ≤ x * (1 - x) := by
  by_cases hb : x ≤ 1 / 2
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1 - x - l by linarith)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + x - 1 by linarith)]

theorem relaxed_first_moment {a b μ h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hμ : μ ≤ h) :
    max 0 ((1 - 2 * h) * a) ≤ max 0 ((1 - 2 * μ) * b) := by
  by_cases hx : 0 ≤ 1 - 2 * h
  · exact max_le_max le_rfl (mul_le_mul (by linarith) hab ha (by linarith))
  · have hx' : (1 - 2 * h) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) ha
    exact max_le (le_max_left _ _) (hx'.trans (le_max_left _ _))

theorem realLowerEnergy_le {s r μ sh rl rh ml mh : ℝ}
    (hs : 0 ≤ s) (hS : s ≤ sh) (hRl : rl ≤ r) (hRh : r ≤ rh) (hR : rh ≤ 1)
    (hm₀ : 0 ≤ ml) (hmL : ml ≤ μ) (hmH : μ ≤ mh) (hm₁ : mh ≤ 2) :
    realLowerEnergy sh rl rh ml mh ≤ realLowerEnergy s r r μ μ := by
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let t := r * (2 - r)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let u := max 0 (μ - t)
  let b₀ := 2 * ml * (1 - ml / 9)
  let B₀ := 2 * μ * (1 - μ / 9)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let JJ := max 0 (max ((1 - t) * μ) (t * (1 - t) + u * (1 - u)))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 9) * J))
  let B₁ := max 0 (max ((1 - 2 * μ) * B₀) (2 * (1 - 4 * μ / 9) * JJ))
  have htL : tl ≤ t := quadratic_mono hRl (hRh.trans hR)
  have htH : t ≤ th := quadratic_mono hRh hR
  have ht₁ : th ≤ 1 := by dsimp [th]; nlinarith only [sq_nonneg (rh - 1)]
  have huL : ul ≤ u := max_le_max le_rfl (sub_le_sub hmL htH)
  have huH : u ≤ uh := max_le_max le_rfl (sub_le_sub hmH htL)
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact mul_nonneg (by positivity) (by linarith)
  have hB : b₀ ≤ B₀ := by
    dsimp [b₀, B₀]
    have h : 0 ≤ 9 - μ - ml := by linarith only [hmL, hmH, hm₁]
    linarith only [mul_nonneg (sub_nonneg.mpr hmL) h]
  have hJ : J ≤ JJ := by
    apply max_le_max le_rfl
    apply max_le_max
    · exact mul_le_mul (sub_le_sub_left htH 1) hmL hm₀
        (sub_nonneg.mpr (htH.trans ht₁))
    · exact add_le_add (concave_min htL htH) (concave_min huL huH)
  have hMoment : b₁ ≤ B₁ := by
    change max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 9) * J)) ≤ B₁
    apply max_le (le_max_left _ _)
    apply max_le
    · have h := relaxed_first_moment hb₀ hB hmH
      refine (le_max_right (0 : ℝ) _).trans (h.trans ?_)
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    · have h : 2 * (1 - 4 * mh / 9) * J ≤ 2 * (1 - 4 * μ / 9) * JJ :=
        mul_le_mul (by linarith) hJ (le_max_left _ _) (by linarith)
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs2 := pow_le_pow_left₀ hs hS 2
  simp only [realLowerEnergy, min_self]
  change (2 / 3) * ((675 / 1000) * b₀ + (291 / 1000) * b₁ - (182 / 1000) * sh ^ 2 / 9) ≤
    (2 / 3) * ((675 / 1000) * B₀ + (291 / 1000) * B₁ - (182 / 1000) * s ^ 2 / 9)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hB, hMoment, hs2]

theorem energyTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : energyTest b = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ := by
  let a := clip b
  have ha := clip_sound domain hb hp
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    have hq : (0 : ℚ) ≤ a.sl := hb.1.trans (le_max_left _ _)
    exact_mod_cast hq
  have hml₀ : (0 : ℝ) ≤ a.ml := by
    have hq : (0 : ℚ) ≤ a.ml :=
      (show (0 : ℚ) ≤ 1 / 15 by norm_num).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact_mod_cast hq
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hmh₁ : (a.mh : ℝ) ≤ 2 := by
    have h : (a.mh : ℝ) ≤ ((2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (show a.mh ≤ (2 : ℚ) from min_le_right _ _)
    simpa using h
  have hq : 1 - a.sl ^ 2 ≤ lowerEnergy a := of_decide_eq_true hc
  have hr : 1 - (a.sl : ℝ) ^ 2 ≤ realLowerEnergy a.sh a.rl a.rh a.ml a.mh := by
    have hc' : ((1 - a.sl ^ 2 : ℚ) : ℝ) ≤ ((lowerEnergy a : ℚ) : ℝ) := Rat.cast_le.mpr hq
    simpa [cast_lowerEnergy] using hc'
  exact (sub_le_sub_left (pow_le_pow_left₀ hsl₀ ha.1.1 2) 1).trans
    (hr.trans (realLowerEnergy_le domain.hs ha.1.2 ha.2.2.1.1 ha.2.2.1.2 hrh₁
      hml₀ ha.2.2.2.1 ha.2.2.2.2 hmh₁))

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem floor_squares {x : ℚ} (hx : 0 ≤ x) :
    ((sqrtLower x : ℝ)) ^ 2 ≤ (x : ℝ) ∧
      (x : ℝ) < ((sqrtLower x : ℝ) + 1 / (grid : ℝ)) ^ 2 := by
  let a := x.num.natAbs * grid ^ 2
  let k := Nat.sqrt (a / x.den)
  have hd : 0 < x.den := x.den_pos
  have hlo : k ^ 2 * x.den ≤ a := by
    calc
      _ ≤ (a / x.den) * x.den := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hhi : a < (k + 1) ^ 2 * x.den := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hnum : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
    have h : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simpa only [Int.cast_natCast] using h'
  have hloR : (k : ℝ) ^ 2 * x.den ≤ (x.num : ℝ) * (grid : ℝ) ^ 2 := by
    rw [← hnum]
    exact_mod_cast hlo
  have hhiR : (x.num : ℝ) * (grid : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 * x.den := by
    rw [← hnum]
    exact_mod_cast hhi
  have hD : (0 : ℝ) < x.den := by exact_mod_cast hd
  have hG : (0 : ℝ) < grid := by norm_num [grid]
  have hk : (sqrtLower x : ℝ) = (k : ℝ) / grid := by
    simp [sqrtLower, k, a]
  rw [hk, Rat.cast_def]
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_le_div_iff₀ (pow_pos hG _) hD]
    exact hloR
  · rw [← add_div, div_pow, div_lt_div_iff₀ hD (pow_pos hG _)]
    exact hhiR

theorem sqrt_lower_le {x : ℚ} (hx : 0 ≤ x) :
    (sqrtLower x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  by_contra! h
  have hs := mul_self_lt_mul_self (Real.sqrt_nonneg (x : ℝ)) h
  nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).1]

theorem sqrt_le_upper {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (sqrtUpper x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hl : (0 : ℝ) ≤ (sqrtLower x : ℝ) := by simp [sqrtLower]; positivity
  change Real.sqrt (x : ℝ) ≤
    ((if (sqrtLower x) ^ 2 = x then sqrtLower x else sqrtLower x + 1 / grid : ℚ) : ℝ)
  split
  · rename_i h
    have h' : (sqrtLower x : ℝ) ^ 2 = (x : ℝ) := by exact_mod_cast h
    by_contra! hc
    have hs := mul_self_lt_mul_self hl hc
    nlinarith only [hs, h', Real.sq_sqrt hz]
  · push_cast
    have hG : (0 : ℝ) < grid := by norm_num [grid]
    by_contra! hc
    have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ (sqrtLower x : ℝ) + 1 / grid by positivity) hc
    nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).2]

noncomputable def exceptionalProjection (s z r : ℝ) : ℝ :=
  min s ((1 - r) * z + Real.sqrt (r * (2 - r)) * Real.sqrt (s ^ 2 - z ^ 2))

theorem removalTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : removalTest b = true) :
    let t := r * (2 - r)
    let u := μ - t
    0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
      u / (1 + Real.sqrt (1 - u)) + 1 / 1000000 < (3 / 8) * (1 + s ^ 2 - 2 * exceptionalProjection s z r) := by
  let a := clip b
  let t := r * (2 - r)
  let u := μ - t
  have ha := clip_sound domain hb hp
  have hq : upperU a < 1 ∧ a.zh + 1 - a.rl + upperU a < 2 ∧
      upperDisplacement a + 1 / 1000000 < (3 / 8) * (1 + a.sl ^ 2 - 2 * upperRho a) := of_decide_eq_true hc
  have hrl₀ : (0 : ℝ) ≤ a.rl := by exact_mod_cast hb.2.2.2.2.1
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hsh₀ : (0 : ℝ) ≤ a.sh := domain.hs.trans ha.1.2
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    exact_mod_cast (show (0 : ℚ) ≤ a.sl from hb.1.trans (le_max_left _ _))
  have hzl₀ : (0 : ℝ) ≤ a.zl := by exact_mod_cast hb.2.2.1
  have htL : (tLower a : ℝ) ≤ t := by
    simpa [tLower] using quadratic_mono ha.2.2.1.1 domain.hr₁
  have htH : t ≤ (tUpper a : ℝ) := by
    simpa [tUpper] using quadratic_mono ha.2.2.1.2 hrh₁
  have ht₀ : 0 ≤ t := mul_nonneg domain.hr (by linarith [domain.hr₁])
  have hu₀ : 0 ≤ u := by
    have hAbs : |z + r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
    have h := mul_nonneg (abs_nonneg (z + r - 1)) (show 0 ≤ 2 - |z + r - 1| by linarith)
    dsimp [u, t]
    linarith only [domain.parity, h]
  have huH : u ≤ (upperU a : ℝ) := by
    have h : u ≤ (a.mh : ℝ) - (tLower a : ℝ) := sub_le_sub ha.2.2.2.2 htL
    exact h.trans (by simp [upperU, Rat.cast_max])
  have hu₁ : (upperU a : ℝ) < 1 := by exact_mod_cast hq.1
  have hzsum : (a.zh : ℝ) + 1 - (a.rl : ℝ) + (upperU a : ℝ) < 2 := by
    exact_mod_cast hq.2.1
  refine ⟨hu₀, huH.trans_lt hu₁, ?_, ?_⟩
  · linarith only [ha.2.1.2, ha.2.2.1.1, huH, hzsum]
  have hProjection : exceptionalProjection s z r ≤ (upperRho a : ℝ) := by
    unfold exceptionalProjection upperRho
    push_cast
    apply min_le_min ha.1.2
    apply add_le_add
    · exact mul_le_mul (by linarith only [ha.2.2.1.1]) ha.2.1.2 domain.hz
        (by linarith only [ha.2.2.1.1, domain.hr₁])
    · have hA₀ : 0 ≤ tUpper a := by exact_mod_cast ht₀.trans htH
      have hB₀ : (0 : ℚ) ≤ max 0 (a.sh ^ 2 - a.zl ^ 2) := le_max_left _ _
      have hA := (Real.sqrt_le_sqrt htH).trans (sqrt_le_upper hA₀)
      have hB' : s ^ 2 - z ^ 2 ≤ ((max 0 (a.sh ^ 2 - a.zl ^ 2) : ℚ) : ℝ) := by
        push_cast
        exact (sub_le_sub (pow_le_pow_left₀ domain.hs ha.1.2 2)
          (pow_le_pow_left₀ hzl₀ ha.2.1.1 2)).trans (le_max_right _ _)
      have hB := (Real.sqrt_le_sqrt hB').trans (sqrt_le_upper hB₀)
      exact mul_le_mul hA hB (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hA)
  have hDisp : u / (1 + Real.sqrt (1 - u)) ≤ (upperDisplacement a : ℝ) := by
    have hq₀ : (0 : ℚ) ≤ 1 - upperU a := sub_nonneg.mpr hq.1.le
    have hrad : ((1 - upperU a : ℚ) : ℝ) ≤ 1 - u := by push_cast; linarith only [huH]
    have hD := (sqrt_lower_le hq₀).trans (Real.sqrt_le_sqrt hrad)
    have hl₀ : (0 : ℝ) ≤ (sqrtLower (1 - upperU a) : ℝ) := by simp [sqrtLower]; positivity
    simp only [upperDisplacement, Rat.cast_div, Rat.cast_add, Rat.cast_one]
    exact div_le_div₀ (hu₀.trans huH) huH (by linarith) (by linarith only [hD])
  have hNumeric : ((upperDisplacement a + 1 / 1000000 : ℚ) : ℝ) <
      (((3 / 8) * (1 + a.sl ^ 2 - 2 * upperRho a) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hq.2.2
  push_cast at hNumeric
  have hBound := add_le_add hDisp (le_refl (1 / 1000000 : ℝ))
  exact hBound.trans_lt (hNumeric.trans_le (by
    linarith only [hProjection, pow_le_pow_left₀ hsl₀ ha.1.1 2]))

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem defect_le_distance_to_even {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℤ) :
    |(|a| - |b|)| ≤ |a - b - 2 * (k : ℝ)| := by
  have h₀ : |(|a| - |b|)| ≤ |a - b| := by
    rw [abs_le]
    constructor
    · have h := abs_add_le (b - a) a
      rw [sub_add_cancel, abs_sub_comm b a] at h
      linarith only [h]
    · have h := abs_add_le (a - b) b
      rw [sub_add_cancel] at h
      linarith only [h]
  have h₂ : |(|a| - |b|)| ≤ 2 - |a - b| := by
    have h := abs_sub a b
    rcases le_total |a| |b| with h₁ | h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [hb, h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [ha, h]
  obtain rfl | hk := eq_or_ne k 0
  · simpa using h₀
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h : (1 : ℤ) ≤ |k| := by
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast h
  have hterm : 2 * |(k : ℝ)| ≤ |a - b - 2 * (k : ℝ)| + |a - b| := by
    have h := abs_add_le (2 * (k : ℝ) - (a - b)) (a - b)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_sub_comm (2 * (k : ℝ)) (a - b)] at h
    exact h
  linarith only [h₂, hk₁, hterm]

theorem rest_parity {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (j : Fin n) (heven : Even (n - 1)) (hX : |∑ i, x i| ≤ 1) :
    let g := |(|∑ i, x i| - |x j|)|
    g * (2 - g) ≤ ∑ i ∈ Finset.univ.erase j, (1 - (x i)^2) := by
  classical
  let rest : Finset (Fin n) := Finset.univ.erase j
  let X := ∑ i, x i
  let g := |(|X| - |x j|)|
  let d (i : Fin n) := 1 - |x i|
  let D := ∑ i ∈ rest, d i
  let sign (i : Fin n) : ℤ := if 0 ≤ x i then 1 else -1
  let bit (i : Fin n) : ℤ := if 0 ≤ x i then 1 else 0
  have hsign (i : Fin n) : sign i = 2 * bit i - 1 := by
    by_cases h : 0 ≤ x i <;> simp [sign, bit, h]
  have hc : rest.card = n - 1 := by simp [rest]
  obtain ⟨k, hk⟩ := heven
  have hsum : (∑ i ∈ rest, sign i) = 2 * ((∑ i ∈ rest, bit i) - (k : ℤ)) := by
    simp only [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hc, hk]
    push_cast
    ring
  have hrem : (∑ i ∈ rest, x i) + x j = X :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hdist (i : Fin n) : |x i - (sign i : ℝ)| = d i := by
    rw [abs_sub_comm]
    by_cases hz : 0 ≤ x i
    · simp [sign, d, hz, abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hx i)).2)]
    · have ht := (abs_le.mp (hx i)).1
      simp [sign, d, hz, abs_of_neg (lt_of_not_ge hz),
        abs_of_nonpos (show -1 - x i ≤ 0 by linarith), add_comm]
  have herr := Finset.abs_sum_le_sum_abs (fun i => x i - (sign i : ℝ)) rest
  simp only [Finset.sum_sub_distrib, hdist] at herr
  have hcast : ((∑ i ∈ rest, sign i : ℤ) : ℝ) =
      2 * (((∑ i ∈ rest, bit i) - (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
  push_cast only [Int.cast_sum] at hcast
  rw [hcast, show (∑ i ∈ rest, x i) = X - x j by linarith only [hrem]] at herr
  have hg : g ≤ D :=
    (defect_le_distance_to_even hX (hx j) ((∑ i ∈ rest, bit i) - (k : ℤ))).trans herr
  have hd (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hg₁ : g ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hx j, abs_nonneg X], by linarith only [hX, abs_nonneg (x j)]⟩
  have hterm (i : Fin n) : 1 - (x i)^2 = d i * (2 - d i) := by
    dsimp [d]
    nlinarith only [sq_abs (x i)]
  have hsum' : (∑ i ∈ rest, (1 - (x i)^2)) = 2 * D - ∑ i ∈ rest, (d i)^2 := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      (Finset.sum_congr (s₁ := rest) rfl fun i _ => by rw [hterm]; ring :
        (∑ i ∈ rest, (1 - (x i)^2)) = ∑ i ∈ rest, (2 * d i - (d i)^2))
  change g * (2 - g) ≤ _
  by_cases hD : 1 ≤ D
  · have hle : D ≤ ∑ i ∈ rest, (1 - (x i)^2) := Finset.sum_le_sum fun i _ => by
      rw [hterm]
      have h : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
      nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr h)]
    nlinarith only [hD, hle, sq_nonneg (g - 1)]
  · have hpoint (i : Fin n) (hi : i ∈ rest) : (d i)^2 ≤ d i * D := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hd j) hi) (hd i)
    have hs : (∑ i ∈ rest, (d i)^2) ≤ D ^ 2 := by
      simpa only [← Finset.sum_mul, pow_two] using (Finset.sum_le_sum hpoint)
    rw [hsum']
    have h := quadratic_mono hg (le_of_not_ge hD)
    nlinarith only [h, hs]

end FrameUniformCertificate


namespace FrameUniformCertificate

/-- A passing rational tree gives either the energy estimate or the sign
conditions and a strict bound on the displacement of the remaining aggregate. -/
theorem verified_geometry {s z r μ : ℝ} (domain : Geometry s z r μ)
    {certificate : Certificate} (hcheck : check rootBox certificate = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ ∨
      let t := r * (2 - r)
      let u := μ - t
      0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
        u / (1 + Real.sqrt (1 - u)) + 1 / 1000000 < (3 / 8) * (1 + s ^ 2 - 2 * exceptionalProjection s z r) := by
  have hr : rootBox.insideUnit := by norm_num [rootBox, Box.insideUnit]
  have hp : rootBox.contains s z r μ := by
    norm_num [rootBox, Box.contains]
    exact ⟨⟨domain.hs, domain.hs₁⟩, ⟨domain.hz, domain.hzs.trans domain.hs₁⟩,
      ⟨domain.hr, domain.hr₁⟩, ⟨by linarith only [domain.lower], by linarith only [domain.upper]⟩⟩
  obtain ⟨b, hb, hpoint, hempty | henergy | hremoval⟩ := cover certificate rootBox hr hp hcheck
  · have hf := feasible_for_point domain hb hpoint
    rw [hempty] at hf
    contradiction
  · exact Or.inl (energyTest_sound domain hb hpoint henergy)
  · exact Or.inr (removalTest_sound domain hb hpoint hremoval)

end FrameUniformCertificate

end


section

namespace FrameUniformCertificate

def gram {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  x i * x j + y i * y j

noncomputable def momentOn {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (h : ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2)

theorem gram_det_identity {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (i j : Fin n) :
    gram x y i j ^ 2 + (x i * y j - x j * y i)^2 = 1 := by
  calc
    _ = ((x i)^2 + (y i)^2) * ((x j)^2 + (y j)^2) := by unfold gram; ring
    _ = _ := by simp [hu]

theorem gram_det_le_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    1 - gram x y i j ^ 2 ≤ 2 * ∑ k ∈ A, (y k)^2 := by
  have hg := gram_det_identity x y hu i j
  by_cases hij : i = j
  · subst j
    nlinarith only [hg, Finset.sum_nonneg (s := A) fun k _ => sq_nonneg (y k)]
  · have hy : (y i)^2 + (y j)^2 ≤ ∑ k ∈ A, (y k)^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (y k)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
          (fun k _ _ => sq_nonneg (y k))
    have hxi : (x i)^2 ≤ 1 := by linarith only [hu i, sq_nonneg (y i)]
    have hxj : (x j)^2 ≤ 1 := by linarith only [hu j, sq_nonneg (y j)]
    nlinarith only [hg, hy, sq_nonneg (x i * y j + x j * y i),
      mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg (y j)),
      mul_nonneg (sub_nonneg.mpr hxj) (sq_nonneg (y i))]

theorem moment_lower_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y 0 * (max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)) ^ h ≤
      momentOn A x y h := by
  let F : ℝ := max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)
  have bound (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A) :
      (1 - gram x y i j ^ 2) * F ^ h ≤
        gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2) := by
    have hbase : F ≤ gram x y i j ^ 2 :=
      max_le (sq_nonneg _) (by linarith only [gram_det_le_on A x y hu hi hj])
    have hdefect : 0 ≤ 1 - gram x y i j ^ 2 := by
      linarith only [gram_det_identity x y hu i j, sq_nonneg (x i * y j - x j * y i)]
    unfold F at hbase
    rw [mul_comm (1 - gram x y i j ^ 2), pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hbase h) hdefect
  unfold momentOn
  simp only [mul_zero, pow_zero, one_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => bound i j hi hj

theorem moment_zero_principal {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    momentOn Finset.univ x y 0 = 2 * μ * ((n : ℝ) - μ) := by
  intro μ
  have trace : (∑ i, (x i)^2) + μ = (n : ℝ) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
    simpa [μ, Finset.sum_add_distrib] using he
  have he (i j : Fin n) : gram x y i j ^ 2 =
      (x i)^2 * (x j)^2 + 2 * ((x i * y i) * (x j * y j)) + (y i)^2 * (y j)^2 := by
    unfold gram
    ring
  simp only [momentOn, mul_zero, pow_zero, one_mul, he, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  rw [show (∑ i, (x i)^2) = (n : ℝ) - μ by linarith only [trace]]
  change (n : ℝ) * ((n : ℝ) * (1 : ℝ)) - _ = _
  dsimp [μ]
  ring

theorem moment_one_covariance {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    let J := ∑ i, (x i * y i)^2
    2 * ((n : ℝ) - 4 * μ) * J ≤ momentOn Finset.univ x y 1 := by
  intro μ J
  let K := ∑ i, (x i * y i) * (y i)^2
  let a (i : Fin n) := (x i)^2 - (y i)^2
  let b (i : Fin n) := 2 * x i * y i
  let c (i : Fin n) := (a i)^2 - (b i)^2
  let d (i : Fin n) := 2 * a i * b i
  have hdouble {A B C D : ℝ} (h₁ : A^2 + B^2 = 1) (h₂ : C^2 + D^2 = 1) :
      (A^2 - B^2) * (C^2 - D^2) + (2*A*B) * (2*C*D) =
        2*(A*C+B*D)^2 - 1 := by
    linear_combination -(A^2+B^2) * h₂ - h₁
  have hnorm (i : Fin n) : (a i)^2 + (b i)^2 = 1 := by
    calc
      _ = ((x i)^2 + (y i)^2)^2 := by dsimp [a,b]; ring
      _ = _ := by rw [hu]; norm_num
  have hpair (i j : Fin n) : 1 - (c i * c j + d i * d j) =
      8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
    have h₁ := hdouble (hu i) (hu j)
    change a i * a j + b i * b j = 2 * gram x y i j ^ 2 - 1 at h₁
    have h₂ := hdouble (hnorm i) (hnorm j)
    change c i * c j + d i * d j = 2 * (a i * a j + b i * b j)^2 - 1 at h₂
    rw [h₁] at h₂
    rw [h₂]
    ring
  have hc' (i : Fin n) : c i = 1 - 8*(x i*y i)^2 := by
    have h := hnorm i
    dsimp [b] at h
    dsimp [c, b]
    nlinarith only [h]
  have hd' (i : Fin n) : d i = 4*(x i*y i) - 8*((x i*y i)*(y i)^2) := by
    dsimp [a,b,d]
    linear_combination (4 * x i * y i) * hu i
  have hcs : (∑ i, c i) = (n : ℝ) - 8*J := by
    simp [hc', Finset.sum_sub_distrib, ← Finset.mul_sum, J]
  have hds : (∑ i, d i) = -8*K := by
    simp [hd', Finset.sum_sub_distrib, ← Finset.mul_sum, hc, K]
  have hexpand :
      8 * momentOn Finset.univ x y 1 = (n : ℝ)^2 - (∑ i, c i)^2 - (∑ i, d i)^2 := by
    calc
      _ = ∑ i, ∑ j, 8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
        simp only [momentOn, mul_one, Finset.mul_sum]
      _ = ∑ i, ∑ j, (1 - (c i * c j + d i * d j)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpair i j).symm
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hK : K^2 ≤ J * (μ - J) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin n => x i * y i) (g := fun i : Fin n => (y i)^2)
    have hyt (i : Fin n) : ((y i)^2)^2 = (y i)^2 - (x i * y i)^2 := by
      linear_combination ((y i)^2) * hu i
    simpa only [hyt, Finset.sum_sub_distrib, K, J, μ] using hcs
  rw [hcs,hds] at hexpand
  nlinarith only [hexpand, hK]

theorem small_mass_of_violation {n h μ C : ℝ} (hn : 9 ≤ n) (hμ : 0 ≤ μ)
    (hminor : μ ≤ n / 2) (hscale : 2 / 3 ≤ n*h)
    (hcorrection : h*μ*(n-μ) ≤ C) (hbad : C < 1) :
    μ < 2 := by
  have hn₀ : 0 < n := by linarith
  have hx : μ/n ≤ 1/2 := by
    rw [div_le_iff₀ hn₀]
    linarith only [hminor]
  have hf : 0 ≤ μ*(1-μ/n) := mul_nonneg hμ (by linarith only [hx])
  have hident : (n*h)*(μ*(1-μ/n)) = h*μ*(n-μ) := by
    field_simp [hn₀.ne'] <;> ring
  have hmain : (2 / 3)*(μ*(1-μ/n)) < 1 :=
    ((mul_le_mul_of_nonneg_right hscale hf).trans (hident.le.trans hcorrection)).trans_lt hbad
  have hfirst : μ < 3 := by
    have hpos := mul_nonneg hμ (show 0 ≤ 1/2-μ/n by linarith only [hx])
    nlinarith only [hmain, hpos]
  have hxd : μ/n ≤ 3/9 :=
    div_le_div₀ (by norm_num) hfirst.le (by norm_num) hn
  have hsecond : μ < 9/4 := by
    have hpos := mul_nonneg hμ (show 0 ≤ 3/9-μ/n by linarith only [hxd])
    nlinarith only [hmain, hpos]
  have hxe : μ/n ≤ (9/4)/9 :=
    div_le_div₀ (by norm_num) hsecond.le (by norm_num) hn
  have hm := mul_nonneg hμ (show 0 ≤ (9/4)/9-μ/n by linarith only [hxe])
  nlinarith only [hmain, hm]

end FrameUniformCertificate

namespace FrameUniformCertificate

/-- Convert the normalized moment bounds into the exact real expression used
by the rational energy boxes. The maximums remove any negative lower terms. -/
theorem energy_from_moments {s r μ n b₀ b₁ b₂ b₃ : ℝ} (hn : 9 ≤ n)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 2) (ht : r * (2-r) ≤ μ)
    (hb₀ : b₀ = 2*μ*(1-μ/n)) (hb₁ : 0 ≤ b₁)
    (hweak : (1-2*μ)*b₀ ≤ b₁)
    (hcov : 2*(1-4*μ/n)*max ((1-r*(2-r))*μ)
      ((r*(2-r))*(1-r*(2-r))+(μ-r*(2-r))*(1-(μ-r*(2-r)))) ≤ b₁)
    (htan : (675/1000)*b₀ + (291/1000)*b₁ ≤
      (693/1000)*b₀ + (193/1000)*b₁ + (109/1000)*b₂ + (76/1000)*b₃) :
    realLowerEnergy s r r μ μ ≤ (2 / 3) * ((693/1000)*b₀ + (193/1000)*b₁ +
      (109/1000)*b₂ + (76/1000)*b₃ - (182/1000)*s^2/n) := by
  let t := r * (2-r)
  let b := 2*μ*(1-μ/9)
  let u := μ-t
  let J := max 0 (max ((1-t)*μ) (t*(1-t)+u*(1-u)))
  have hn₀ : 0 < n := by linarith
  have hd : μ/n ≤ μ/9 := div_le_div_of_nonneg_left hμ (by norm_num) hn
  have hb : b ≤ b₀ := by
    rw [hb₀]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hd 1) (by positivity)
  have hb₀' : 0 ≤ b := by
    exact mul_nonneg (by positivity) (by linarith only [hμ₁])
  have hm : (1-2*μ)*b ≤ b₁ := by
    by_cases h : 0 ≤ 1 - 2*μ
    · exact (mul_le_mul_of_nonneg_left hb h).trans hweak
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb₀').trans hb₁
  have hJ : 2*(1-4*μ/9)*J ≤ b₁ := by
    have hd4 : 4*μ/n ≤ 4*μ/9 := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [J]
    by_cases h : 0 ≤ max ((1-t)*μ) (t*(1-t)+u*(1-u))
    · rw [max_eq_right h]
      apply le_trans _ hcov
      exact mul_le_mul_of_nonneg_right (by linarith only [hd4]) h
    · rw [max_eq_left (le_of_not_ge h), mul_zero]
      exact hb₁
  have hFirst : max 0 (max ((1-2*μ)*b) (2*(1-4*μ/9)*J)) ≤ b₁ :=
    max_le hb₁ (max_le hm hJ)
  have hpenalty : s^2/n ≤ s^2/9 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) hn
  simp only [realLowerEnergy, min_self, max_eq_right (sub_nonneg.mpr ht)]
  change (2 / 3) * ((675/1000)*b + (291/1000) *
    max 0 (max ((1-2*μ)*b) (2*(1-4*μ/9)*J)) - (182/1000)*s^2/9) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_div_assoc (182/1000 : ℝ) (s^2) 9, mul_div_assoc (182/1000 : ℝ) (s^2) n]
  linarith only [hb, hFirst, htan, hpenalty]

theorem energy_contradicts_competitor {s E n h C : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hs₁ : s ≤ 1) (hscale : 2 / 3 ≤ n*h) (htangent : h*E ≤ C)
    (hbad : C < 1-s^2) (henergy : 1-s^2 ≤ (2 / 3)*(E/n)) : False := by
  have hdefect : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ 1+s by linarith only [hs])]
  have hE : 0 ≤ E/n := by linarith only [hdefect.trans henergy]
  have hscaled := mul_le_mul_of_nonneg_right hscale hE
  have heq : n*h*(E/n) = h*E := by field_simp [hn.ne']
  rw [heq] at hscaled
  exact (not_lt_of_ge (henergy.trans (hscaled.trans htangent))) hbad

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem entropy_tangent {d : ℝ} (hd : -1 ≤ d) :
    (1 - d^2)/2 ≤ FrameDeletion.entropy d := by
  by_cases he : d = -1
  · subst d
    norm_num [FrameDeletion.entropy]
  let t := (1+d)/2
  have hp := lt_of_le_of_ne hd (Ne.symm he)
  have ht : 0 < t := by dsimp [t]; linarith only [hp]
  have hl := Real.log_le_sub_one_of_pos ht
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+d by linarith)
  change (1-d^2)/2 ≤ -(1+d)*Real.log t
  dsimp [t] at hm
  nlinarith only [hm]

theorem principal_defect_correction {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < 1) :
    let μ := ∑ i, (y i)^2
    h * μ * ((n : ℝ) - μ) ≤ ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
  intro μ
  have point (i j : Fin n) : h/2 * (1-(gram x y i j)^2) ≤
      FrameDeletion.correction h (gram x y i j) := by
    have hg : -1 ≤ gram x y i j := by
      have h := gram_det_identity x y hu i j
      by_contra! hbad
      have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ 1 by norm_num) (show 1 < -gram x y i j by linarith)
      nlinarith only [h, hs, sq_nonneg (x i * y j - x j * y i)]
    have h := (mul_le_mul_of_nonneg_left (entropy_tangent hg) hh₀).trans
      (FrameDeletion.correction_entropy hg hh₁)
    linarith only [h]
  have hsum : h/2 * momentOn Finset.univ x y 0 ≤
      ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
    simpa only [momentOn, mul_zero, pow_zero, one_mul, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j)
  rw [moment_zero_principal x y hu hc] at hsum
  nlinarith only [hsum]

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem covariance_mass_bounds {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (e : Fin n)
    (hy : ∀ i, (y i)^2 ≤ (y e)^2) :
    let μ := ∑ i, (y i)^2
    let t := (y e)^2
    let u := μ-t
    max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ ∑ i, (x i * y i)^2 := by
  intro μ t u
  have term (i : Fin n) : (x i*y i)^2 = (y i)^2 * (1-(y i)^2) := by
    linear_combination ((y i)^2) * hu i
  apply max_le
  · dsimp [μ]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [term]
      have h := mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hy i))
      dsimp [t]
      nlinarith only [h]
  · let A : Finset (Fin n) := Finset.univ.erase e
    have hrem : (∑ i ∈ A, (y i)^2) + (y e)^2 = μ :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    have hU : (∑ i ∈ A, (y i)^2) = u := by dsimp [u,t]; linarith only [hrem]
    have hpt (i : Fin n) (hi : i ∈ A) : ((y i)^2)^2 ≤ (y i)^2*u := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun j _ => sq_nonneg (y j)) hi).trans hU.le) (sq_nonneg _)
    have hSq : (∑ i ∈ A, ((y i)^2)^2) ≤ u^2 := by
      have h := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, hU] at h
      simpa only [pow_two] using h
    have hres : u*(1-u) ≤ ∑ i ∈ A, (x i * y i)^2 := by
      simp only [term, mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hU]
      nlinarith only [hSq]
    have hsum : (∑ i ∈ A, (x i * y i)^2) + (x e * y e)^2 = ∑ i, (x i * y i)^2 :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    rw [term e] at hsum
    dsimp [t]
    linarith only [hsum,hres]

theorem moment_mono_domain {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (x y : Fin n → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y h ≤ momentOn B x y h := by
  have hnonneg (i j : Fin n) : 0 ≤
      gram x y i j ^ (2*h) * (1 - gram x y i j ^ 2) := by
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    linarith only [gram_det_identity x y hu i j, sq_nonneg (x i*y j-x j*y i)]
  unfold momentOn
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, gram x y i j ^ (2*h) * (1-gram x y i j^2) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ => hnonneg i j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ =>
      Finset.sum_nonneg fun j _ => hnonneg i j

/-- A tangent at 1/3 absorbs the second and third weighted Gram moments.
The pointwise remainder is a nonnegative multiple of a shifted square. -/
private theorem two_moment_tangent {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) :
    let M (j : ℕ) := momentOn Finset.univ x y j
    (675/1000)*M 0 + (291/1000)*M 1 ≤
    (693/1000)*M 0 + (193/1000)*M 1 + (109/1000)*M 2 + (76/1000)*M 3 := by
  intro M
  let W (j : ℕ) (u v : Fin n) := gram x y u v ^ (2*j) * (1 - gram x y u v ^ 2)
  have h (u v : Fin n) :
      (675/1000)*W 0 u v + (291/1000)*W 1 u v ≤
      (693/1000)*W 0 u v + (193/1000)*W 1 u v + (109/1000)*W 2 u v + (76/1000)*W 3 u v := by
    have h₀ : 0 ≤ 1 - gram x y u v ^ 2 := by
      linarith only [gram_det_identity x y hu u v, sq_nonneg (x u * y v - x v * y u)]
    have h₁ : 0 ≤ (gram x y u v ^ 2 - 1/3)^2 * (76 * gram x y u v ^ 2 + 479/3) + 7/27 :=
      by positivity
    simp only [W, Nat.reduceMul, pow_zero, one_mul]
    linarith only [mul_nonneg h₀ h₁]
  simp only [M, momentOn, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v

theorem principal_normalized_energy {n : ℕ} (x y : Fin n → ℝ)
    (hn : 9 ≤ (n : ℝ)) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (hc : (∑ i,x i*y i) = 0) (e : Fin n) (hy : ∀ i, (y i)^2 ≤ (y e)^2)
    {s r : ℝ} (ht : r*(2-r) = (y e)^2) (hμMax : (∑ i, (y i)^2) ≤ 2) :
    let M (j : ℕ) := momentOn Finset.univ x y j / (n : ℝ)
    realLowerEnergy s r r (∑ i, (y i)^2) (∑ i, (y i)^2) ≤
      (2 / 3)*((693/1000)*M 0+(193/1000)*M 1+
        (109/1000)*M 2+(76/1000)*M 3-(182/1000)*s^2/(n : ℝ)) := by
  intro M
  let N := (n : ℝ)
  let μ := ∑ i, (y i)^2
  let t := (y e)^2
  let u := μ-t
  have hN : 0 < N := by linarith
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hT : t ≤ μ := Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ e)
  have h₀ : M 0 = 2*μ*(1-μ/N) := by
    dsimp [M]
    rw [moment_zero_principal x y hu hc]
    change 2*μ*(N-μ)/N = _
    field_simp [hN.ne'] <;> ring
  have hM (j : ℕ) : 0 ≤ M j := by
    have h := moment_mono_domain (A := (∅ : Finset (Fin n))) (B := Finset.univ)
      (Finset.empty_subset _) x y hu j
    simp [momentOn] at h
    exact div_nonneg h hN.le
  have hWeak : (1-2*μ)*M 0 ≤ M 1 := by
    have h := (div_le_div_iff_of_pos_right hN).mpr (moment_lower_on Finset.univ x y hu 1)
    change momentOn Finset.univ x y 0 * (max 0 (1-2*μ))^1/N ≤ M 1 at h
    rw [pow_one] at h
    rw [mul_comm (momentOn Finset.univ x y 0), mul_div_assoc] at h
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM 0)).trans h
  have hCov : 2*(1-4*μ/N)*max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ M 1 := by
    let J := max ((1-t)*μ) (t*(1-t)+u*(1-u))
    have hJ := covariance_mass_bounds x y hu e hy
    have hcoef : 0 ≤ 2*(N-4*μ) := by linarith only [hn,hμMax]
    have h := (mul_le_mul_of_nonneg_left hJ hcoef).trans (moment_one_covariance x y hu hc)
    change 2*(N-4*μ)*J ≤ momentOn Finset.univ x y 1 at h
    apply (le_div_iff₀ hN).mpr
    change (2*(1-4*μ/N)*J)*N ≤ momentOn Finset.univ x y 1
    have he : (2*(1-4*μ/N)*J)*N = 2*(N-4*μ)*J := by
      field_simp [hN.ne'] <;> ring
    rw [he]
    exact h
  apply energy_from_moments hn hμ hμMax (ht.trans_le hT) h₀ (hM 1) hWeak
  · rw [ht]
    exact hCov
  · have htan := div_le_div_of_nonneg_right (two_moment_tangent x y hu) hN.le
    simpa only [M, N, add_div, mul_div_assoc] using htan

end FrameUniformCertificate

end


section

open scoped BigOperators

namespace FrameDeletion

open OMA.S_arxiv_2212_04444

/-- The squared length of the vector sum is the sum of all Gram entries. -/
theorem sum_norm_gram {n : ℕ} (u : Fin n → ℝ × ℝ) :
    dot (vectorSum u) (vectorSum u)=∑ i,∑ j,dot (u i) (u j) := by
  simp only [dot,vectorSum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

/-- The strict correction and moment inequalities after an arbitrary orthogonal
change of coordinates on the doubled vectors. -/
theorem strict_competitor_gram (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k))
    (V : Fin (2*k+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) :
    let s := vectorSum V
    let c := ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))
    0 ≤ c ∧ c<1-dot s s ∧ dot s s<1 := by
  simpa only [sum_norm_gram,gram] using
    (strict_competitor_correction k hp hp2 X hX hbad)

end FrameDeletion

open scoped BigOperators

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameTransition

/-- Charge the two deleted rows in full. The exceptional row is disjoint from
both, so its entries in the deleted columns can be charged as well. -/
private theorem deleted_rows {n : ℕ} (g : Fin n → Fin n → ℝ) (gn : ∀ i j, 0 ≤ g i j)
    (e i j : Fin n) (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j) :
    let A : Finset (Fin n) := {i,j}
    (∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, g u v) + ((∑ v, g i v) + g e i) +
      ((∑ v, g j v) + g e j) ≤ ∑ u, ∑ v, g u v := by
  classical
  intro A
  have he : e ∈ Aᶜ := by simp [A,hei,hej]
  have hedge : g e i + g e j ≤ ∑ u ∈ Aᶜ, ∑ v ∈ A, g u v := by
    have h := Finset.single_le_sum (f := fun u => ∑ v ∈ A, g u v)
      (fun u _ => Finset.sum_nonneg fun v _ => gn u v) he
    simpa [A,hij] using h
  have hrows : (∑ u ∈ A, ∑ v, g u v) = (∑ v, g i v) + ∑ v, g j v := by
    simp [A,hij]
  have hcut : (∑ u ∈ Aᶜ, ∑ v, g u v) =
      (∑ u ∈ Aᶜ, ∑ v ∈ A, g u v) + ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, g u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl A (g u)).symm
  have htotal := Finset.sum_add_sum_compl A (fun u => ∑ v, g u v)
  rw [hrows,hcut] at htotal
  linarith only [htotal,hedge]

/-- A pair may use the full strict advantage of the original frame in
addition to the gain removed by its rows and the exceptional entries. -/
private theorem transport_rows (k : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (e i j : Fin (2*(k+1)+1)) (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (hpair : quadraticChange (vectorSum (doubled X)) (doubled X i) (doubled X j) + (1/1000000)/((k:ℝ)+1) <
      ((∑ v, gainAt p X i v) + gainAt p X e i) +
      ((∑ v, gainAt p X j v) + gainAt p X e j) +
      (framePotential p (repeatedAxes (k+1)) - framePotential p X)) :
    ∃ Y : Configuration (2*k+1), UnitConfiguration Y ∧
      framePotential p Y + (1/1000000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  classical
  let A : Finset (Fin (2*(k+1)+1)) := {i,j}
  let R := Aᶜ
  have hc : R.card=2*k+1 := by
    simp only [R,A,Finset.card_compl,Finset.card_pair hij,Fintype.card_fin]
    omega
  let equiv : Fin (2*k+1) ≃ ↥R := Fintype.equivOfCardEq (by simpa using hc.symm)
  let f (z : Fin (2*k+1)) : Fin (2*(k+1)+1) := (equiv z).val
  let Y : Configuration (2*k+1) := fun z => X (f z)
  have hY : UnitConfiguration Y := fun z => hX (f z)
  refine ⟨Y,hY,?_⟩
  have reindex (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=∑ u∈R,v u := by
    calc
      _ = ∑ z : ↥R,v z.val := equiv.sum_comp (fun z : ↥R => v z.val)
      _ = _ := Finset.sum_attach R v
  have coord (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=(∑ u,v u)-v i-v j := by
    have hsum := Finset.sum_add_sum_compl A v
    have hA : (∑ u∈A,v u)=v i+v j := by simp [A,hij]
    rw [hA] at hsum
    rw [reindex]
    dsimp [R]
    linarith only [hsum]
  let s := vectorSum (doubled X)
  let s' := vectorSum (doubled Y)
  have sx : s'.1=s.1-(doubled X i).1-(doubled X j).1 := coord (fun u => (doubled X u).1)
  have sy : s'.2=s.2-(doubled X i).2-(doubled X j).2 := coord (fun u => (doubled X u).2)
  have hd : (dot s' s'-dot s s)/2=quadraticChange s (doubled X i) (doubled X j) := by
    unfold dot quadraticChange
    rw [sx,sy]
    ring
  have both : (∑ a,∑ b,gainAt p Y a b) = ∑ u∈R,∑ v∈R,gainAt p X u v := by
    change (∑ a,∑ b,gainAt p X (f a) (f b))=_
    calc
      _ = ∑ a,∑ v∈R,gainAt p X (f a) v := Finset.sum_congr rfl fun a _ =>
        reindex (fun v => gainAt p X (f a) v)
      _ = _ := reindex (fun u => ∑ v∈R,gainAt p X u v)
  have hrows := deleted_rows (gainAt p X) (gainAt_nonneg p hp.le hp2 hX) e i j hij hei hej
  change (∑ u∈R,∑ v∈R,gainAt p X u v) + ((∑ v,gainAt p X i v) + gainAt p X e i) +
    ((∑ v,gainAt p X j v) + gainAt p X e j) ≤ ∑ u,∑ v,gainAt p X u v at hrows
  have hy := discrepancy k hp Y hY
  have hx := discrepancy (k+1) hp X hX
  change _ = _ + (dot s' s'-1)/2 at hy
  change _ = _ + (dot s s-1)/2 at hx
  change quadraticChange s (doubled X i) (doubled X j) + (1/1000000)/((k:ℝ)+1) < _ at hpair
  linarith only [hx,hy,hpair,hrows,both,hd]

set_option maxHeartbeats 800000 in
/-- Each regular point receives its entire gain row and one entry of the
exceptional row. These weights sum to the total gain G. Adding half the
strict advantage B to each weight increases their sum to G + m B, strictly
above G + B = (1 - |s|²)/2 for m > 1. The selected pair spends only B. -/
theorem transport_average_groups (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (σ : ((Fin (k+1) ⊕ Fin (k+1)) ⊕ Unit) ≃ Fin (2*(k+1)+1))
    (D ρ : ℝ) :
    let s := vectorSum V
    let e := V (σ (.inr ()))
    let u : Fin (k+1) → ℝ × ℝ := fun i => V (σ (.inl (.inl i)))
    let v : Fin (k+1) → ℝ × ℝ := fun j => V (σ (.inl (.inr j)))
    let m : ℝ := k+1
    dot s e ≤ ρ →
    2*m^2-2*m*D ≤ dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) →
    m*(D+ρ-dot s s)+(1+dot s s-2*ρ)/2 + m*(1/1000000) ≤ m*(1-dot s s)/2 →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (1/1000000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro s e u v m hρ hD hm
  have hunit (i : Fin (2*(k+1)+1)) : dot (V i) (V i)=1 :=
    (gram i i).trans (doubled_unit hX i)
  have coord (f : Fin (2*(k+1)+1) → ℝ) :
      (∑ i,f i)=(∑ i : Fin (k+1),f (σ (.inl (.inl i))))+
        (∑ j : Fin (k+1),f (σ (.inl (.inr j))))+f (σ (.inr ())) := by
    calc
      _ = ∑ z,f (σ z) := (σ.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_sum_type]
  have hs₁ : s.1=(vectorSum u).1+(vectorSum v).1+e.1 := coord (fun i => (V i).1)
  have hs₂ : s.2=(vectorSum u).2+(vectorSum v).2+e.2 := coord (fun i => (V i).2)
  have hcast : ((k+1:ℕ):ℝ)=m := by simp [m]
  have hm1 : 1 < m := by
    dsimp [m]
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hD' : 2*((k+1:ℕ):ℝ)^2-2*((k+1:ℕ):ℝ)*D ≤
      dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) := by rw [hcast]; exact hD
  have hquad := sum_change_upper (k:=k+1) (by omega) u v
    (fun i => hunit _) (fun j => hunit _) (hunit _) hs₁ hs₂ hρ hD'
  rw [hcast] at hquad
  let c := σ (Sum.inr ())
  let g := gainAt p X
  let B := framePotential p (repeatedAxes (k+1)) - framePotential p X
  have hB : 0 < B := sub_pos.mpr hbad
  have hdiag : g c c = 0 := by
    have h : FrameCore.dot X c c = 1 := by
      unfold FrameCore.dot
      rw [← pow_two,← pow_two,FrameCore.unit hX c]
    change Real.rpow |FrameCore.dot X c c| p - (FrameCore.dot X c c)^2 = 0
    rw [h,abs_one,show Real.rpow 1 p = 1 from Real.one_rpow _,one_pow,sub_self]
  have hsq : dot s s = dot (vectorSum (doubled X)) (vectorSum (doubled X)) := by
    change dot (vectorSum V) (vectorSum V) = _
    simp only [sum_norm_gram,gram]
  have hsum : (1-dot s s)/2 = (∑ i,∑ j,g i j) + B := by
    have hx := discrepancy (k+1) hp X hX
    rw [← hsq] at hx
    dsimp only [g,B]
    linarith only [hx]
  let w (a : Fin (2*(k+1)+1)) := (∑ j,g a j) + g c a + B/2
  let wu (i : Fin (k+1)) := w (σ (.inl (.inl i)))
  let wv (j : Fin (k+1)) := w (σ (.inl (.inr j)))
  have hw : (∑ i,wu i) + (∑ j,wv j) = (∑ i,∑ j,g i j) + m*B := by
    have hrows := coord (fun i => ∑ j,g i j)
    have hex := coord (g c)
    change (∑ i,g c i) = (∑ i : Fin (k+1),g c (σ (.inl (.inl i)))) +
      (∑ j : Fin (k+1),g c (σ (.inl (.inr j)))) + g c c at hex
    rw [hdiag] at hex
    simp only [wu,wv,w,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hcast]
    dsimp only [c] at hex ⊢
    linarith only [hrows,hex]
  have hstrict : (1-dot s s)/2 < (∑ i,wu i) + (∑ j,wv j) := by
    rw [hsum,hw]
    nlinarith only [mul_pos (sub_pos.mpr hm1) hB]
  obtain ⟨i,j,hij⟩ := pair_from_total (s:=s) (k:=k+1) (by omega) u v wu wv (by
    rw [hcast]
    apply ((add_le_add_left hquad (m*(1/1000000))).trans hm).trans_lt
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hstrict (by linarith only [hm1]))
  let a := σ (Sum.inl (Sum.inl i))
  let b := σ (Sum.inl (Sum.inr j))
  have hab : a≠b := fun h => by simpa [a,b] using σ.injective h
  have hca : c≠a := fun h => by simpa [c,a] using σ.injective h
  have hcb : c≠b := fun h => by simpa [c,b] using σ.injective h
  rw [hcast] at hij
  change quadraticChange (vectorSum V) (V a) (V b) + (1/1000000)/((k:ℝ)+1) < w a + w b at hij
  have hcharge : w a + w b =
      ((∑ j,g a j) + g c a) + ((∑ j,g b j) + g c b) + B := by
    dsimp only [w]
    ring
  rw [quadraticChange_congr V (doubled X) gram,hcharge] at hij
  exact transport_rows k hp hp2 X hX c a b hab hca hcb hij

end FrameDeletion

namespace FramePowerFive

open Set

def gram {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i*a j+b i*b j

private theorem gram_abs {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1)
    (i j : Fin n) : |gram a b i j| ≤ 1 := by
  have he : (gram a b i j)^2+(a i*b j-b i*a j)^2=1 := by
    calc
      _ = ((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  nlinarith only [he,sq_nonneg (a i*b j-b i*a j), sq_abs (gram a b i j),
    abs_nonneg (gram a b i j)]

private theorem gram_first {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, gram a b i j := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, a i), sq_nonneg (∑ i, b i)]

private theorem gram_cubic {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    3*(∑ i,∑ j,gram a b i j) ≤ 4*(∑ i,∑ j,(gram a b i j)^3) := by
  let x (i : Fin n) := (a i)^3-3*a i*(b i)^2
  let y (i : Fin n) := 3*(a i)^2*b i-(b i)^3
  have hp (i j : Fin n) : 4*(gram a b i j)^3-3*gram a b i j=gram x y i j := by
    calc
      _ = 4*(gram a b i j)^3-3*gram a b i j*((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by simp [h]
      _ = _ := by dsimp [gram,x,y]; ring
  have hh : 0 ≤ ∑ i, ∑ j, (4*(gram a b i j)^3-3*gram a b i j) := by
    simpa only [hp] using (gram_first x y)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  linarith only [hh]

end FramePowerFive

namespace FramePowerFive

open Set

private noncomputable def tailWeight : ℝ := 319/420-Real.log 2
private noncomputable def logTaylor (x : ℝ) : ℝ := x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7
private noncomputable def logGap (x : ℝ) := logTaylor x-tailWeight*x^8-Real.log (1+x)
private noncomputable def gapSlope (x : ℝ) := x^7*(1-8*tailWeight*(1+x))/(1+x)

private theorem tail_pos : 0<tailWeight := by
  dsimp [tailWeight]; linarith only [Real.log_two_lt_d9]

private theorem tail_small : 8*tailWeight<1 := by
  dsimp [tailWeight]; linarith only [Real.log_two_gt_d9]

private theorem logGap_deriv {x : ℝ} (hx : -1<x) : HasDerivAt logGap (gapSlope x) x := by
  have h2 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2))
  have h3 := h2.add ((hasDerivAt_pow 3 x).div_const 3)
  have h4 := h3.sub ((hasDerivAt_pow 4 x).div_const 4)
  have h5 := h4.add ((hasDerivAt_pow 5 x).div_const 5)
  have h6 := h5.sub ((hasDerivAt_pow 6 x).div_const 6)
  have h7 := h6.add ((hasDerivAt_pow 7 x).div_const 7)
  have h8 := h7.sub ((hasDerivAt_pow 8 x).const_mul tailWeight)
  have hlin : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hn : (1+x:ℝ)≠0 := by linarith
  have ht := h8.sub ((Real.hasDerivAt_log hn).comp x hlin)
  convert! ht using 1 <;> try rfl
  dsimp [gapSlope]
  field_simp [hn] <;> ring

private theorem logGap_between {a b : ℝ} (ha : -1<a) (hab : a<b) :
    ∃ c∈Ioo a b,logGap b-logGap a=gapSlope c*(b-a) := by
  have hc : ContinuousOn logGap (Icc a b) := fun x hx =>
    (logGap_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',h⟩ := exists_hasDerivAt_eq_slope logGap gapSlope hab hc
    (fun x hx => logGap_deriv (ha.trans hx.1))
  exact ⟨c,hc',(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h |>.symm⟩

/-- A degree-eight upper bound for the logarithm anchored at both 0 and 1.
Its error derivative has at most one zero in (0,1). -/
theorem log_minorant_gap {x : ℝ} (hx : -1<x) (hx1 : x ≤ 1) : 0 ≤ logGap x := by
  have h₀ : logGap 0=0 := by norm_num [logGap,logTaylor]
  have h₁ : logGap 1=0 := by norm_num [logGap,logTaylor,tailWeight] <;> ring
  rcases lt_trichotomy x 0 with hn|hz|hp
  · obtain ⟨c,hc,he⟩ := logGap_between hx hn
    have hpow : c^7 ≤ 0 := by
      rw [show c^7=(c^3)^2*c by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.2.le
    have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
      nlinarith only [tail_small,mul_nonpos_of_nonneg_of_nonpos tail_pos.le hc.2.le]
    have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hpow hbr) (by linarith only [hx,hc.1])
    linarith only [he,h₀,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hn.le)]
  · rw [hz,h₀]
  · rcases hx1.eq_or_lt with he|hl
    · rw [he,h₁]
    by_cases h : 0 ≤ 1-8*tailWeight*(1+x)
    · obtain ⟨c,hc,he⟩ := logGap_between (by norm_num : (-1:ℝ)<0) hp
      have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
        nlinarith only [h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.2.le)]
      have hs : 0 ≤ gapSlope c := div_nonneg
        (mul_nonneg (pow_nonneg hc.1.le _) hbr) (by linarith only [hc.1])
      linarith only [he,h₀,mul_nonneg hs (sub_nonneg.mpr hp.le)]
    · obtain ⟨c,hc,he⟩ := logGap_between hx hl
      have hbr : 1-8*tailWeight*(1+c) ≤ 0 := by
        nlinarith only [le_of_not_ge h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.1.le)]
      have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hp.trans hc.1).le _) hbr)
        (by linarith only [hp,hc.1])
      linarith only [he,h₁,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hl.le)]

private noncomputable def entropyPoly (d : ℝ) : ℝ :=
  Real.log 2*(1-d^2)+(Real.log 2-1/2)*(d^2*(1-d^2))+
  (Real.log 2-7/12)*(d^4*(1-d^2))+(Real.log 2-37/60)*(d^6*(1-d^2))+
  (Real.log 2-1)*d+(1/6)*d^3+(1/20)*d^5+(1/42)*d^7+tailWeight*d^9

theorem entropy_pointwise {d : ℝ} (hd : d∈Icc (-1) 1) :
    entropyPoly d ≤ FrameDeletion.entropy d := by
  rcases hd.1.eq_or_lt with he|hl
  · rw [← he]
    norm_num [entropyPoly,FrameDeletion.entropy,tailWeight] <;> ring_nf <;> norm_num
  · have hh := log_minorant_gap hl hd.2
    dsimp [logGap] at hh
    have hpos : 0<1+d := by linarith only [hl]
    have heq : entropyPoly d=(1+d)*(Real.log 2-logTaylor d+tailWeight*d^8) := by
      dsimp [entropyPoly,logTaylor,tailWeight]; ring
    rw [heq,FrameDeletion.entropy,Real.log_div hpos.ne' (by norm_num)]
    nlinarith only [mul_nonneg hpos.le hh]

noncomputable def evenMoment {n : ℕ} (a b : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i,∑ k,(gram a b i k)^(2*j)*(1-(gram a b i k)^2)

/-- Four entropy moments with the rational constants in the uniform deletion
certificate, valid for every size and planar unit configuration. -/
theorem uniform_entropy_lower {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i,(a i)^2+(b i)^2=1) :
    (693/1000)*evenMoment a b 0+(193/1000)*evenMoment a b 1+
      (109/1000)*evenMoment a b 2+(76/1000)*evenMoment a b 3-
      (182/1000)*(∑ i,∑ j,gram a b i j) ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j) := by
  let M := evenMoment a b
  let S := ∑ i,∑ j,gram a b i j
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  have hM (j : ℕ) : 0 ≤ M j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    have ha := abs_le.mp (gram_abs a b h i k)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+gram a b i k by linarith only [ha.1])]
  have hS : 0 ≤ S := gram_first a b
  let T (m : ℕ) := ∑ i,∑ j,(gram a b i j)^m
  have h₃ : 3*S ≤ 4*T 3 := gram_cubic a b h
  have h₅ : 0 ≤ T 5 := FrameHermite.planar_gram_power_sum a b 5
  have h₇ : 0 ≤ T 7 := FrameHermite.planar_gram_power_sum a b 7
  have h₉ : 0 ≤ T 9 := FrameHermite.planar_gram_power_sum a b 9
  have hsum : (∑ i,∑ j,entropyPoly (gram a b i j)) ≤ E := Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => entropy_pointwise (abs_le.mp (gram_abs a b h i j))
  have hdec : Real.log 2*M 0+(Real.log 2-1/2)*M 1+
      (Real.log 2-7/12)*M 2+(Real.log 2-37/60)*M 3+
      (Real.log 2-1)*S+(1/6)*T 3+(1/20)*T 5+(1/42)*T 7+tailWeight*T 9 ≤ E := by
    simpa only [entropyPoly,Finset.sum_add_distrib,← Finset.mul_sum,M,evenMoment,S,T,
      Nat.reduceMul,pow_zero,one_mul] using hsum
  change (693/1000)*M 0+(193/1000)*M 1+(109/1000)*M 2+(76/1000)*M 3-(182/1000)*S ≤ E
  have w (i : ℕ) (u v : ℝ) (hu : u ≤ v) : u*M i ≤ v*M i := mul_le_mul_of_nonneg_right hu (hM i)
  nlinarith only [hdec,h₃,h₅,h₇,mul_nonneg tail_pos.le h₉,
    w 0 (693/1000) (Real.log 2) (by linarith only [Real.log_two_gt_d9]),
    w 1 (193/1000) (Real.log 2-1/2) (by linarith only [Real.log_two_gt_d9]),
    w 2 (109/1000) (Real.log 2-7/12) (by linarith only [Real.log_two_gt_d9]),
    w 3 (76/1000) (Real.log 2-37/60) (by linarith only [Real.log_two_gt_d9]),
    mul_nonneg (show 0 ≤ Real.log 2-7/8+182/1000 by linarith only [Real.log_two_gt_d9]) hS]

end FramePowerFive

namespace FrameDeletion

/-- Once the exceptional row is removed, an even number of regular vectors
with rounded horizontal sum of absolute value below two split equally. -/
theorem regular_partition (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (hbalance : |∑ i,x i|+u<2) :
    ∃ σ : (Fin m ⊕ Fin m) ≃ Fin (2*m),
      (∀ i,0 ≤ x (σ (.inl i))) ∧ (∀ j,x (σ (.inr j)) ≤ 0) := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let sign (i : Fin (2*m)) : ℝ := if i∈A then 1 else -1
  have mem (i : Fin (2*m)) : i∈A ↔ 0 ≤ x i := by simp [A]
  have point (i : Fin (2*m)) : |sign i-x i| ≤ (y i)^2 := by
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hl := abs_le.mp hab
    have hs : |sign i-x i|=1-|x i| := by
      by_cases hi : i∈A
      · simp [sign,hi,abs_of_nonneg ((mem i).mp hi),abs_of_nonneg (sub_nonneg.mpr hl.2)]
      · have hn : x i<0 := lt_of_not_ge (fun h => hi ((mem i).mpr h))
        simp [sign,hi,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [hs]
    nlinarith only [unit i,sq_abs (x i),mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr hab)]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => sign i-x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i)
  rw [Finset.sum_sub_distrib,hu] at herr
  have hsign : |∑ i,sign i|<2 := by
    have h := abs_add_le ((∑ i,sign i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at h
    linarith only [h,herr,hbalance]
  have he : (∑ i,sign i)=(A.card:ℝ)-Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A sign]
    have hp (i : Fin (2*m)) (hi : i∈A) : sign i=1 := if_pos hi
    have hn (i : Fin (2*m)) (hi : i∈Aᶜ) : sign i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl hp,Finset.sum_congr rfl hn] <;> ring
  rw [he,abs_lt] at hsign
  have ha : A.card<Aᶜ.card+2 := by
    exact_mod_cast (show (A.card:ℝ)<Aᶜ.card+2 by linarith only [hsign.2])
  have hb : Aᶜ.card<A.card+2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ)<A.card+2 by linarith only [hsign.1])
  have hc : A.card+Aᶜ.card=2*m := by simp
  have hA : A.card=m := by omega
  let L : Fin m ≃ {i : Fin (2*m) // i∈A} := Fintype.equivOfCardEq (by simp [hA])
  let R : Fin m ≃ {i : Fin (2*m) // i∉A} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,hA,Fintype.card_fin,Fintype.card_fin]
    omega)
  let σ := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i => i∈A))
  refine ⟨σ,fun i => (mem (L i).val).mp (L i).property,?_⟩
  intro j
  exact le_of_not_ge (fun h => (R j).property ((mem (R j).val).mpr h))

/-- Uniform displacement bound supplied by the total squared transverse coordinate. -/
theorem regular_displacement {n : ℕ} (x y : Fin n → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u) :
    (∑ i,(1-|x i|)) ≤ u/(1+Real.sqrt (1-u)) := by
  let b := Real.sqrt (1-u)
  have hb : 0<b+1 := by dsimp [b]; positivity
  have h (i : Fin n) : (1-|x i|)*(1+b) ≤ (y i)^2 := by
    have hiy : (y i)^2 ≤ u := by
      rw [← hu]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hmin : b ≤ |x i| := (Real.sqrt_le_left (abs_nonneg _)).mpr
      (by nlinarith only [unit i,hiy,sq_abs (x i)])
    nlinarith only [unit i,sq_abs (x i),
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hmin)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul,hu] at hsum
  exact (le_div_iff₀ (by dsimp [b] at hb; linarith : 0<1+Real.sqrt (1-u))).mpr hsum

/-- Sum of squared group resultants, with the exact displacement input
consumed by the deletion averaging theorem. -/
theorem regular_group_projection (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (σ : (Fin m ⊕ Fin m) ≃ Fin (2*m))
    (hP : ∀ i,0 ≤ x (σ (.inl i))) (hQ : ∀ j,x (σ (.inr j)) ≤ 0) :
    let P (i : Fin m) := (x (σ (.inl i)),y (σ (.inl i)))
    let Q (j : Fin m) := (x (σ (.inr j)),y (σ (.inr j)))
    2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤
      dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  intro P Q
  have he : (∑ i,(1-|x i|))=((m:ℝ)-(vectorSum P).1)+((m:ℝ)+(vectorSum Q).1) := by
    rw [← σ.sum_comp (fun i => 1-|x i|),Fintype.sum_sum_type]
    simp only [abs_of_nonneg (hP _),abs_of_nonpos (hQ _),Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,P,Q,vectorSum,sub_neg_eq_add]
  have hdis := regular_displacement x y unit u hu
  rw [he] at hdis
  have hm := mul_le_mul_of_nonneg_left hdis (show 0 ≤ 2*(m:ℝ) by positivity)
  unfold dot
  nlinarith only [hm,sq_nonneg ((m:ℝ)-(vectorSum P).1),sq_nonneg ((m:ℝ)+(vectorSum Q).1),
    sq_nonneg (vectorSum P).2,sq_nonneg (vectorSum Q).2]

/-- Keep a chosen exceptional index fixed, partition the remaining original
indices, and furnish the squared resultants used by the averaging proof. -/
theorem exceptional_partition (m : ℕ) (V : Fin (2*m+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (e : Fin (2*m+1)) (u : ℝ)
    (hu : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u)
    (hbalance : |(vectorSum V).1|+|(V e).1|+u<2) :
    ∃ π : ((Fin m ⊕ Fin m) ⊕ Unit) ≃ Fin (2*m+1),
      π (.inr ())=e ∧
      let P (i : Fin m) := V (π (.inl (.inl i)))
      let Q (j : Fin m) := V (π (.inl (.inr j)))
      2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤
        dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  let x (i : Fin (2*m)) := (V (e.succAbove i)).1
  let y (i : Fin (2*m)) := (V (e.succAbove i)).2
  have hr (i : Fin (2*m)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit (e.succAbove i)
  have hsum : (vectorSum V).1=(V e).1+∑ i,x i := by
    change (∑ i,(V i).1)=_
    calc
      _ = ∑ z : Option (Fin (2*m)),(V ((finSuccEquiv' e).symm z)).1 :=
        ((finSuccEquiv' e).symm.sum_comp (fun i => (V i).1)).symm
      _ = _ := by simp [Fintype.sum_option,x] <;> ring
  have hab : |∑ i,x i|+u<2 := by
    have ht := abs_sub (vectorSum V).1 (V e).1
    rw [show (vectorSum V).1-(V e).1=(∑ i,x i) by linarith only [hsum]] at ht
    linarith only [ht,hbalance]
  obtain ⟨σ,hP,hQ⟩ := regular_partition m x y hr u hu hab
  let π := ((Equiv.sumCongr σ (Equiv.refl Unit)).trans
    (Equiv.optionEquivSumPUnit (Fin (2*m))).symm).trans (finSuccEquiv' e).symm
  refine ⟨π,by simp [π],?_⟩
  simpa only [π,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.optionEquivSumPUnit_symm_inl,finSuccEquiv'_symm_some,x,y,Prod.mk.eta] using
    regular_group_projection m x y hr u hu σ hP hQ

end FrameDeletion

namespace FramePowerFive
private theorem cross_unit_bound {u v w z : ℝ} (hu : u^2+v^2=1)
    (hw : w^2+z^2=1) (hs : u*w ≤ 0) (hh : v^2+z^2 ≤ 1) :
    1+u*w+v*z ≤ v^2+z^2 := by
  have hid : (u*w)^2-(v*z)^2 = 1-v^2-z^2 := by
    calc
      _ = (u^2)*(w^2) - (v*z)^2 := by ring
      _ = _ := by rw [show u^2=1-v^2 by linarith, show w^2=1-z^2 by linarith]; ring
  have h₁ : v*z ≤ -(u*w) := by
    by_contra! bad
    have hpos : 0 < (v*z - (-(u*w))) * (v*z + (-(u*w))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hpos,hid,hh]
  have h₂ : -(u*w)+v*z ≤ 1 := by
    nlinarith only [hu,hw,sq_nonneg (u+w),sq_nonneg (v-z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),hid]

private theorem generic_partition (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) < 1) :
    ∃ A : Finset (Fin (2*m+1)), A.card=m ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ, x i*x j ≤ 0 := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let σ (i : Fin (2*m+1)) : ℝ := if i ∈ A then 1 else -1
  have mem (i : Fin (2*m+1)) : i ∈ A ↔ 0 ≤ x i := by simp [A]
  have mem' (i : Fin (2*m+1)) : i ∈ Aᶜ ↔ x i < 0 := by simp [A]
  have hx (i : Fin (2*m+1)) : |x i| ≤ 1 := by
    exact abs_le_of_sq_le_sq (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hm (i : Fin (2*m+1)) : |σ i - x i| ≤ (y i)^2 := by
    have hb := abs_le.mp (hx i)
    have he : |σ i - x i| = 1 - |x i| := by
      by_cases hp : i ∈ A
      · simp [σ,hp,abs_of_nonneg ((mem i).mp hp), abs_of_nonneg (sub_nonneg.mpr hb.2)]
      · have hn := (mem' i).mp (Finset.mem_compl.mpr hp)
        simp [σ,hp,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [he]
    nlinarith only [h i,sq_abs (x i),
      mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr (hx i))]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => σ i - x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i)
  rw [Finset.sum_sub_distrib] at herr
  have hb : |∑ i, x i| ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hs2,sq_nonneg (∑ i,y i)]) hs
  have ha : |∑ i, σ i| < 2 := by
    have ht := abs_add_le ((∑ i,σ i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at ht
    linarith only [ht,herr,hμ,hb,hs1]
  have e : (∑ i,σ i) = (A.card:ℝ) - Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A σ]
    have ep (i : Fin (2*m+1)) (hi : i ∈ A) : σ i=1 := if_pos hi
    have en (i : Fin (2*m+1)) (hi : i ∈ Aᶜ) : σ i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl ep,Finset.sum_congr rfl en]
    <;> ring
  rw [e, abs_lt] at ha
  have hp : A.card < Aᶜ.card + 2 := by
    exact_mod_cast (show (A.card:ℝ) < Aᶜ.card+2 by linarith only [ha.2])
  have hn : Aᶜ.card < A.card + 2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ) < A.card+2 by linarith only [ha.1])
  have hc : A.card + Aᶜ.card = 2*m+1 := by simp
  by_cases hh : A.card=m
  · exact ⟨A,hh,fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos
      ((mem i).mp hi) ((mem' j).mp hj).le⟩
  · refine ⟨Aᶜ,by omega,?_⟩
    intro i hi j hj
    have hj' : j ∈ A := by simpa using hj
    exact mul_nonpos_of_nonpos_of_nonneg ((mem' i).mp hi).le ((mem j).mp hj')

private theorem generic_cross (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (A : Finset (Fin (2*m+1))) (hA : A.card=m) :
    (m:ℝ)*(1-s) ≤ (∑ i ∈ A, ∑ j ∈ Aᶜ, (1+gram x y i j)/2) +
      ∑ i ∈ Aᶜ, ∑ j ∈ A, (1+gram x y i j)/2 := by
  classical
  let ax := ∑ i ∈ A, x i
  let ay := ∑ i ∈ A, y i
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have he (S U : Finset (Fin (2*m+1))) : (∑ i ∈ S, ∑ j ∈ U, gram x y i j) =
      (∑ i ∈ S, x i)*(∑ j ∈ U, x j) + (∑ i ∈ S,y i)*(∑ j ∈ U,y j) := by
    simp only [gram,Finset.sum_add_distrib, Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  have hnorm : ax^2+ay^2 ≤ (m:ℝ)^2 := by
    change (∑ i ∈ A,x i)^2+(∑ i ∈ A,y i)^2 ≤ (m:ℝ)^2
    rw [sq,sq,← he]
    have hh := Finset.sum_le_sum (s:=A) fun i _ =>
      Finset.sum_le_sum (s:=A) fun j _ => (abs_le.mp (gram_abs x y h i j)).2
    simpa [hA,pow_two] using hh
  have hdet : (X*ax+Y*ay)^2 + (X*ay-Y*ax)^2 = s^2*(ax^2+ay^2) := by
    change _ = _ * _
    rw [hs2]
    dsimp [X,Y]
    ring
  have hdot : -((m:ℝ)*s) ≤ X*ax+Y*ay := (abs_le_of_sq_le_sq'
      (by nlinarith only [hdet,sq_nonneg (X*ay-Y*ax),
                  mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hnorm)] :
        (X*ax+Y*ay)^2 ≤ ((m:ℝ)*s)^2) (mul_nonneg (Nat.cast_nonneg _) hs)).1
  have hx : (∑ i ∈ Aᶜ, x i) = X-ax := by
    have := Finset.sum_add_sum_compl A x
    dsimp [X,ax]; linarith
  have hy : (∑ i ∈ Aᶜ, y i) = Y-ay := by
    have := Finset.sum_add_sum_compl A y
    dsimp [Y,ay]; linarith
  have hc : Aᶜ.card=m+1 := by
    have hn : A.card + Aᶜ.card = 2*m+1 := by simp
    omega
  have e (U V : Finset (Fin (2*m+1))) :
      (∑ i ∈ U, ∑ j ∈ V, (1+gram x y i j)/2) =
      ((U.card:ℝ)*V.card + (∑ i ∈ U,x i)*(∑ j ∈ V,x j)
        + (∑ i ∈ U,y i)*(∑ j ∈ V,y j))/2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul,he]
    ring
  rw [e,e,hA,hc,hx,hy]
  push_cast
  nlinarith only [hnorm,hdot]

private theorem small_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have hh (i : Fin n) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [hh, Finset.sum_add_distrib]
  ring

private theorem log_thirty : (27/8:ℝ) ≤ Real.log 30 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<15/16)
  norm_num only [inv_div,one_div] at h
  have h30 : Real.log 30 = 5*Real.log 2 + Real.log (15/16) := by
    calc
      _ = Real.log ((2:ℝ)^5*(15/16)) := by norm_num
      _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  linarith only [h30,h,Real.log_two_gt_d9]

private theorem small_entropy_scalar {d h : ℝ} (hd : -1 ≤ d) (ht : (1+d)/2 ≤ 1/30)
    (hh : 0 ≤ h) (hh1 : h<1) :
    2*(27/8)*h*((1+d)/2) ≤ FrameDeletion.correction h d := by
  have hpos : 0 ≤ (1+d)/2 := by linarith only [hd]
  by_cases he : (1+d)/2=0
  · have hd' : d= -1 := by linarith only [he]
    subst d
    norm_num [FrameDeletion.correction,Real.zero_rpow (by linarith : 1-h≠0)]
  have h₀ : 0<(1+d)/2 := lt_of_le_of_ne hpos (Ne.symm he)
  have hlog := Real.log_le_log h₀ ht
  rw [show Real.log (1/30:ℝ)= -Real.log 30 by rw [one_div,Real.log_inv]] at hlog
  have hH : (27/8)*(1+d) ≤ FrameDeletion.entropy d := by
    unfold FrameDeletion.entropy
    nlinarith only [mul_nonneg (show 0 ≤ 1+d by linarith only [hd])
      (show 0 ≤ -Real.log ((1+d)/2)-27/8 by linarith only [hlog,log_thirty])]
  have hc := FrameDeletion.correction_entropy hd hh1
  nlinarith only [hc,mul_le_mul_of_nonneg_left hH hh]

/-- In the range n ≥ 9 and nh ≥ 2/3, a cross pair with squared inner
product at most 1/30 pays enough gain to rule out total mass at most 1/15. -/
theorem lower_mass_of_violation (m : ℕ) (hm : 4 ≤ m) (x y : Fin (2*m+1) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (s h : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs₂ : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 2/3 ≤ (2*(m:ℝ)+1)*h)
    (hbad : (∑ i,∑ j,FrameDeletion.correction h (gram x y i j))<1-s^2) :
    1/15<∑ i,(y i)^2 := by
  classical
  by_contra! hμ
  let T (i j : Fin (2*m+1)) := (1+gram x y i j)/2
  let G (i j : Fin (2*m+1)) := FrameDeletion.correction h (gram x y i j)
  let L : ℝ := 2*(27/8)*h
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcoef : 1+s ≤ L*(m:ℝ) := by
    have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
    dsimp [L]
    nlinarith only [hη,hs1,mul_nonneg (sub_nonneg.mpr hm') h₀]
  have small : (∑ i,(y i)^2)<1 := by linarith only [hμ]
  obtain ⟨A,hA,hopp⟩ := generic_partition m x y unit s hs hs1 hs₂ small
  have gg (i j : Fin (2*m+1)) : 0 ≤ G i j := by
    have hd := abs_le.mp (gram_abs x y unit i j)
    have hT : 0 ≤ T i j := by dsimp [T]; linarith only [hd.1]
    have hT1 : T i j ≤ 1 := by dsimp [T]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one hT hT1
      (by linarith : 1-h ≤ 1)))
  have cross (i j : Fin (2*m+1)) (hij : i≠j) (ho : x i*x j ≤ 0) : L*T i j ≤ G i j := by
    have hy : (y i)^2+(y j)^2 ≤ ∑ t,(y t)^2 := by
      calc
        _ = ∑ t∈({i,j}:Finset (Fin (2*m+1))),(y t)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => sq_nonneg _)
    have bh := cross_unit_bound (unit i) (unit j) ho (hy.trans small.le)
    exact small_entropy_scalar (abs_le.mp (gram_abs x y unit i j)).1
      (by dsimp [gram]; linarith only [bh,hy,hμ]) h₀ h₁
  have sumCross (U V : Finset (Fin (2*m+1))) (hd : ∀ i∈U,∀ j∈V,i≠j ∧ x i*x j ≤ 0) :
      L*(∑ i∈U,∑ j∈V,T i j) ≤ ∑ i∈U,∑ j∈V,G i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      cross i j (hd i hi j hj).1 (hd i hi j hj).2
  have dis (i : Fin (2*m+1)) (hi : i∈A) (j : Fin (2*m+1)) (hj : j∈Aᶜ) : i≠j :=
    fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hab := sumCross A Aᶜ (fun i hi j hj => ⟨dis i hi j hj,hopp i hi j hj⟩)
  have hba := sumCross Aᶜ A (fun i hi j hj =>
    ⟨(dis j hj i hi).symm,by rw [mul_comm]; exact hopp j hj i hi⟩)
  have hmass := mul_le_mul_of_nonneg_left (generic_cross m x y unit s hs hs₂ A hA) hL
  change L*((m:ℝ)*(1-s)) ≤ L*((∑ i∈A,∑ j∈Aᶜ,T i j)+(∑ i∈Aᶜ,∑ j∈A,T i j)) at hmass
  have self (S : Finset (Fin (2*m+1))) : 0 ≤ ∑ i∈S,∑ j∈S,G i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gg i j
  change (∑ i,∑ j,G i j)<1-s^2 at hbad
  rw [small_split A G] at hbad
  nlinarith only [hbad,hmass,hab,hba,self A,self Aᶜ,mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hs1)]

end FramePowerFive

namespace FramePowerFive

/-- Convert four lower bounds on moments per vector into precisely the
normalized energy comparison used by the rational certificate. -/
theorem correction_from_moments {n : ℕ} (a b : Fin n → ℝ)
    (unit : ∀ i,(a i)^2+(b i)^2=1) (h s2 b0 b1 b2 b3 : ℝ)
    (hn : 9 ≤ (n:ℝ)) (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 2/3 ≤ (n:ℝ)*h)
    (hs : 0 ≤ s2) (hS : (∑ i,∑ j,gram a b i j)=s2)
    (hb0 : (n:ℝ)*b0 ≤ evenMoment a b 0) (hb1 : (n:ℝ)*b1 ≤ evenMoment a b 1)
    (hb2 : (n:ℝ)*b2 ≤ evenMoment a b 2) (hb3 : (n:ℝ)*b3 ≤ evenMoment a b 3) :
    (2/3)*((693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n) ≤ ∑ i,∑ j,FrameDeletion.correction h (gram a b i j) := by
  let C := ∑ i,∑ j,FrameDeletion.correction h (gram a b i j)
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  let Q : ℝ := (693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n
  have hl := uniform_entropy_lower a b unit
  rw [hS] at hl
  have hQ : (n:ℝ)*Q ≤ E := by
    change (n:ℝ)*Q ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
    dsimp [Q]
    have pen : (n:ℝ)*((182/1000)*s2/n)=((182/1000)*s2) := by
      field_simp [show (n:ℝ)≠0 by linarith only [hn]]
    nlinarith only [hl,hb0,hb1,hb2,hb3,pen]
  have hE : h*E ≤ C := by
    simp only [C,E,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      FrameDeletion.correction_entropy (abs_le.mp (gram_abs a b unit i j)).1 h₁
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    let t := (1+gram a b i j)/2
    have hd := abs_le.mp (gram_abs a b unit i j)
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hd.1]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one ht ht1
      (by linarith : 1-h ≤ 1)))
  change (2/3)*Q ≤ C
  by_cases h : 0 ≤ Q
  · nlinarith only [mul_nonneg h (sub_nonneg.mpr hη),mul_le_mul_of_nonneg_left hQ h₀,hE]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge h)).trans hC

end FramePowerFive

namespace FrameDeletion
private theorem coordinate_rounding (k : ℕ) (d : Fin (2*k+1) → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    (1 - |∑ i, d i| ≤ ∑ i, (1 - |d i|)) ∧ (1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2)) := by
  classical
  let r (i : Fin (2*k+1)) := 1 - |d i|
  let sign (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin (2*k+1)) : ℝ := sign i
  have ha (i : Fin (2*k+1)) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin (2*k+1)) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin (2*k+1)) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin (2*k+1)) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - ((2*k+1:ℕ):ℤ) := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      push_cast
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - (2*(k:ℤ)+1)
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (lt_of_not_ge h)]; omega
    change (1:ℝ) ≤ |∑ i, (sign i : ℝ)|
    exact_mod_cast hh
  have herr := Finset.abs_sum_le_sum_abs (fun i => σ i - d i) Finset.univ
  simp only [Finset.sum_sub_distrib, he] at herr
  have htri : |∑ i, σ i| ≤ |(∑ i, σ i) - ∑ i, d i| + |∑ i, d i| := by
    calc
      _ = |((∑ i, σ i) - ∑ i, d i) + ∑ i, d i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hD : 1 - |∑ i, d i| ≤ ∑ i, r i := by linarith
  refine ⟨hD, ?_⟩
  have hterm (i : Fin (2*k+1)) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin (2*k+1)) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin (2*k+1)) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith)
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]

end FrameDeletion

namespace FrameDeletion

/-- Choose one exceptional point and realize every geometric constraint of the
rational certificate. The only external size estimates here are the two
numerical bounds on the smaller principal eigenvalue. -/
theorem principal_geometry (k : ℕ) (V : Fin (2*k+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (s μ : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs2 : s^2=dot (vectorSum V) (vectorSum V))
    (hμ : (∑ i,((V i).2)^2)=μ) (hlo : 1/15 ≤ μ) (hhi : μ ≤ 2) :
    ∃ (e : Fin (2*k+1)) (z r : ℝ),FrameUniformCertificate.Geometry s z r μ ∧
      z=|(vectorSum V).1| ∧ |(V e).1|=1-r ∧ ((V e).2)^2=r*(2-r) ∧
      ∀ i,((V i).2)^2 ≤ r*(2-r) := by
  classical
  let x (i : Fin (2*k+1)) := (V i).1
  let y (i : Fin (2*k+1)) := (V i).2
  let z := |∑ i,x i|
  let d (i : Fin (2*k+1)) := 1-|x i|
  have h (i : Fin (2*k+1)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit i
  have hx (i : Fin (2*k+1)) : |x i| ≤ 1 := abs_le_of_sq_le_sq
    (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hd (i : Fin (2*k+1)) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hd' (i : Fin (2*k+1)) : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
  obtain ⟨e,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2*k+1))) d
    Finset.univ_nonempty
  let r := d e
  have hmax' (i : Fin (2*k+1)) : d i ≤ r := hmax i (Finset.mem_univ _)
  have hy2 (i : Fin (2*k+1)) : (y i)^2=d i*(2-d i) := by
    dsimp [d]; nlinarith only [h i,sq_abs (x i)]
  have hr' : |x e|=1-r := by dsimp [r,d]; ring
  have hSq : s^2=(∑ i,x i)^2+(∑ i,y i)^2 := by
    simpa only [dot,vectorSum,x,y,pow_two] using hs2
  have hzr : z ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hSq,sq_nonneg (∑ i,y i)]) hs
  have hround := coordinate_rounding k x (fun i => by nlinarith only [h i,sq_nonneg (y i)])
  have htrace : (∑ i,(1-(x i)^2))=μ := by
    rw [← hμ]; exact Finset.sum_congr rfl fun i _ => by linarith only [h i]
  have hdelta : 1-s^2 ≤ μ := by
    linarith only [hround.2,htrace,hSq,sq_nonneg (∑ i,y i)]
  have hprod : (2-r)*(1-z) ≤ μ := by
    calc
      _ ≤ (2-r)*(∑ i,d i) := mul_le_mul_of_nonneg_left hround.1 (by linarith only [hd' e])
      _ = ∑ i,(2-r)*d i := Finset.mul_sum ..
      _ ≤ ∑ i,(y i)^2 := Finset.sum_le_sum fun i _ => by
        rw [hy2]; nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr (hmax' i))]
      _ = _ := hμ
  have hp := FrameUniformCertificate.rest_parity x hx e (by exact ⟨k,by omega⟩) (hzr.trans hs1)
  have hrest := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*k+1)))
    (fun i => 1-(x i)^2) (Finset.mem_univ e)
  have hxye : 1-(x e)^2=r*(2-r) := by rw [← hy2 e]; linarith only [h e]
  rw [htrace,hxye] at hrest
  change abs (z-abs (x e))*(2-abs (z-abs (x e))) ≤ _ at hp
  rw [hr',show z-(1-r)=z+r-1 by ring] at hp
  have hpar : r * (2-r) + abs (z+r-1) * (2-abs (z+r-1)) ≤ μ := by
    linarith only [hp,hrest]
  refine ⟨e,z,r,⟨hs,hs1,abs_nonneg _,hzr,hd e,hd' e,hlo,hhi,hdelta,hprod,hpar⟩,
    rfl,hr',hy2 e,?_⟩
  intro i
  rw [show ((V i).2)^2=(y i)^2 by rfl,hy2 i]
  exact FrameUniformCertificate.quadratic_mono (hmax' i) (hd' e)

end FrameDeletion

namespace FrameDeletion

open OMA.S_arxiv_2212_04444

private theorem sum_without {n : ℕ} (f : Fin (n+1) → ℝ) (e : Fin (n+1)) :
    (∑ i : Fin n,f (e.succAbove i))=(∑ i,f i)-f e := by
  have h : (∑ i,f i)=f e+∑ i : Fin n,f (e.succAbove i) := by
    calc
      _ = ∑ z : Option (Fin n),f ((finSuccEquiv' e).symm z) :=
        ((finSuccEquiv' e).symm.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_option] <;> ring
  linarith only [h]

private theorem projection_bound (S e : ℝ × ℝ) {s z r t : ℝ} (hs : 0 ≤ s)
    (hs₂ : s^2=dot S S) (he : dot e e=1)
    (hz : z=|S.1|) (hr : |e.1|=1-r) (ht : e.2^2=t) :
    dot S e ≤ min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2)) := by
  have hdet : (dot S e)^2+(S.1*e.2-S.2*e.1)^2=dot S S*dot e e := by
    unfold dot; ring
  rw [← hs₂,he,mul_one] at hdet
  have hs' : dot S e ≤ s := (abs_le_of_sq_le_sq'
    (by nlinarith only [hdet,sq_nonneg (S.1*e.2-S.2*e.1)] : (dot S e)^2 ≤ s^2) hs).2
  apply le_min hs'
  have hy : s^2-z^2=S.2^2 := by
    rw [hz,sq_abs,hs₂]; unfold dot; ring
  rw [hy,← ht,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,← hr,hz]
  unfold dot
  have h1 := le_abs_self (S.1*e.1)
  have h2 := le_abs_self (S.2*e.2)
  rw [abs_mul] at h1 h2
  nlinarith only [h1,h2]

/-- The displacement bound from the rational boxes implies the averaged
quadratic condition, since (m-1)/(2m) ≥ 3/8 for m ≥ 4. -/
theorem transport_of_uniform_removal (k : ℕ) (hk : 3 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (e : Fin (2*(k+1)+1)) (s z r t μ u : ℝ)
    (hs : 0 ≤ s) (hs₂ : s^2=dot (vectorSum V) (vectorSum V))
    (hz : z=|(vectorSum V).1|) (hr : |(V e).1|=1-r) (ht : ((V e).2)^2=t)
    (hm : (∑ i,((V i).2)^2)=μ) (hu : u=μ-t) (hbal : z+1-r+u<2) :
    let ρ := min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2))
    u/(1+Real.sqrt (1-u)) + (1/1000000) < (3/8)*(1+s^2-2*ρ) →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (1/1000000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro ρ hbox
  let m := k+1
  let D := u/(1+Real.sqrt (1-u))
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hreg : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u := by
    rw [sum_without (fun i => ((V i).2)^2),hm,ht,hu]
  obtain ⟨π,he,hproj⟩ := exceptional_partition m V hV e u hreg (by
    rw [← hz,hr]
    linarith only [hbal])
  have hrho : dot (vectorSum V) (V e) ≤ ρ := projection_bound _ _ hs hs₂ (hV e) hz hr ht
  apply transport_average_groups k (by omega) hp hp2 X hX hbad V gram π D ρ
  · simpa only [he] using hrho
  · simpa only [m,Nat.cast_succ,D] using hproj
  · have hm4 : (4:ℝ) ≤ (k:ℝ)+1 := by
      linarith only [show (3:ℝ) ≤ k by exact_mod_cast hk]
    have hnon : 0 ≤ 1+s^2-2*ρ := by
      have hρs : ρ ≤ s := min_le_left _ _
      nlinarith only [sq_nonneg (1-s),hρs]
    have hscale := mul_le_mul_of_nonneg_left hbox.le (show 0 ≤ (k:ℝ)+1 by positivity)
    have hslack := mul_nonneg (sub_nonneg.mpr hm4) hnon
    rw [← hs₂]
    dsimp only [D]
    nlinarith only [hscale,hslack]

end FrameDeletion

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- Given the entropy estimate on principal coordinates and the checked finite
tree, transport each strict competitor through the actual deletion branch. -/
theorem transport_of_uniform_certificate (k : ℕ) (hk : 3 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) (μ : ℝ)
    (hm : (∑ i,((V i).2)^2)=μ)
    (hμhi : μ ≤ 2)
    (hη : 2/3 ≤ (2*(k:ℝ)+3)*(1-p/2))
    {certificate : Certificate} (hcheck : check rootBox certificate=true)
    (energy : ∀ (e : Fin (2*(k+1)+1)) (s r : ℝ),0 ≤ s →
      s^2=dot (vectorSum V) (vectorSum V) → |(V e).1|=1-r →
      ((V e).2)^2=r*(2-r) → (∀ i,((V i).2)^2 ≤ r*(2-r)) →
      realLowerEnergy s r r μ μ ≤
        ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))) :
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y + (1/1000000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  let m := k+1
  let S := vectorSum V
  let s := Real.sqrt (dot S S)
  let h := 1-p/2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=dot S S := Real.sq_sqrt (by
    change 0 ≤ S.1*S.1+S.2*S.2
    nlinarith only [sq_nonneg S.1,sq_nonneg S.2])
  have hstrict := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram
  have hS : dot S S<1 := hstrict.2.2
  have hs1 : s ≤ 1 := by nlinarith only [hS,hs2]
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hunit (i : Fin (2*m+1)) : ((V i).1)^2+((V i).2)^2=1 := by
    simpa only [dot,pow_two] using hV i
  have hs' : s^2=(∑ i,(V i).1)^2+(∑ i,(V i).2)^2 := by
    simpa only [S,dot,vectorSum,pow_two] using hs2
  have hη' : 2/3 ≤ (2*(m:ℝ)+1)*h := by
    dsimp [m,h]; push_cast; linarith only [hη]
  have hlo := FramePowerFive.lower_mass_of_violation m (by dsimp [m]; omega)
    (fun i => (V i).1) (fun i => (V i).2) hunit s h hs hs1 hs'
    (by dsimp [h]; linarith) (by dsimp [h]; linarith) hη' (by
      change (∑ i,∑ j,correction (1-p/2) (dot (V i) (V j)))<1-s^2
      rw [hs2]; exact hstrict.2.1)
  rw [hm] at hlo
  obtain ⟨e,z,r,hgeom,hz,hr,ht,hmax⟩ :=
    principal_geometry (k+1) V hV s μ hs hs1 hs2 hm hlo.le hμhi
  rcases verified_geometry hgeom hcheck with hpass|hremove
  · have he := (hpass.trans (energy e s r hs hs2 hr ht hmax)).trans_lt hstrict.2.1
    rw [hs2] at he
    exact (lt_irrefl _ he).elim
  · obtain ⟨_,_,hbal,hbox⟩ := hremove
    apply transport_of_uniform_removal k hk hp hp2 X hX hbad V gram e s z r (r*(2-r))
      (μ) (μ-r*(2-r)) hs hs2 hz hr ht hm rfl hbal
    exact hbox

end FrameDeletion

end


section

open scoped BigOperators

namespace FramePowerFive

/-- A unit rotation simultaneously diagonalizes a planar symmetric matrix and
places the greater diagonal coefficient on the first axis. -/
private theorem principal_pair (A B : ℝ) :
    ∃ c t : ℝ, c^2+t^2=1 ∧ (c^2-t^2)*B-2*c*t*A=0 ∧
      0 ≤ (c^2-t^2)*A+2*c*t*B := by
  by_cases hb : B=0
  · subst B
    by_cases ha : 0 ≤ A
    · exact ⟨1,0,by norm_num,by ring,by simpa using ha⟩
    · exact ⟨0,1,by norm_num,by ring,by simpa using (le_of_not_ge ha)⟩
  let R := Real.sqrt (A^2+B^2)
  let u := R+A
  let W := Real.sqrt (u^2+B^2)
  have hr : R^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hb2 : 0 < B^2 := sq_pos_of_ne_zero hb
  have hu : 0 ≤ u := by
    have hr' : -A ≤ R := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg B])
    dsimp [u]; linarith only [hr']
  have hw : 0 < W := Real.sqrt_pos.2 (by linarith only [sq_nonneg u,hb2])
  have hw2 : W^2=u^2+B^2 := Real.sq_sqrt (by positivity)
  have hsub : u^2-B^2=2*A*u := by dsimp [u]; nlinarith only [hr]
  refine ⟨u/W,B/W,?_,?_,?_⟩
  · field_simp [hw.ne']; nlinarith only [hw2]
  · have hh : (u^2-B^2)*B-2*u*B*A=0 := by rw [hsub]; ring
    field_simp [hw.ne']; nlinarith only [hh]
  · have hh : 0 ≤ (u^2-B^2)*A+2*u*B*B := by
      rw [hsub]
      nlinarith only [mul_nonneg hu (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    calc
      0 ≤ ((u^2-B^2)*A+2*u*B*B)/W^2 := div_nonneg hh (sq_nonneg _)
      _ = _ := by field_simp [hw.ne']

theorem exists_principal_coordinates {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i, (a i)^2+(b i)^2=1) :
    ∃ x y : Fin n → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
      (∀ i j, gram x y i j=gram a b i j) ∧
      (∑ i, x i*y i)=0 ∧ (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := by
  let A := (∑ i, (a i)^2) - ∑ i, (b i)^2
  let B := 2*∑ i, a i*b i
  obtain ⟨c,t,hct,hcross,hdiag⟩ := principal_pair A B
  let x (i : Fin n) := c*a i+t*b i
  let y (i : Fin n) := c*b i-t*a i
  have hg (i j : Fin n) : gram x y i j=gram a b i j := by
    calc
      _ = (c^2+t^2)*gram a b i j := by dsimp [gram,x,y]; ring
      _ = _ := by rw [hct,one_mul]
  refine ⟨x,y,?_,hg,?_,?_⟩
  · intro i
    simpa only [gram, ← sq] using (hg i i).trans (by simpa only [gram, ← sq] using h i)
  · have refl (i : Fin n) : 2*(x i*y i) =
        (2*(c^2-t^2))*(a i*b i) - (2*c*t)*((a i)^2-(b i)^2) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hcross
    nlinarith only [he,hcross]
  · have refl (i : Fin n) : (x i)^2-(y i)^2 =
        (c^2-t^2)*((a i)^2-(b i)^2) + (4*c*t)*(a i*b i) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hdiag
    nlinarith only [he,hdiag]

end FramePowerFive

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- Uniform transport by deletion with a distributed gain for all odd n ≥ 9. -/
theorem average_of_checked (certificate : Certificate) (checked : check rootBox certificate=true) :
    ∀ k : ℕ, 3 ≤ k → ∀ p : ℝ, 0 < p → p ≤ 2 - (4/3)/(2*(k:ℝ)+3) →
    (∃ X : Configuration (2*(k+1)+1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes (k+1))) →
    ∃ Y : Configuration (2*k+1), UnitConfiguration Y ∧
      framePotential p Y + (1/1000000)/((k:ℝ)+1) < framePotential p (repeatedAxes k) := by
  intro k hk p hp hceiling hbad
  obtain ⟨X,hX,hbad⟩ := hbad
  let m := k+1
  let n := 2*m+1
  let N := (n:ℝ)
  let h := 1-p/2
  have hN : 9 ≤ N := by
    change (9:ℝ) ≤ ((2*(k+1)+1:ℕ):ℝ)
    exact_mod_cast (show 9 ≤ 2*(k+1)+1 by omega)
  have hN₀ : 0<N := by linarith
  have hNc : N=2*(k:ℝ)+3 := by dsimp [N,n,m]; push_cast; ring
  have hsel : (4/3)/N≤2-p := by rw [hNc]; linarith only [hceiling]
  have hmult := (div_le_iff₀ hN₀).mp hsel
  have hη : (2/3:ℝ) ≤ N*h := by dsimp [h]; nlinarith only [hmult]
  have hp2 : p ≤ 2 := by
    have x : 0<(4/3:ℝ)/N := by positivity
    linarith only [x,hsel]
  have hh₀ : 0 ≤ h := by dsimp [h]; linarith
  have hh₁ : h<1 := by dsimp [h]; linarith
  let a (i : Fin n) := (doubled X i).1
  let b (i : Fin n) := (doubled X i).2
  have unit₀ (i : Fin n) : (a i)^2+(b i)^2=1 := by
    simpa only [a,b,dot,pow_two] using doubled_unit hX i
  obtain ⟨x,y,unit,hgram,hxy,hminor⟩ := FramePowerFive.exists_principal_coordinates a b unit₀
  let V (i : Fin n) := (x i,y i)
  let μ := ∑ i,(y i)^2
  let C := ∑ i,∑ j,correction h (dot (V i) (V j))
  have gram' (i j : Fin n) : dot (V i) (V j)=dot (doubled X i) (doubled X j) := hgram i j
  have hμ₀ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have htrace : (∑ i,(x i)^2)+μ=N := by
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => unit i
    simpa [μ,N,Finset.sum_add_distrib] using H
  have hμsmall : μ ≤ N/2 := by
    change μ ≤ ∑ i,(x i)^2 at hminor
    linarith only [hminor,htrace]
  have ht := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram'
  have hC : C<1 := by
    have hpos : 0 ≤ dot (vectorSum V) (vectorSum V) := by
      unfold dot
      nlinarith only [sq_nonneg (vectorSum V).1,sq_nonneg (vectorSum V).2]
    have hlt : C<1-dot (vectorSum V) (vectorSum V) := ht.2.1
    linarith only [hpos,hlt]
  have hcor : h*μ*(N-μ) ≤ C := principal_defect_correction x y unit hxy hh₀ hh₁
  have hμMax : μ ≤ 2 := (small_mass_of_violation hN hμ₀ hμsmall hη hcor hC).le
  apply transport_of_uniform_certificate k hk hp hp2 X hX hbad V gram' μ rfl hμMax
    (by simpa only [hNc,h] using hη) checked
  intro e s r hs hs₂ _ hr hmax
  let M (j : ℕ) := momentOn Finset.univ x y j/N
  have hmax' (i : Fin n) : (y i)^2 ≤ (y e)^2 := (hmax i).trans hr.symm.le
  have henergy := principal_normalized_energy x y hN unit hxy e hmax' hr.symm hμMax (s:=s)
  have hM (j : ℕ) : N*M j ≤ FramePowerFive.evenMoment x y j := by
    calc
      _ = momentOn Finset.univ x y j := by dsimp [M]; field_simp [hN₀.ne']
      _ ≤ FramePowerFive.evenMoment x y j := le_rfl
  have hsum : (∑ i,∑ j, FramePowerFive.gram x y i j)=s^2 :=
    (sum_norm_gram V).symm.trans hs₂.symm
  exact henergy.trans (FramePowerFive.correction_from_moments x y unit h (s^2)
    (M 0) (M 1) (M 2) (M 3) hN hh₀ hh₁ hη (sq_nonneg _) hsum
    (hM 0) (hM 1) (hM 2) (hM 3))

end FrameDeletion

end


section

namespace FrameUniformCertificate

def subtree000 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree000_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 6143 / 8192⟩ subtree000 = true := by
  decide +kernel

def subtree001 : Certificate :=
  (.splitR (3324 / 8192)
  .energy
  (.splitZ (2049 / 8192)
  (.splitM (8083 / 8192)
  .removal
  (.splitM (10263 / 8192)
  (.splitR (5776 / 8192)
  (.splitR (4550 / 8192)
  (.splitS (1419 / 8192)
  .energy
  (.splitZ (1656 / 8192)
  .energy
  (.splitS (1742 / 8192)
  .energy
  (.splitR (4130 / 8192)
  .energy
  (.splitR (4430 / 8192)
  .energy
  .energy)))))
  (.splitS (1270 / 8192)
  .removal
  (.splitM (9476 / 8192)
  .removal
  (.splitS (1800 / 8192)
  (.splitM (9770 / 8192)
  .removal
  .energy)
  .energy))))
  .removal)
  .energy))
  .empty))

set_option maxHeartbeats 2000000 in
theorem subtree001_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ subtree001 = true := by
  decide +kernel

def subtree002 : Certificate :=
  (.splitR (2315 / 8192)
  .energy
  (.splitZ (2038 / 8192)
  .energy
  (.splitZ (3073 / 8192)
  (.splitM (9231 / 8192)
  (.splitM (7679 / 8192)
  .empty
  (.splitS (2560 / 8192)
  (.splitS (2264 / 8192)
  .energy
  (.splitR (3767 / 8192)
  .energy
  (.splitR (3931 / 8192)
  .energy
  .energy)))
  (.splitR (3026 / 8192)
  .energy
  (.splitM (8522 / 8192)
  (.splitZ (2551 / 8192)
  .energy
  (.splitS (2816 / 8192)
  (.splitR (3655 / 8192)
  .energy
  (.splitR (3875 / 8192)
  .energy
  .removal))
  (.splitR (3437 / 8192)
  .energy
  (.splitM (8249 / 8192)
  (.splitR (3647 / 8192)
  .energy
  (.splitZ (2845 / 8192)
  (.splitR (3969 / 8192)
  .energy
  .empty)
  .removal))
  .energy))))
  .energy))))
  .energy)
  .empty)))

set_option maxHeartbeats 2000000 in
theorem subtree002_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 10810 / 8192⟩ subtree002 = true := by
  decide +kernel

def subtree003 : Certificate :=
  .removal

set_option maxHeartbeats 2000000 in
theorem subtree003_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 7951 / 8192⟩ subtree003 = true := by
  decide +kernel

def subtree004 : Certificate :=
  (.splitR (5230 / 8192)
  (.splitZ (1447 / 8192)
  .energy
  (.splitZ (3024 / 8192)
  (.splitM (8771 / 8192)
  (.splitS (2431 / 8192)
  .removal
  (.splitS (2751 / 8192)
  (.splitR (4374 / 8192)
  (.splitZ (2452 / 8192)
  .energy
  .removal)
  .removal)
  (.splitR (4689 / 8192)
  (.splitZ (2254 / 8192)
  .energy
  (.splitM (8476 / 8192)
  (.splitR (4360 / 8192)
  (.splitS (2873 / 8192)
  .removal
  (.splitZ (2639 / 8192)
  .energy
  .removal))
  .removal)
  .energy))
  .removal)))
  (.splitS (2615 / 8192)
  (.splitM (9178 / 8192)
  (.splitR (4791 / 8192)
  (.splitS (2441 / 8192)
  (.splitZ (2222 / 8192)
  (.splitR (4414 / 8192)
  .energy
  (.splitZ (1979 / 8192)
  .energy
  .removal))
  .removal)
  .energy)
  .removal)
  .energy)
  .energy))
  .removal))
  (.splitS (2557 / 8192)
  .removal
  (.splitM (9116 / 8192)
  .removal
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree004_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 6365 / 8192, 7951 / 8192, 9592 / 8192⟩ subtree004 = true := by
  decide +kernel

def subtree005 : Certificate :=
  .removal

set_option maxHeartbeats 2000000 in
theorem subtree005_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 6365 / 8192, 8192 / 8192, 7951 / 8192, 9592 / 8192⟩ subtree005 = true := by
  decide +kernel

def subtree006 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree006_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 9592 / 8192, 10810 / 8192⟩ subtree006 = true := by
  decide +kernel

def subtree007 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree007_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 2637 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ subtree007 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree008 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree008_valid : check ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 0 / 8192, 1426 / 8192, 6143 / 8192, 8936 / 8192⟩ subtree008 = true := by
  decide +kernel

def subtree009 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree009_valid : check ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 2560 / 8192, 6143 / 8192, 8078 / 8192⟩ subtree009 = true := by
  decide +kernel

def subtree010 : Certificate :=
  (.splitM (6911 / 8192)
  .empty
  (.splitZ (3585 / 8192)
  (.splitR (3328 / 8192)
  (.splitS (3301 / 8192)
  .energy
  (.splitZ (3438 / 8192)
  .energy
  (.splitR (3210 / 8192)
  .energy
  .energy)))
  (.splitM (7494 / 8192)
  (.splitZ (3359 / 8192)
  (.splitZ (3195 / 8192)
  .empty
  (.splitR (3681 / 8192)
  .empty
  .removal))
  .removal)
  (.splitZ (3111 / 8192)
  (.splitR (3676 / 8192)
  .energy
  (.splitR (3876 / 8192)
  .energy
  (.splitS (3312 / 8192)
  (.splitZ (2874 / 8192)
  .empty
  .removal)
  .energy)))
  (.splitS (3328 / 8192)
  (.splitR (3592 / 8192)
  (.splitZ (3216 / 8192)
  .energy
  .removal)
  .removal)
  (.splitM (7754 / 8192)
  (.splitR (3844 / 8192)
  (.splitS (3495 / 8192)
  (.splitZ (3323 / 8192)
  (.splitR (3586 / 8192)
  .energy
  .removal)
  .removal)
  .energy)
  .removal)
  .energy)))))
  .empty))

set_option maxHeartbeats 2000000 in
theorem subtree010_valid : check ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 2560 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ subtree010 = true := by
  decide +kernel

def subtree011 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree011_valid : check ⟨3584 / 8192, 4096 / 8192, 2637 / 8192, 3186 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ subtree011 = true := by
  decide +kernel

def subtree012 : Certificate :=
  (.splitS (3842 / 8192)
  .energy
  (.splitS (3969 / 8192)
  .energy
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree012_valid : check ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 1426 / 8192, 2761 / 8192, 6143 / 8192, 8078 / 8192⟩ subtree012 = true := by
  decide +kernel

def subtree013 : Certificate :=
  (.splitR (3428 / 8192)
  (.splitZ (3696 / 8192)
  .empty
  (.splitS (3768 / 8192)
  .removal
  (.splitM (6477 / 8192)
  .empty
  (.splitS (3932 / 8192)
  (.splitR (3145 / 8192)
  (.splitS (3850 / 8192)
  .energy
  .energy)
  .removal)
  (.splitM (6875 / 8192)
  (.splitZ (3855 / 8192)
  .energy
  (.splitR (3062 / 8192)
  (.splitS (4014 / 8192)
  .energy
  .energy)
  .removal))
  .energy)))))
  (.splitR (3762 / 8192)
  (.splitZ (3577 / 8192)
  .empty
  (.splitS (3943 / 8192)
  .removal
  (.splitZ (3740 / 8192)
  .removal
  .removal)))
  (.splitS (3965 / 8192)
  .removal
  .removal)))

set_option maxHeartbeats 2000000 in
theorem subtree013_valid : check ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 6143 / 8192, 7110 / 8192⟩ subtree013 = true := by
  decide +kernel

def subtree014 : Certificate :=
  (.splitM (7508 / 8192)
  (.splitS (3840 / 8192)
  (.splitR (3428 / 8192)
  (.splitS (3737 / 8192)
  (.splitR (3151 / 8192)
  .energy
  (.splitZ (3596 / 8192)
  .energy
  .removal))
  .energy)
  (.splitZ (3599 / 8192)
  (.splitR (3868 / 8192)
  (.splitR (3584 / 8192)
  .energy
  (.splitZ (3411 / 8192)
  (.splitS (3703 / 8192)
  .removal
  .energy)
  .removal))
  .removal)
  .removal))
  (.splitR (3782 / 8192)
  .energy
  (.splitS (3934 / 8192)
  (.splitM (7309 / 8192)
  .removal
  .energy)
  .energy)))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree014_valid : check ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 7110 / 8192, 8078 / 8192⟩ subtree014 = true := by
  decide +kernel

def subtree015 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree015_valid : check ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 8078 / 8192, 8936 / 8192⟩ subtree015 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree016 : Certificate :=
  .removal

set_option maxHeartbeats 2000000 in
theorem subtree016_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 6985 / 8192⟩ subtree016 = true := by
  decide +kernel

def subtree017 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitZ (1339 / 8192)
  .energy
  (.splitM (7960 / 8192)
  (.splitS (3584 / 8192)
  (.splitR (4371 / 8192)
  (.splitS (3385 / 8192)
  .removal
  (.splitM (7860 / 8192)
  .removal
  .energy))
  .removal)
  (.splitS (3840 / 8192)
  (.splitR (4441 / 8192)
  (.splitM (7629 / 8192)
  .removal
  .energy)
  .removal)
  (.splitR (4656 / 8192)
  (.splitM (7438 / 8192)
  .removal
  .energy)
  .removal)))
  (.splitR (5120 / 8192)
  (.splitS (3468 / 8192)
  (.splitM (8324 / 8192)
  (.splitS (3270 / 8192)
  (.splitR (4314 / 8192)
  (.splitZ (2851 / 8192)
  .energy
  .removal)
  .removal)
  (.splitR (4573 / 8192)
  .energy
  .removal))
  .energy)
  .energy)
  (.splitS (3709 / 8192)
  (.splitS (3324 / 8192)
  .removal
  (.splitM (8448 / 8192)
  .removal
  .energy))
  .energy))))
  (.splitS (3799 / 8192)
  .removal
  .removal))

set_option maxHeartbeats 2000000 in
theorem subtree017_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6985 / 8192, 8936 / 8192⟩ subtree017 = true := by
  decide +kernel

def subtree018 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree018_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 8936 / 8192, 10810 / 8192⟩ subtree018 = true := by
  decide +kernel

def subtree019 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree019_valid : check ⟨0 / 8192, 4096 / 8192, 4097 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ subtree019 = true := by
  decide +kernel

def subtree020 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree020_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 3583 / 8192⟩ subtree020 = true := by
  decide +kernel

def subtree021 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree021_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 3432 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ subtree021 = true := by
  decide +kernel

def subtree022 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree022_valid : check ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 4991 / 8192⟩ subtree022 = true := by
  decide +kernel

def subtree023 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree023_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 5599 / 8192⟩ subtree023 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree024 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree024_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 1715 / 8192, 5599 / 8192, 7700 / 8192⟩ subtree024 = true := by
  decide +kernel

def subtree025 : Certificate :=
  (.splitZ (4205 / 8192)
  .energy
  (.splitS (4284 / 8192)
  .energy
  (.splitS (4339 / 8192)
  .energy
  (.splitR (2312 / 8192)
  .energy
  (.splitM (6259 / 8192)
  (.splitS (4421 / 8192)
  .energy
  (.splitR (2605 / 8192)
  .energy
  (.splitZ (4477 / 8192)
  .energy
  .removal)))
  .energy)))))

set_option maxHeartbeats 2000000 in
theorem subtree025_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 1715 / 8192, 2905 / 8192, 5599 / 8192, 6953 / 8192⟩ subtree025 = true := by
  decide +kernel

def subtree026 : Certificate :=
  (.splitR (3519 / 8192)
  (.splitZ (4195 / 8192)
  .empty
  (.splitS (4459 / 8192)
  .removal
  (.splitR (3093 / 8192)
  (.splitZ (4402 / 8192)
  .energy
  .removal)
  .removal)))
  .removal)

set_option maxHeartbeats 2000000 in
theorem subtree026_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 5599 / 8192, 6276 / 8192⟩ subtree026 = true := by
  decide +kernel

def subtree027 : Certificate :=
  (.splitR (3500 / 8192)
  (.splitZ (3922 / 8192)
  .energy
  (.splitM (6716 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (4186 / 8192)
  (.splitR (3255 / 8192)
  (.splitR (3061 / 8192)
  .energy
  (.splitZ (4054 / 8192)
  .energy
  .removal))
  .removal)
  .removal)
  (.splitS (4473 / 8192)
  (.splitM (6412 / 8192)
  (.splitZ (4220 / 8192)
  (.splitR (3202 / 8192)
  .energy
  .removal)
  .removal)
  .energy)
  .energy))
  .energy))
  (.splitZ (4249 / 8192)
  (.splitS (4352 / 8192)
  (.splitR (3804 / 8192)
  (.splitZ (3875 / 8192)
  (.splitZ (3756 / 8192)
  .energy
  .removal)
  .removal)
  .removal)
  (.splitM (6634 / 8192)
  (.splitR (3671 / 8192)
  (.splitZ (4024 / 8192)
  .energy
  .removal)
  .removal)
  .energy))
  .removal))

set_option maxHeartbeats 2000000 in
theorem subtree027_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 6276 / 8192, 6953 / 8192⟩ subtree027 = true := by
  decide +kernel

def subtree028 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree028_valid : check ⟨4096 / 8192, 4608 / 8192, 4609 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ subtree028 = true := by
  decide +kernel

def subtree029 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree029_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 6953 / 8192, 7700 / 8192⟩ subtree029 = true := by
  decide +kernel

def subtree030 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree030_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 1237 / 8192, 4991 / 8192, 7700 / 8192⟩ subtree030 = true := by
  decide +kernel

def subtree031 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree031_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 3972 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ subtree031 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree032 : Certificate :=
  (.splitZ (4643 / 8192)
  .energy
  (.splitM (5900 / 8192)
  (.splitS (4864 / 8192)
  (.splitR (2215 / 8192)
  .energy
  (.splitS (4755 / 8192)
  .energy
  (.splitS (4809 / 8192)
  .energy
  .energy)))
  (.splitR (1945 / 8192)
  .energy
  (.splitM (5502 / 8192)
  (.splitZ (4921 / 8192)
  .energy
  (.splitR (2443 / 8192)
  (.splitS (5052 / 8192)
  .energy
  .energy)
  .removal))
  .energy)))
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree032_valid : check ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 1237 / 8192, 2666 / 8192, 4991 / 8192, 6380 / 8192⟩ subtree032 = true := by
  decide +kernel

def subtree033 : Certificate :=
  (.splitM (5685 / 8192)
  (.splitR (3310 / 8192)
  (.splitZ (4629 / 8192)
  .empty
  (.splitS (4887 / 8192)
  .removal
  (.splitR (2990 / 8192)
  (.splitZ (4857 / 8192)
  (.splitS (4985 / 8192)
  .removal
  .energy)
  .removal)
  .removal)))
  .removal)
  (.splitR (3381 / 8192)
  (.splitM (6068 / 8192)
  (.splitS (4918 / 8192)
  (.splitZ (4382 / 8192)
  .energy
  (.splitZ (4751 / 8192)
  (.splitR (3160 / 8192)
  (.splitZ (4494 / 8192)
  .energy
  (.splitS (4702 / 8192)
  .removal
  (.splitR (2967 / 8192)
  (.splitS (4792 / 8192)
  (.splitZ (4622 / 8192)
  .energy
  .removal)
  .energy)
  .removal)))
  .removal)
  .removal))
  .energy)
  .energy)
  (.splitS (4864 / 8192)
  (.splitR (3591 / 8192)
  (.splitM (6139 / 8192)
  .removal
  .energy)
  .removal)
  (.splitR (3731 / 8192)
  (.splitM (5984 / 8192)
  .removal
  .energy)
  .removal))))

set_option maxHeartbeats 2000000 in
theorem subtree033_valid : check ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 2666 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ subtree033 = true := by
  decide +kernel

def subtree034 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree034_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 6380 / 8192, 7700 / 8192⟩ subtree034 = true := by
  decide +kernel

def subtree035 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree035_valid : check ⟨4096 / 8192, 5120 / 8192, 5121 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ subtree035 = true := by
  decide +kernel

def subtree036 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree036_valid : check ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 4441 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ subtree036 = true := by
  decide +kernel

def subtree037 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree037_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 4319 / 8192⟩ subtree037 = true := by
  decide +kernel

def subtree038 : Certificate :=
  (.splitS (5376 / 8192)
  (.splitS (5248 / 8192)
  .energy
  .energy)
  (.splitR (1568 / 8192)
  .energy
  (.splitZ (5505 / 8192)
  .energy
  (.splitS (5605 / 8192)
  .energy
  .energy))))

set_option maxHeartbeats 2000000 in
theorem subtree038_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 0 / 8192, 2048 / 8192, 4319 / 8192, 5699 / 8192⟩ subtree038 = true := by
  decide +kernel

def subtree039 : Certificate :=
  (.splitZ (4921 / 8192)
  .energy
  (.splitM (5009 / 8192)
  (.splitZ (5109 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitR (2423 / 8192)
  (.splitS (5252 / 8192)
  .empty
  (.splitS (5323 / 8192)
  .energy
  .energy))
  .removal)
  (.splitR (2766 / 8192)
  (.splitZ (5274 / 8192)
  .energy
  (.splitR (2537 / 8192)
  (.splitM (4774 / 8192)
  (.splitZ (5496 / 8192)
  (.splitS (5537 / 8192)
  (.splitR (2231 / 8192)
  .energy
  .removal)
  .energy)
  .removal)
  .energy)
  .removal))
  .removal)))
  (.splitS (5367 / 8192)
  (.splitM (5311 / 8192)
  (.splitZ (5317 / 8192)
  (.splitR (2757 / 8192)
  (.splitS (5255 / 8192)
  (.splitR (2322 / 8192)
  .energy
  (.splitZ (5081 / 8192)
  .energy
  .removal))
  .energy)
  .removal)
  .removal)
  .energy)
  .energy)))

set_option maxHeartbeats 2000000 in
theorem subtree039_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 2048 / 8192, 3072 / 8192, 4319 / 8192, 5699 / 8192⟩ subtree039 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree040 : Certificate :=
  (.splitR (3556 / 8192)
  (.splitS (5414 / 8192)
  (.splitM (5409 / 8192)
  .removal
  (.splitS (5214 / 8192)
  .removal
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree040_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 3072 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ subtree040 = true := by
  decide +kernel

def subtree041 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree041_valid : check ⟨5120 / 8192, 5632 / 8192, 5633 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ subtree041 = true := by
  decide +kernel

def subtree042 : Certificate :=
  (.splitR (2854 / 8192)
  (.splitZ (5422 / 8192)
  .energy
  (.splitM (4575 / 8192)
  (.splitS (5888 / 8192)
  (.splitS (5760 / 8192)
  (.splitR (1918 / 8192)
  .energy
  (.splitR (2305 / 8192)
  (.splitZ (5659 / 8192)
  .energy
  .removal)
  .removal))
  (.splitR (1831 / 8192)
  .energy
  (.splitM (4279 / 8192)
  (.splitR (2286 / 8192)
  (.splitZ (5765 / 8192)
  .energy
  .removal)
  .removal)
  .energy)))
  (.splitR (1251 / 8192)
  .energy
  (.splitR (2362 / 8192)
  (.splitM (4028 / 8192)
  (.splitZ (5853 / 8192)
  .energy
  (.splitZ (5999 / 8192)
  (.splitR (1853 / 8192)
  .energy
  (.splitS (6045 / 8192)
  .removal
  .energy))
  (.splitR (1799 / 8192)
  (.splitS (6105 / 8192)
  .energy
  .energy)
  .removal)))
  .energy)
  .energy)))
  .energy))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree042_valid : check ⟨5632 / 8192, 6144 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ subtree042 = true := by
  decide +kernel

def subtree043 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree043_valid : check ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 5699 / 8192, 7700 / 8192⟩ subtree043 = true := by
  decide +kernel

def subtree044 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree044_valid : check ⟨4096 / 8192, 6144 / 8192, 6145 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ subtree044 = true := by
  decide +kernel

def subtree045 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitS (5021 / 8192)
  (.splitS (4558 / 8192)
  (.splitS (4327 / 8192)
  (.splitM (7290 / 8192)
  .removal
  (.splitR (5120 / 8192)
  .energy
  .removal))
  (.splitM (7133 / 8192)
  .removal
  (.splitR (5120 / 8192)
  .energy
  .removal)))
  (.splitM (6650 / 8192)
  .removal
  (.splitR (4886 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitS (5120 / 8192)
  .energy
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree045_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 3583 / 8192, 7700 / 8192⟩ subtree045 = true := by
  decide +kernel

def subtree046 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree046_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 7700 / 8192, 10810 / 8192⟩ subtree046 = true := by
  decide +kernel

def subtree047 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree047_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 5823 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩ subtree047 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree048 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree048_valid : check ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 1919 / 8192⟩ subtree048 = true := by
  decide +kernel

def subtree049 : Certificate :=
  (.splitM (2783 / 8192)
  .empty
  (.splitZ (6657 / 8192)
  (.splitS (6400 / 8192)
  (.splitR (1061 / 8192)
  .energy
  (.splitR (2025 / 8192)
  (.splitM (3549 / 8192)
  (.splitS (6272 / 8192)
  (.splitR (1658 / 8192)
  .energy
  (.splitZ (6179 / 8192)
  .energy
  .removal))
  (.splitR (1556 / 8192)
  .energy
  (.splitZ (6289 / 8192)
  .energy
  .removal)))
  .energy)
  .energy))
  (.splitR (1738 / 8192)
  (.splitM (3108 / 8192)
  (.splitS (6528 / 8192)
  (.splitS (6464 / 8192)
  .energy
  .energy)
  (.splitS (6592 / 8192)
  .energy
  .energy))
  .energy)
  .energy))
  .empty))

set_option maxHeartbeats 2000000 in
theorem subtree049_valid : check ⟨6144 / 8192, 6656 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ subtree049 = true := by
  decide +kernel

def subtree050 : Certificate :=
  (.splitS (6912 / 8192)
  (.splitR (1466 / 8192)
  (.splitM (2670 / 8192)
  (.splitZ (6752 / 8192)
  .energy
  (.splitS (6844 / 8192)
  .energy
  .energy))
  .energy)
  .energy)
  (.splitR (1207 / 8192)
  (.splitM (2236 / 8192)
  (.splitZ (7015 / 8192)
  .energy
  (.splitS (7111 / 8192)
  .energy
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree050_valid : check ⟨6656 / 8192, 7168 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ subtree050 = true := by
  decide +kernel

def subtree051 : Certificate :=
  .empty

set_option maxHeartbeats 2000000 in
theorem subtree051_valid : check ⟨6144 / 8192, 7168 / 8192, 7169 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ subtree051 = true := by
  decide +kernel

def subtree052 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree052_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 7253 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ subtree052 = true := by
  decide +kernel

def subtree053 : Certificate :=
  (.splitM (991 / 8192)
  .empty
  (.splitZ (7648 / 8192)
  (.splitS (7340 / 8192)
  .energy
  (.splitM (1485 / 8192)
  (.splitZ (7407 / 8192)
  .energy
  (.splitS (7477 / 8192)
  .energy
  (.splitR (642 / 8192)
  (.splitS (7597 / 8192)
  (.splitS (7537 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  .energy))
  .energy))

set_option maxHeartbeats 2000000 in
theorem subtree053_valid : check ⟨7168 / 8192, 7680 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ subtree053 = true := by
  decide +kernel

def subtree054 : Certificate :=
  (.splitS (7925 / 8192)
  (.splitS (7708 / 8192)
  .energy
  (.splitR (446 / 8192)
  (.splitM (868 / 8192)
  (.splitM (546 / 8192)
  .empty
  (.splitZ (7752 / 8192)
  .energy
  (.splitZ (7905 / 8192)
  (.splitS (7790 / 8192)
  .energy
  (.splitM (727 / 8192)
  (.splitZ (7819 / 8192)
  .energy
  (.splitS (7845 / 8192)
  .energy
  (.splitS (7896 / 8192)
  (.splitS (7866 / 8192)
  .energy
  (.splitS (7883 / 8192)
  .energy
  .energy))
  .energy)))
  .energy))
  .energy)))
  .energy)
  .energy))
  .energy)

set_option maxHeartbeats 2000000 in
theorem subtree054_valid : check ⟨7680 / 8192, 8192 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ subtree054 = true := by
  decide +kernel

def subtree055 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree055_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 1823 / 8192, 3989 / 8192⟩ subtree055 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

def subtree056 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree056_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 969 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ subtree056 = true := by
  decide +kernel

def subtree057 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree057_valid : check ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 3989 / 8192, 10810 / 8192⟩ subtree057 = true := by
  decide +kernel

def subtree058 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree058_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 2592 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ subtree058 = true := by
  decide +kernel

def subtree059 : Certificate :=
  .energy

set_option maxHeartbeats 2000000 in
theorem subtree059_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 10810 / 8192, 16384 / 8192⟩ subtree059 = true := by
  decide +kernel

end FrameUniformCertificate

namespace FrameUniformCertificate

deriving instance DecidableEq for Box

private theorem checked_at {actual documented : Box} {certificate : Certificate}
    (h : check documented certificate = true) (e : actual = documented) :
    check actual certificate = true := by
  cases e
  exact h

private theorem checked_splitS (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with sh := min b.sh x } left = true)
    (hr : check { b with sl := max b.sl x } right = true) :
    check b (.splitS x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitZ (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with zh := min b.zh x } left = true)
    (hr : check { b with zl := max b.zl x } right = true) :
    check b (.splitZ x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitR (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with rh := min b.rh x } left = true)
    (hr : check { b with rl := max b.rl x } right = true) :
    check b (.splitR x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitM (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with mh := min b.mh x } left = true)
    (hr : check { b with ml := max b.ml x } right = true) :
    check b (.splitM x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private def join000 : Certificate := .splitR (6365 / 8192) subtree004 subtree005

private theorem join000_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 9592 / 8192⟩ join000 = true := by
  exact checked_splitR ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 9592 / 8192⟩ (6365 / 8192) subtree004 subtree005
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 6365 / 8192, 7951 / 8192, 9592 / 8192⟩) subtree004_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 6365 / 8192, 8192 / 8192, 7951 / 8192, 9592 / 8192⟩) subtree005_valid (by decide +kernel))

private def join001 : Certificate := .splitM (9592 / 8192) join000 subtree006

private theorem join001_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 10810 / 8192⟩ join001 = true := by
  exact checked_splitM ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 10810 / 8192⟩ (9592 / 8192) join000 subtree006
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 9592 / 8192⟩) join000_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 9592 / 8192, 10810 / 8192⟩) subtree006_valid (by decide +kernel))

private def join002 : Certificate := .splitM (7951 / 8192) subtree003 join001

private theorem join002_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join002 = true := by
  exact checked_splitM ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (7951 / 8192) subtree003 join001
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 7951 / 8192⟩) subtree003_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 7951 / 8192, 10810 / 8192⟩) join001_valid (by decide +kernel))

private def join003 : Certificate := .splitR (4096 / 8192) subtree002 join002

private theorem join003_valid : check ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join003 = true := by
  exact checked_splitR ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (4096 / 8192) subtree002 join002
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 10810 / 8192⟩) subtree002_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join002_valid (by decide +kernel))

private def join004 : Certificate := .splitR (2560 / 8192) subtree009 subtree010

private theorem join004_valid : check ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ join004 = true := by
  exact checked_splitR ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ (2560 / 8192) subtree009 subtree010
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 2560 / 8192, 6143 / 8192, 8078 / 8192⟩) subtree009_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 2560 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) subtree010_valid (by decide +kernel))

private def join005 : Certificate := .splitM (7110 / 8192) subtree013 subtree014

private theorem join005_valid : check ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ join005 = true := by
  exact checked_splitM ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ (7110 / 8192) subtree013 subtree014
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 6143 / 8192, 7110 / 8192⟩) subtree013_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 7110 / 8192, 8078 / 8192⟩) subtree014_valid (by decide +kernel))

private def join006 : Certificate := .splitR (2761 / 8192) subtree012 join005

private theorem join006_valid : check ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ join006 = true := by
  exact checked_splitR ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ (2761 / 8192) subtree012 join005
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 1426 / 8192, 2761 / 8192, 6143 / 8192, 8078 / 8192⟩) subtree012_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 2761 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) join005_valid (by decide +kernel))

private def join007 : Certificate := .splitZ (3186 / 8192) subtree011 join006

private theorem join007_valid : check ⟨3584 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ join007 = true := by
  exact checked_splitZ ⟨3584 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ (3186 / 8192) subtree011 join006
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 2637 / 8192, 3186 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) subtree011_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3186 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) join006_valid (by decide +kernel))

private def join008 : Certificate := .splitS (3584 / 8192) join004 join007

private theorem join008_valid : check ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ join008 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩ (3584 / 8192) join004 join007
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) join004_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) join007_valid (by decide +kernel))

private def join009 : Certificate := .splitM (8078 / 8192) join008 subtree015

private theorem join009_valid : check ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ join009 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ (8078 / 8192) join008 subtree015
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8078 / 8192⟩) join008_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 8078 / 8192, 8936 / 8192⟩) subtree015_valid (by decide +kernel))

private def join010 : Certificate := .splitR (1426 / 8192) subtree008 join009

private theorem join010_valid : check ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ join010 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ (1426 / 8192) subtree008 join009
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 0 / 8192, 1426 / 8192, 6143 / 8192, 8936 / 8192⟩) subtree008_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 1426 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩) join009_valid (by decide +kernel))

private def join011 : Certificate := .splitZ (2637 / 8192) subtree007 join010

private theorem join011_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ join011 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩ (2637 / 8192) subtree007 join010
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 2637 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩) subtree007_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2637 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩) join010_valid (by decide +kernel))

private def join012 : Certificate := .splitM (6985 / 8192) subtree016 subtree017

private theorem join012_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩ join012 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩ (6985 / 8192) subtree016 subtree017
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 6985 / 8192⟩) subtree016_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6985 / 8192, 8936 / 8192⟩) subtree017_valid (by decide +kernel))

private def join013 : Certificate := .splitR (4096 / 8192) join011 join012

private theorem join013_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩ join013 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩ (4096 / 8192) join011 join012
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 4096 / 8192, 6143 / 8192, 8936 / 8192⟩) join011_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 4096 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩) join012_valid (by decide +kernel))

private def join014 : Certificate := .splitM (8936 / 8192) join013 subtree018

private theorem join014_valid : check ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join014 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (8936 / 8192) join013 subtree018
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 8936 / 8192⟩) join013_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 8936 / 8192, 10810 / 8192⟩) subtree018_valid (by decide +kernel))

private def join015 : Certificate := .splitS (3072 / 8192) join003 join014

private theorem join015_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join015 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (3072 / 8192) join003 join014
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join003_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join014_valid (by decide +kernel))

private def join016 : Certificate := .splitS (2048 / 8192) subtree001 join015

private theorem join016_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join016 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (2048 / 8192) subtree001 join015
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) subtree001_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join015_valid (by decide +kernel))

private def join017 : Certificate := .splitZ (4097 / 8192) join016 subtree019

private theorem join017_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ join017 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩ (4097 / 8192) join016 subtree019
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4097 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join016_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4097 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) subtree019_valid (by decide +kernel))

private def join018 : Certificate := .splitM (6143 / 8192) subtree000 join017

private theorem join018_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ join018 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ (6143 / 8192) subtree000 join017
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 6143 / 8192⟩) subtree000_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 6143 / 8192, 10810 / 8192⟩) join017_valid (by decide +kernel))

private def join019 : Certificate := .splitM (6276 / 8192) subtree026 subtree027

private theorem join019_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ join019 = true := by
  exact checked_splitM ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ (6276 / 8192) subtree026 subtree027
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 5599 / 8192, 6276 / 8192⟩) subtree026_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 6276 / 8192, 6953 / 8192⟩) subtree027_valid (by decide +kernel))

private def join020 : Certificate := .splitR (2905 / 8192) subtree025 join019

private theorem join020_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ join020 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ (2905 / 8192) subtree025 join019
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 1715 / 8192, 2905 / 8192, 5599 / 8192, 6953 / 8192⟩) subtree025_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 2905 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩) join019_valid (by decide +kernel))

private def join021 : Certificate := .splitZ (4609 / 8192) join020 subtree028

private theorem join021_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ join021 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩ (4609 / 8192) join020 subtree028
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 4609 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩) join020_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4609 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩) subtree028_valid (by decide +kernel))

private def join022 : Certificate := .splitM (6953 / 8192) join021 subtree029

private theorem join022_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩ join022 = true := by
  exact checked_splitM ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩ (6953 / 8192) join021 subtree029
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 6953 / 8192⟩) join021_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 6953 / 8192, 7700 / 8192⟩) subtree029_valid (by decide +kernel))

private def join023 : Certificate := .splitR (1715 / 8192) subtree024 join022

private theorem join023_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩ join023 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩ (1715 / 8192) subtree024 join022
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 1715 / 8192, 5599 / 8192, 7700 / 8192⟩) subtree024_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 1715 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩) join022_valid (by decide +kernel))

private def join024 : Certificate := .splitM (5599 / 8192) subtree023 join023

private theorem join024_valid : check ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ join024 = true := by
  exact checked_splitM ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ (5599 / 8192) subtree023 join023
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 5599 / 8192⟩) subtree023_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 5599 / 8192, 7700 / 8192⟩) join023_valid (by decide +kernel))

private def join025 : Certificate := .splitR (2666 / 8192) subtree032 subtree033

private theorem join025_valid : check ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ join025 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ (2666 / 8192) subtree032 subtree033
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 1237 / 8192, 2666 / 8192, 4991 / 8192, 6380 / 8192⟩) subtree032_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 2666 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩) subtree033_valid (by decide +kernel))

private def join026 : Certificate := .splitZ (3972 / 8192) subtree031 join025

private theorem join026_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ join026 = true := by
  exact checked_splitZ ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩ (3972 / 8192) subtree031 join025
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 3972 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩) subtree031_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3972 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩) join025_valid (by decide +kernel))

private def join027 : Certificate := .splitM (6380 / 8192) join026 subtree034

private theorem join027_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ join027 = true := by
  exact checked_splitM ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ (6380 / 8192) join026 subtree034
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 6380 / 8192⟩) join026_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 6380 / 8192, 7700 / 8192⟩) subtree034_valid (by decide +kernel))

private def join028 : Certificate := .splitR (1237 / 8192) subtree030 join027

private theorem join028_valid : check ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ join028 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ (1237 / 8192) subtree030 join027
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 1237 / 8192, 4991 / 8192, 7700 / 8192⟩) subtree030_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 1237 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) join027_valid (by decide +kernel))

private def join029 : Certificate := .splitS (4608 / 8192) join024 join028

private theorem join029_valid : check ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ join029 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ (4608 / 8192) join024 join028
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) join024_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) join028_valid (by decide +kernel))

private def join030 : Certificate := .splitZ (5121 / 8192) join029 subtree035

private theorem join030_valid : check ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ join030 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩ (5121 / 8192) join029 subtree035
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 5121 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) join029_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5121 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) subtree035_valid (by decide +kernel))

private def join031 : Certificate := .splitM (4991 / 8192) subtree022 join030

private theorem join031_valid : check ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ join031 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ (4991 / 8192) subtree022 join030
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 4991 / 8192⟩) subtree022_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4991 / 8192, 7700 / 8192⟩) join030_valid (by decide +kernel))

private def join032 : Certificate := .splitR (3072 / 8192) subtree039 subtree040

private theorem join032_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 2048 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ join032 = true := by
  exact checked_splitR ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 2048 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ (3072 / 8192) subtree039 subtree040
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 2048 / 8192, 3072 / 8192, 4319 / 8192, 5699 / 8192⟩) subtree039_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 3072 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩) subtree040_valid (by decide +kernel))

private def join033 : Certificate := .splitR (2048 / 8192) subtree038 join032

private theorem join033_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ join033 = true := by
  exact checked_splitR ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ (2048 / 8192) subtree038 join032
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 0 / 8192, 2048 / 8192, 4319 / 8192, 5699 / 8192⟩) subtree038_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 2048 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩) join032_valid (by decide +kernel))

private def join034 : Certificate := .splitZ (5633 / 8192) join033 subtree041

private theorem join034_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ join034 = true := by
  exact checked_splitZ ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩ (5633 / 8192) join033 subtree041
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 5633 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩) join033_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5633 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩) subtree041_valid (by decide +kernel))

private def join035 : Certificate := .splitM (4319 / 8192) subtree037 join034

private theorem join035_valid : check ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ join035 = true := by
  exact checked_splitM ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ (4319 / 8192) subtree037 join034
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 4319 / 8192⟩) subtree037_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 4319 / 8192, 5699 / 8192⟩) join034_valid (by decide +kernel))

private def join036 : Certificate := .splitS (5632 / 8192) join035 subtree042

private theorem join036_valid : check ⟨5120 / 8192, 6144 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ join036 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ (5632 / 8192) join035 subtree042
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩) join035_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩) subtree042_valid (by decide +kernel))

private def join037 : Certificate := .splitZ (4441 / 8192) subtree036 join036

private theorem join037_valid : check ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ join037 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩ (4441 / 8192) subtree036 join036
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 4441 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩) subtree036_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4441 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩) join036_valid (by decide +kernel))

private def join038 : Certificate := .splitM (5699 / 8192) join037 subtree043

private theorem join038_valid : check ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ join038 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ (5699 / 8192) join037 subtree043
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 5699 / 8192⟩) join037_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 5699 / 8192, 7700 / 8192⟩) subtree043_valid (by decide +kernel))

private def join039 : Certificate := .splitS (5120 / 8192) join031 join038

private theorem join039_valid : check ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ join039 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ (5120 / 8192) join031 join038
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) join031_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) join038_valid (by decide +kernel))

private def join040 : Certificate := .splitZ (6145 / 8192) join039 subtree044

private theorem join040_valid : check ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ join040 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ (6145 / 8192) join039 subtree044
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 6145 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) join039_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6145 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) subtree044_valid (by decide +kernel))

private def join041 : Certificate := .splitZ (3432 / 8192) subtree021 join040

private theorem join041_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ join041 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩ (3432 / 8192) subtree021 join040
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 3432 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) subtree021_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 3432 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) join040_valid (by decide +kernel))

private def join042 : Certificate := .splitR (4096 / 8192) join041 subtree045

private theorem join042_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 7700 / 8192⟩ join042 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 7700 / 8192⟩ (4096 / 8192) join041 subtree045
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 3583 / 8192, 7700 / 8192⟩) join041_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 3583 / 8192, 7700 / 8192⟩) subtree045_valid (by decide +kernel))

private def join043 : Certificate := .splitM (7700 / 8192) join042 subtree046

private theorem join043_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 10810 / 8192⟩ join043 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 10810 / 8192⟩ (7700 / 8192) join042 subtree046
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 7700 / 8192⟩) join042_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 7700 / 8192, 10810 / 8192⟩) subtree046_valid (by decide +kernel))

private def join044 : Certificate := .splitM (3583 / 8192) subtree020 join043

private theorem join044_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ join044 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ (3583 / 8192) subtree020 join043
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 3583 / 8192⟩) subtree020_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 3583 / 8192, 10810 / 8192⟩) join043_valid (by decide +kernel))

private def join045 : Certificate := .splitS (6656 / 8192) subtree049 subtree050

private theorem join045_valid : check ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ join045 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ (6656 / 8192) subtree049 subtree050
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩) subtree049_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩) subtree050_valid (by decide +kernel))

private def join046 : Certificate := .splitZ (7169 / 8192) join045 subtree051

private theorem join046_valid : check ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ join046 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩ (7169 / 8192) join045 subtree051
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 7169 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩) join045_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7169 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩) subtree051_valid (by decide +kernel))

private def join047 : Certificate := .splitM (1919 / 8192) subtree048 join046

private theorem join047_valid : check ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ join047 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ (1919 / 8192) subtree048 join046
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 1919 / 8192⟩) subtree048_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 1919 / 8192, 3989 / 8192⟩) join046_valid (by decide +kernel))

private def join048 : Certificate := .splitS (7680 / 8192) subtree053 subtree054

private theorem join048_valid : check ⟨7168 / 8192, 8192 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ join048 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ (7680 / 8192) subtree053 subtree054
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩) subtree053_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩) subtree054_valid (by decide +kernel))

private def join049 : Certificate := .splitZ (7253 / 8192) subtree052 join048

private theorem join049_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ join049 = true := by
  exact checked_splitZ ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩ (7253 / 8192) subtree052 join048
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 7253 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩) subtree052_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7253 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩) join048_valid (by decide +kernel))

private def join050 : Certificate := .splitM (1823 / 8192) join049 subtree055

private theorem join050_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 3989 / 8192⟩ join050 = true := by
  exact checked_splitM ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 3989 / 8192⟩ (1823 / 8192) join049 subtree055
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 1823 / 8192⟩) join049_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 1823 / 8192, 3989 / 8192⟩) subtree055_valid (by decide +kernel))

private def join051 : Certificate := .splitR (969 / 8192) join050 subtree056

private theorem join051_valid : check ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ join051 = true := by
  exact checked_splitR ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ (969 / 8192) join050 subtree056
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 969 / 8192, 0 / 8192, 3989 / 8192⟩) join050_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 969 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩) subtree056_valid (by decide +kernel))

private def join052 : Certificate := .splitS (7168 / 8192) join047 join051

private theorem join052_valid : check ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ join052 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩ (7168 / 8192) join047 join051
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩) join047_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩) join051_valid (by decide +kernel))

private def join053 : Certificate := .splitM (3989 / 8192) join052 subtree057

private theorem join053_valid : check ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩ join053 = true := by
  exact checked_splitM ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩ (3989 / 8192) join052 subtree057
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 3989 / 8192⟩) join052_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 3989 / 8192, 10810 / 8192⟩) subtree057_valid (by decide +kernel))

private def join054 : Certificate := .splitZ (5823 / 8192) subtree047 join053

private theorem join054_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩ join054 = true := by
  exact checked_splitZ ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩ (5823 / 8192) subtree047 join053
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 5823 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩) subtree047_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 5823 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩) join053_valid (by decide +kernel))

private def join055 : Certificate := .splitR (2592 / 8192) join054 subtree058

private theorem join055_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ join055 = true := by
  exact checked_splitR ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ (2592 / 8192) join054 subtree058
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 2592 / 8192, 0 / 8192, 10810 / 8192⟩) join054_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 2592 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) subtree058_valid (by decide +kernel))

private def join056 : Certificate := .splitS (6144 / 8192) join044 join055

private theorem join056_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ join056 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ (6144 / 8192) join044 join055
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) join044_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) join055_valid (by decide +kernel))

private def join057 : Certificate := .splitS (4096 / 8192) join018 join056

private theorem join057_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ join057 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩ (4096 / 8192) join018 join056
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) join018_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) join056_valid (by decide +kernel))

private def join058 : Certificate := .splitM (10810 / 8192) join057 subtree059

private theorem join058_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ join058 = true := by
  exact checked_splitM ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ (10810 / 8192) join057 subtree059
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 10810 / 8192⟩) join057_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 10810 / 8192, 16384 / 8192⟩) subtree059_valid (by decide +kernel))

def uniformCertificate : Certificate := join058

theorem uniform_certificate_valid : check rootBox uniformCertificate = true := by
  exact checked_at join058_valid (by decide +kernel)


end FrameUniformCertificate

end


section

namespace FrameTransition
open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

end FrameTransition

end

open OMA.S_arxiv_2212_04444
open scoped Topology

namespace FrameTransition

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- Decreasing the exponent by d increases each summand by at most d,
provided that the smaller exponent is at least one. -/
private theorem summand_shift {a p d : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 1 ≤ p-d) (hd : 0 ≤ d) : a ^ (p-d) ≤ a ^ p + d := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : p-d ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    linarith
  have ha' : a ^ (p-d) ≤ a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' ha ha1 (by norm_num : (0:ℝ) ≤ 1) hp
  have hlog : a * (-Real.log a) ≤ 1 := by
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at e
    have he := mul_le_mul_of_nonneg_left e ha
    rw [mul_sub,mul_inv_cancel₀ h.ne'] at he
    linarith
  have hprod : a ^ (p-d) * (-Real.log a) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha' (neg_nonneg.mpr (Real.log_nonpos ha ha1))).trans hlog
  have hgain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log a*d))
    (Real.rpow_nonneg ha (p-d))
  have he : a ^ (p-d) * Real.exp (Real.log a*d) = a ^ p := by
    rw [Real.rpow_def_of_pos h,Real.rpow_def_of_pos h,← Real.exp_add]
    congr 1
    ring
  rw [he] at hgain
  nlinarith only [hgain,mul_le_mul_of_nonneg_right hprod hd]

private theorem potential_shift {N : ℕ} {Y : Configuration N} (hY : UnitConfiguration Y)
    {p d : ℝ} (hp : 1 ≤ p-d) (hd : 0 ≤ d) :
    framePotential (p-d) Y ≤ framePotential p Y + (N:ℝ)^2*d := by
  have hterm (i j : Fin N) : |FrameCore.dot Y i j| ^ (p-d) ≤ |FrameCore.dot Y i j| ^ p + d := by
    apply summand_shift (abs_nonneg _) _ hp hd
    exact abs_le.mpr (by constructor <;> nlinarith only [FrameCore.dot_sq_le_one hY i j])
  have ht : FrameCore.total (p-d) Y ≤ FrameCore.total p Y + (N:ℝ)^2*d := by
    calc
      _ ≤ ∑ i,∑ j,(|FrameCore.dot Y i j| ^ p + d) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by
        simp only [FrameCore.total,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.rpow_eq_pow]
        ring
  rw [← FrameCore.potential_add_card (p-d) hY,← FrameCore.potential_add_card p hY] at ht
  linarith only [ht]

private theorem bound_by_violation (k : ℕ) {p : ℝ} (hp : 0 < p)
    (hbad : ∃ X : Configuration (2*k+1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes k)) :
    transition k ≤ p := by
  obtain ⟨X,hX,hbad⟩ := hbad
  apply csSup_le
  · exact ⟨0,fun _ ha hb => (lt_asymm ha hb).elim⟩
  intro b hb
  by_contra! h
  exact (not_lt_of_ge (hb p hp h X hX)) hbad

private theorem strict_step (certificate : Certificate)
    (verified : check rootBox certificate = true)
    (k : ℕ) (hk : 3 ≤ k) : transition k < transition (k+1) := by
  let n := 2*(k:ℝ)+3
  let d := (1/1000000:ℝ)/n^3
  let cap := 2 - (4/3)/n
  have hn : 9 ≤ n := by
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]; linarith
  have hn0 : 0 < n := by linarith
  have hn3 : 1 ≤ n^3 := one_le_pow₀ (by linarith)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d < 1/20 := by dsimp [d]; rw [div_lt_iff₀ (by positivity : 0 < n^3)]; linarith
  have hc : 11/10 ≤ cap := by
    have h : (4/3)/n ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith)
    dsimp [cap]; linarith
  have hL : 11/10 ≤ transition (k+1) := by
    have h := (transition_bounds (k+1) (by omega)).1
    have he : (((2*(k+1)+1:ℕ):ℝ))=n := by dsimp [n]; push_cast; ring
    rw [he] at h
    have h8 : 8/n ≤ 9/10 := (div_le_iff₀ hn0).mpr (by linarith)
    linarith
  have hcost : (((2*k+1:ℕ):ℝ))^2*d ≤ (1/1000000)/((k:ℝ)+1) := by
    have hsize : ((2*k+1:ℕ):ℝ) ≤ n := by dsimp [n]; push_cast; linarith
    calc
      _ ≤ n^2*d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsize 2) hd.le
      _ = (1/1000000)/n := by dsimp [d]; field_simp [hn0.ne']
      _ ≤ _ := by
        rw [div_le_div_iff₀ hn0 (by positivity : 0 < (k:ℝ)+1)]
        dsimp [n]; linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have push (p : ℝ) (hp : 11/10 ≤ p) (hcap : p ≤ cap)
      (bad : ∃ X : Configuration (2*(k+1)+1), UnitConfiguration X ∧
        framePotential p X < framePotential p (repeatedAxes (k+1))) :
      transition k + d ≤ p := by
    obtain ⟨Y,hY,hbad⟩ := FrameDeletion.average_of_checked certificate verified k (by omega)
      p (by linarith) hcap bad
    have hpd : 1 ≤ p-d := by linarith
    have hstrict : framePotential (p-d) Y < framePotential (p-d) (repeatedAxes k) := by
      rw [axis_power k (by linarith : 0 < p-d),← axis_power k (by linarith : 0 < p)]
      exact (potential_shift hY hpd hd.le).trans_lt ((add_le_add_right hcost _).trans_lt hbad)
    have h := bound_by_violation k (p:=p-d) (by linarith) ⟨Y,hY,hstrict⟩
    linarith
  obtain ⟨Z,hZ,hz⟩ := explicit_competitor k hk
  let c := (((2*k+1:ℕ):ℝ))^2
  have hc0 : 0 < c := by dsimp [c]; positivity
  let excess := framePotential cap (repeatedAxes k) - framePotential cap Z
  have hEx : 0 < excess := sub_pos.mpr hz
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hd (div_pos hEx hc0))
  have haa := (lt_min_iff.mp ha').1
  have hb : c*a < excess := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc0).mp (lt_min_iff.mp ha').2
  have hwin : framePotential (cap-a) Z < framePotential (cap-a) (repeatedAxes k) := by
    rw [axis_power _ (by linarith : 0 < cap-a),← axis_power _ (by linarith : 0 < cap)]
    apply (potential_shift hZ (show 1 ≤ cap-a by linarith) ha.le).trans_lt
    change framePotential cap Z + c*a < _
    dsimp only [excess] at hb
    linarith only [hb]
  have hupper : transition k < cap :=
    lt_of_le_of_lt (bound_by_violation k (p:=cap-a) (by linarith) ⟨Z,hZ,hwin⟩) (by linarith)
  by_contra! h
  obtain ⟨p,h₁,h₂⟩ := exists_between (show transition (k+1) < min cap (transition k + d)
    from lt_min (h.trans_lt hupper) (by linarith))
  obtain ⟨hpc,hpd⟩ := lt_min_iff.mp h₂
  have hp : 11/10 ≤ p := hL.trans h₁.le
  have hbad : ∃ X : Configuration (2*(k+1)+1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes (k+1)) := by
    by_contra! hnobad
    have hgood : p ≤ transition (k+1) := by
      apply le_csSup
      · exact good_bounded _ (by omega)
      intro q hq hqp X hX
      rw [axis_power _ hq, ← axis_power _ (by linarith : 0 < p)]
      apply (hnobad X hX).trans
      unfold framePotential
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) _ hq.le hqp.le
      rw [Fin.sum_univ_two]
      exact abs_le.mpr (by
        have ht := FrameCore.dot_sq_le_one hX i j
        unfold FrameCore.dot at ht
        constructor <;> nlinarith only [ht])
    exact (not_lt_of_ge hgood) h₁
  exact (not_lt_of_ge (push p hp hpc.le hbad)) hpd

theorem strict_consecutive (k : ℕ) (hk : 1 ≤ k) :
    transition k < transition (k + 1) := by
  by_cases h : k = 1
  · subst k
    exact three_strict_upper.trans_le five_cutoff_lower
  by_cases h' : k = 2
  · subst k
    exact FrameComparison.five_strict_upper.trans_le seven_cutoff_lower
  exact strict_step uniformCertificate uniform_certificate_valid k (by omega)

theorem monotone : MonotoneOn transition (Set.Ici 1) := by
  have walk (a d : ℕ) (ha : 1 ≤ a) : transition a ≤ transition (a + d) := by
    induction d with
    | zero => simp
    | succ d ih => exact le_trans ih (strict_consecutive (a + d) (by omega)).le
  intro a ha b _ hab
  have h := walk a (b - a) ha
  rwa [show a + (b - a) = b by omega] at h

theorem strict_monotone : StrictMonoOn transition (Set.Ici 1) := by
  intro a ha b hb hab
  have ha' : 1 ≤ a := ha
  exact (strict_consecutive a ha').trans_le (monotone
    (show 1 ≤ a+1 by omega) hb (show a+1 ≤ b by omega))

end FrameTransition

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1.H1 :=
  FrameTransition.strict_monotone.monotoneOn
