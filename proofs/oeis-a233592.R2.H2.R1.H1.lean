import OMAReductions.R_oeis_a233592_R2_H2_R1

-- Step oeis-a233592.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a233592.R2.H2.R1
-- Credit: @SNHazelMak
-- Idea: the conjugate sequence y (n+1) = b n / (b n + y n) satisfies the same integer quadratic as the
-- complete quotients (with the sign of the middle coefficient flipped). At a first hit of the fixed point
-- x^2 = q (x+1) the preceding digit equals x times y, and the gap w < 2j forces it to be at least q.
namespace A233592Astra
open OMA.S_oeis_a233592

noncomputable def y (k : ℕ) : ℕ → ℝ
  | 0 => r k 0
  | i + 1 => (b k i : ℝ) / (b k i + y k i)

lemma y_pos {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) : 0 < y k i := by
  induction i with
  | zero => exact zero_lt_one.trans_le (Sykora.orbit hk hs 0).2
  | succ i ih =>
    have p := Sykora.digit_pos hk hs i
    rw [y]
    positivity

lemma y_lt_one {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    y k (i+1) < 1 := by
  have p := Sykora.digit_pos hk hs i
  have hp := y_pos hk hs i
  rw [y, div_lt_one (by positivity)]
  linarith

-- Adapted from SykoraTerminal.discriminant and SykoraTerminal.terminal_field.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a233592.R1.lean
lemma conjugates {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    ∃ B C : ℚ, r k i-y k i = B ∧ r k i*y k i = C := by
  induction i with
  | zero => exact ⟨0, k, by simp [y], by simp [y, r]⟩
  | succ i ih =>
    obtain ⟨B,C,eb,ec⟩ := ih
    have := y_pos hk hs i
    have := Sykora.digit_pos hk hs i
    have : 0 < r k i-b k i := Int.fract_pos.2 ((Sykora.orbit hk hs i).1.ne_int _)
    have d : (b k i:ℝ)*(r k i-y k i)+r k i*y k i-b k i^2 = (r k i-b k i)*(b k i+y k i) := by ring
    refine ⟨b k i*(2*b k i-B)/(b k i*B+C-b k i^2), b k i^2/(b k i*B+C-b k i^2), ?_, ?_⟩ <;>
      push_cast <;> rw [← eb, ← ec, d, r, ← b, y] <;>
      field_simp <;> ring

lemma conjugate_root {k n q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (eqn : r k n ^ 2 = (q:ℝ) * (r k n + 1)) : y k n = r k n - q := by
  obtain ⟨B,C,eb,ec⟩ := conjugates hk hs n
  have : (B:ℝ) = q := by
    by_contra ne
    apply (Sykora.orbit hk hs n).1.ne_rat ((q-C)/(B-q))
    push_cast
    rw [eq_div_iff (sub_ne_zero.2 ne)]
    linear_combination eqn - r k n*eb - ec
  linarith

lemma root_bounds {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q)
    (eqn : x^2 = q*(x+1)) : q < x ∧ x < q+1 ∧ q-1 < q*(x-q) := by
  have lo : q < x := by nlinarith
  have hi : x < q+1 := by nlinarith
  exact ⟨lo, hi, by nlinarith⟩

-- The gap w < 2j says cm > jq. Compare both sides after multiplying
-- by the positive square root 2x-q of the terminal discriminant.
lemma initial_gap {k q c j m : ℕ} {x : ℝ} (cp : 0 < c) (lo : (q:ℝ) < x)
    (eqn : x^2 = (q:ℝ)*(x+1)) (scale : c^2*k = j^2*(q*(q+4))) (gap : j*q < c*m) :
    (q:ℝ)*r k 0 < m*(2*x-q) := by
  have cp' : (0:ℝ) < c := by exact_mod_cast cp
  have sp : 0 < 2*x-q := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  have sq : (2*x-q)^2 = (q:ℝ)*(q+4) := by nlinarith
  have sc : (c:ℝ)^2*k = (j:ℝ)^2*(q*(q+4)) := by exact_mod_cast scale
  have x0 : 0 ≤ r k 0 := Real.sqrt_nonneg _
  have x2 : (r k 0)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have rel : (c:ℝ)*r k 0 = j*(2*x-q) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, x2, sq, sc]
  have gap' : (j:ℝ)*q < c*m := by exact_mod_cast gap
  apply lt_of_mul_lt_mul_left _ cp'.le
  nlinarith only [mul_lt_mul_of_pos_right gap' sp, congrArg (fun z : ℝ => z*q) rel]

lemma second_digit {k q m : ℕ} {x : ℝ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (ev : Even q) (digit : b k 0 = m) (hi : x < (q:ℝ)+1)
    (gap : (q:ℝ)*r k 0 < m*(2*x-q)) :
    (q:ℤ) ≤ 2*b k 1 ∧ (q:ℝ) < 2*x*y k 1 ∧ 2*y k 1 < 1 := by
  have fm : (m:ℝ) < r k 0 := by
    have h : (b k 0:ℝ) < r k 0 :=
      lt_of_le_of_ne (Int.floor_le _) ((Sykora.orbit hk hs 0).1.ne_int _).symm
    simpa only [digit, Int.cast_natCast] using h
  have mp : (0:ℝ) < m := by
    have h := Sykora.digit_pos hk hs 0
    rw [digit] at h
    exact_mod_cast h
  have ys : y k 1 = (m:ℝ)/(m+r k 0) := by
    rw [y, y, digit, Int.cast_natCast]
  have plus : 0 < (m:ℝ)+r k 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d,hd⟩ := ev
    have le : (d:ℤ) ≤ b k 1 := by
      apply Int.le_floor.mpr
      rw [r, ← b, digit, Int.cast_natCast, Int.cast_natCast]
      apply (le_div_iff₀ (sub_pos.mpr fm)).mpr
      rw [hd] at hi gap
      push_cast at hi gap
      nlinarith only [gap, mul_lt_mul_of_pos_left hi mp]
    omega
  · rw [ys, ← mul_div_assoc, lt_div_iff₀ plus]
    linarith only [gap]
  · rw [ys, ← mul_div_assoc, div_lt_iff₀ plus]
    linarith

-- At a first hit the preceding digit is strictly smaller than q.
-- The update of the other root expresses this digit as x times y.
lemma predecessor {k n q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (prev : r k n ^ 2 ≠ (q:ℝ)*(r k n+1))
    (eqn : r k (n+1) ^ 2 = (q:ℝ)*(r k (n+1)+1))
    (lo : (q:ℝ) < r k (n+1)) (hi : r k (n+1) < (q:ℝ)+1) :
    b k n < (q:ℤ) ∧ (b k n:ℝ) = r k (n+1)*y k n := by
  have xp : 0 < r k (n+1) := zero_lt_one.trans_le (Sykora.orbit hk hs _).2
  have digit : b k (n+1) = q := Int.floor_eq_iff.2 (by push_cast; exact ⟨lo.le,hi⟩)
  constructor
  · refine lt_of_le_of_ne ((Sykora.digit_mono hk hs (Nat.le_succ n)).trans_eq digit) ?_
    intro he
    have step : (b k n:ℝ) = r k (n+1)*(r k n-b k n) :=
      (div_eq_iff (sub_ne_zero.mpr ((Sykora.orbit hk hs n).1.ne_int (b k n)))).mp
        (show (b k n:ℝ)/(r k n-b k n) = r k (n+1) by rfl)
    rw [he, Int.cast_natCast] at step
    have ex : r k n = r k (n+1) := by
      apply mul_left_cancel₀ xp.ne'
      nlinarith only [eqn, step]
    apply prev
    rw [ex]
    exact eqn
  · have p := Sykora.digit_pos hk hs n
    have yp := y_pos hk hs n
    have ey := conjugate_root hk hs eqn
    have step : (b k n:ℝ) = (r k (n+1)-q)*(b k n+y k n) :=
      (div_eq_iff (by positivity : (b k n:ℝ)+y k n ≠ 0)).mp ey
    linear_combination (r k (n+1)+1)*step + (b k n+y k n)*eqn

-- From the second digit on, y is greater than U/(U+1), where U
-- is the digit just used. This suffices because 2U is at least q.
lemma later_bound {k q : ℕ} {x : ℝ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (lo : (q:ℝ) < x) (strong : (q:ℝ)-1 < q*(x-q)) (hq : 1 ≤ q)
    (le : (q:ℤ) ≤ 2*b k 1) (i : ℕ) : (q:ℝ)-1 < x*y k (i+2) := by
  have := Sykora.digit_pos hk hs (i+1)
  have mono := Sykora.digit_mono hk hs (show 1 ≤ i+1 by omega)
  have lower : (q:ℝ) ≤ 2*b k (i+1) := by exact_mod_cast (show (q:ℤ) ≤ 2*b k (i+1) by omega)
  have yp := y_pos hk hs (i+1)
  have qp : (0:ℝ) ≤ q-1 := sub_nonneg.mpr (by exact_mod_cast hq)
  rw [y, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  nlinarith only [strong, mul_le_mul_of_nonneg_right lower (show 0 ≤ x-q+1 by linarith),
    mul_le_mul_of_nonneg_left (y_lt_one hk hs i).le qp]

lemma exclusion {k q c j m : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hq : 1 ≤ q) (ev : Even q) (cp : 0 < c) (digit : b k 0 = m)
    (scale : c^2*k = j^2*(q*(q+4))) (gap : j*q < c*m) (i : ℕ) :
    r k i ^ 2 ≠ (q:ℝ)*(r k i+1) := by
  have qp : (0:ℝ) < q := by positivity
  induction i with
  | zero =>
    intro eqn
    have h := conjugate_root hk hs eqn
    rw [y] at h
    linarith
  | succ n ih =>
    intro eqn
    have xp := (Sykora.orbit hk hs (n+1)).2
    obtain ⟨lo,hi,strong⟩ := root_bounds xp qp eqn
    obtain ⟨lt,step⟩ := predecessor hk hs ih eqn lo hi
    have init := initial_gap cp lo eqn scale gap
    obtain ⟨le,first,half⟩ := second_digit hk hs ev digit hi init
    have top : (b k n:ℝ)+1 ≤ q := by
      exact_mod_cast (show b k n+1 ≤ (q:ℤ) by omega)
    match n with
    | 0 =>
      have h : 1 ≤ y k 0 := (Sykora.orbit hk hs 0).2
      nlinarith only [step, top, lo, mul_le_mul_of_nonneg_left h (zero_le_one.trans xp)]
    | 1 =>
      have lower : (q:ℝ) < 2*b k 1 := by linarith only [first,step]
      have higher : 2*(b k 1:ℝ) < (q:ℝ)+1 := by
        nlinarith only [step, hi, mul_lt_mul_of_pos_left half (zero_lt_one.trans_le xp)]
      have a : (q:ℤ) < 2*b k 1 := by exact_mod_cast lower
      have z : 2*b k 1 < (q:ℤ)+1 := by exact_mod_cast higher
      omega
    | d+2 =>
      have bound := later_bound hk hs lo strong hq le d
      linarith only [step, top, bound]

end A233592Astra

theorem OMA.solution : OMA.R_oeis_a233592_R2_H2_R1.H1 := by
  intro q c u j m w ev c8 cq _ _ _ _ fac _ _ _ lo hi ew _ small _ i
  let k := j^2*u
  let d := k-m^2
  have kd : k = m^2+d := (Nat.add_sub_of_le lo.le).symm
  have dp : 0 < d := Nat.sub_pos_of_lt lo
  have du : d ≤ 2*m := by
    change k < (m+1)^2 at hi
    nlinarith only [kd,hi]
  have hk : 1 ≤ k := by omega
  have hs : ¬ IsSquare k := by rw [kd]; exact Sykora.nonsquare dp du
  have digit : OMA.S_oeis_a233592.b k 0 = m := by rw [kd]; exact Sykora.first_digit dp du
  have scale : c^2*k = j^2*(q*(q+4)) := by rw [←fac]; dsimp [k]; ring
  exact A233592Astra.exclusion hk hs (by omega : 1 ≤ q) ev (by omega : 0 < c)
    digit scale (by nlinarith only [ew,small]) i
