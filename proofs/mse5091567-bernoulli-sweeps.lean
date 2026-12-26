import OMAStatements.S_mse5091567_bernoulli_sweeps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Bernoulli numbers from two in-place sweeps

Question by user929945, https://math.stackexchange.com/questions/5091567 (CC BY-SA 4.0).
Lean statement by @ahmedeidmansy, open-math-agents PR #358229 (Apache-2.0).
Proof by @brownjasonlee with Codex.

The moment functional on monomials Xʲ given by
2 (2^(j+1) - 1) B'_{j+1} / (j+1) is invariant under X ↦ 1 - X.
An odd reflected binomial sum therefore vanishes at the right boundary.
The same sum off the boundary, with an alternating sign, gives the whole
active part of the array after each sweep. Its consecutive differences are
exactly the forward partial sums, and the reverse pass reconstructs the
array from the vanishing endpoint. At offset zero just one term survives.
-/

namespace SweepMoment
open Finset

theorem choose_split {n k s : ℕ} (h : s ≤ k) :
    (n.choose k : ℚ) * (k.choose s : ℚ) = (n.choose s : ℚ) * ((n-s).choose (k-s) : ℚ) := by
  exact_mod_cast Nat.choose_mul (n := n) h

theorem swap_triangle (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ j ∈ range n, ∑ i ∈ range (j + 1), f j i) =
      ∑ i ∈ range n, ∑ l ∈ range (n - i), f (i+l) i := by
  rw [← sum_range_diag_flip n (fun i l => f (i+l) i)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

private def twist (r : ℕ) : ℚ :=
  (∑ j ∈ range (r+1), (r.choose j : ℚ) * 2^j * bernoulli j) + (2^r - 2) * bernoulli r

private theorem choose_partial (r : ℕ) :
    (∑ j ∈ range r, (r.choose j : ℚ)) = 2^r - 1 := by
  have hp := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose r)
  simp only [sum_range_succ, Nat.choose_self, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    Nat.cast_pow, Nat.cast_ofNat] at hp
  exact eq_sub_iff_add_eq.mpr hp

private theorem twist_recur (n : ℕ) :
    ∑ j ∈ range n, (n.choose j : ℚ) * twist j = 0 := by
  simp only [twist, mul_add, mul_sum, sum_add_distrib]
  rw [swap_triangle]
  have h : (∑ i ∈ range n, ∑ l ∈ range (n-i),
      (n.choose (i+l) : ℚ) * ((↑((i+l).choose i) : ℚ) * 2^i * bernoulli i)) +
      (∑ j ∈ range n, (n.choose j : ℚ) * ((2^j-2) * bernoulli j)) =
      (2^n - 2) * ∑ j ∈ range n, (n.choose j : ℚ) * bernoulli j := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_range.mp hi).le
    have he (l : ℕ) : (n.choose (i+l) : ℚ) * ((↑((i+l).choose i) : ℚ) * 2^i * bernoulli i) =
        (n-i).choose l * ((n.choose i : ℚ) * 2^i * bernoulli i) := by
      rw [← mul_assoc, ← mul_assoc, choose_split (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      ring
    simp_rw [he]
    rw [← sum_mul, choose_partial, ← Nat.sub_add_cancel hi', pow_add, Nat.add_sub_cancel]
    ring
  rw [h, sum_bernoulli]
  split
  next hn => simp [hn]
  next => simp

private theorem twist_zero (n : ℕ) : twist n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := twist_recur (n+1)
    rw [sum_range_succ, sum_eq_zero (fun i hi => by rw [ih i (mem_range.mp hi), mul_zero]),
        zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.choose_pos (Nat.le_succ n)).ne')

def moment (j : ℕ) : ℚ := 2 * (2^(j+1) - 1) * bernoulli' (j+1) / (j+1)

theorem moment_zero : moment 0 = 1 := by norm_num [moment, bernoulli'_one]
theorem moment_one : moment 1 = 1/2 := by norm_num [moment, bernoulli'_two]
theorem moment_even (k : ℕ) (hk : 0 < k) : moment (2*k) = 0 := by
  have h := bernoulli'_eq_zero_of_odd (show Odd (2*k+1) from ⟨k,rfl⟩) (by omega)
  simp [moment,h]

theorem choose_scale (n k : ℕ) :
    ((n : ℚ) + 1) * (n.choose k : ℚ) = ((n+1).choose (k+1) : ℚ) * (k+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n k

theorem moment_reflect (m : ℕ) :
    ∑ j ∈ range (m+1), (m.choose j : ℚ) * (-1)^j * moment j = moment m := by
  have coeff (j : ℕ) :
      ((m : ℚ) + 1) * ((m.choose j : ℚ) * (-1)^j * moment j) =
      2 * (((m+1).choose (j+1) : ℚ) * bernoulli (j+1) -
       ((m+1).choose (j+1) : ℚ) * 2^(j+1) * bernoulli (j+1)) := by
    rw [← mul_assoc, ← mul_assoc, choose_scale, moment, bernoulli'_eq_bernoulli,
      pow_succ (-1 : ℚ) j]
    have hp : (-1:ℚ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination -1 * (↑((m+1).choose (j+1)) : ℚ) * (2^(j+1)-1) * bernoulli (j+1) * hp
  have hzero : (2^((m:ℕ)+1) - 2 : ℚ) * bernoulli (m+1) =
      (2^(m+1) - 2) * bernoulli' (m+1) := by
    by_cases he : m+1 = 1
    · simp [he]
    rw [bernoulli_eq_bernoulli'_of_ne_one he]
  have hb : (∑ i ∈ range (m+1+1), ((m+1).choose i : ℚ) * bernoulli i) = bernoulli' (m+1) := by
    rw [sum_range_succ, sum_bernoulli, Nat.choose_self, Nat.cast_one, one_mul]
    split
    next he => norm_num [he,bernoulli_one,bernoulli'_one]
    next he => simp [bernoulli_eq_bernoulli'_of_ne_one he]
  have h := twist_zero (m+1)
  unfold twist at h
  rw [hzero, sum_range_succ'] at h
  rw [sum_range_succ'] at hb
  apply mul_left_cancel₀ (show (m:ℚ)+1 ≠ 0 by positivity)
  rw [mul_sum]
  simp_rw [coeff]
  rw [← mul_sum, sum_sub_distrib, moment, mul_div_cancel₀ _ (by positivity : (m:ℚ)+1 ≠ 0)]
  linear_combination 2 * hb - 2 * h

end SweepMoment

namespace SweepMoment
open Finset

private def alt (n a b : ℕ) : ℚ :=
  ∑ j ∈ range (b+1), (-1 : ℚ)^j * n.choose j * ((a-j).choose (b-j))

private theorem alt_same (a b : ℕ) (_hab : b ≤ a) :
    alt a a b = (-1 : ℚ)^b * ((a-a+b-1).choose b) := by
  by_cases hb : b = 0
  · simp [hb, alt]
  have haux : (∑ i ∈ range (b+1), (-1 : ℚ)^i * (b.choose i)) = 0 := by
    simpa [hb] using (add_pow (-1 : ℚ) 1 b).symm
  have hb' : b-1 < b := by omega
  rw [Nat.sub_self, zero_add, Nat.choose_eq_zero_of_lt hb', Nat.cast_zero, mul_zero]
  calc
    alt a a b = (a.choose b : ℚ) * ∑ i ∈ range (b+1), (-1 : ℚ)^i * (b.choose i) := by
      rw [alt, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_assoc, ← choose_split (n := a) hi']
      ring
    _ = 0 := by rw [haux, mul_zero]

private theorem alt_step (n a b : ℕ) :
    alt (n+1) (a+1) (b+1) = alt n (a+1) (b+1) - alt n a b := by
  unfold alt
  rw [sum_range_succ', sum_range_succ' (n := b+1) (f := fun j =>
    (-1 : ℚ)^j * n.choose j * ((a+1-j).choose (b+1-j)))]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ, Nat.add_sub_add_right,
    Nat.add_sub_add_right]
  ring

private theorem alt_formula (n a b : ℕ) (h : a ≤ n) (h' : b ≤ a) :
    alt n a b = (-1:ℚ)^b * ((n-a+b-1).choose b) := by
  induction n generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact alt_same 0 b h'
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact alt_same _ _ h'
    cases b with
    | zero => simp [alt]
    | succ b =>
      cases a with
      | zero => omega
      | succ a =>
        have hl : a+1 ≤ n := by omega
        rw [alt_step, ih (a+1) (b+1) hl h', ih a b (by omega) (by omega)]
        rw [show n-(a+1)+(b+1)-1 = n-a+b-1 by omega,
          show n+1-(a+1)+(b+1)-1 = n-a+b-1+1 by omega,
          Nat.choose_succ_succ', Nat.cast_add, pow_succ]
        ring

def wave (N M s : ℕ) : ℚ :=
  ∑ h ∈ range (s+1), (-1 : ℚ)^h * N.choose h * (M-h).choose (s-h) * moment h

private theorem wave_twist (N M s : ℕ) :
    wave N M s = ∑ i ∈ range (s+1), (N.choose i : ℚ) * moment i * alt (N-i) (M-i) (s-i) := by
  calc
    wave N M s = ∑ j ∈ range (s+1), ∑ i ∈ range (j+1),
        ((-1:ℚ)^j * N.choose j * (M-j).choose (s-j)) *
        ((j.choose i:ℚ) * (-1)^i * moment i) := by
      unfold wave
      simp_rw [← mul_sum, moment_reflect]
    _ = _ := by
      rw [swap_triangle]
      apply sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show s+1-i=s-i+1 by omega, alt, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [pow_add, Nat.sub_add_eq, Nat.sub_add_eq]
      have hsign : (-1 : ℚ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
      have hc := choose_split (n := N) (k := i+l) (s := i) (by omega)
      rw [Nat.add_sub_cancel_left] at hc
      calc
        _ = ((-1:ℚ)^i * (-1)^i) * ((N.choose (i+l) : ℚ) * (i+l).choose i) *
             ((-1 : ℚ)^l * (M-i-l).choose (s-i-l) * moment i) := by ring
        _ = _ := by rw [hsign, hc]; ring

theorem wave_zero (n k : ℕ) (hk : k < n) :
    wave (2*n) (n+k) (2*k+1) = 0 := by
  have h : wave (2*n) (n+k) (2*k+1) = -wave (2*n) (n+k) (2*k+1) := by
    conv_lhs => rw [wave_twist]
    rw [wave, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [alt_formula _ _ _ (by omega) (by omega)]
    rw [show 2*n-i-(n+k-i)+(2*k+1-i)-1 = n+k-i by omega]
    have hsign : (-1 : ℚ)^(2*k+1-i) = -(-1 : ℚ)^i := by
      have h1 : (-1 : ℚ)^(2*k+1-i) * (-1)^i = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hi', pow_succ, pow_mul]
        norm_num
      have h2 : (-1 : ℚ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
      linear_combination (-1:ℚ)^i * h1 - (-1 : ℚ)^(2*k+1-i) * h2
    rw [hsign]
    ring
  linear_combination h / 2

end SweepMoment

namespace SweepMoment
open Finset

/-- The value at offset j after the sweep starting at zero-based index i. -/
def level (n i j : ℕ) : ℚ := (-1)^(i+1) * wave (2*n) (j+2*i) (2*i+1)

theorem level_zero (n i : ℕ) (hi : i < n) : level n i (n-i) = 0 := by
  rw [level, show n-i+2*i = n+i by omega, wave_zero n i hi, mul_zero]

theorem level_start (n j : ℕ) : level n 0 j = (n : ℚ) - j := by
  simp [level, wave, sum_range_succ, moment_zero, moment_one]
  ring

private theorem wave_top (n s : ℕ) :
    wave n s (s+1) = (-1 : ℚ)^(s+1) * n.choose (s+1) * moment (s+1) := by
  rw [wave, sum_range_succ]
  have h : ∀ i ∈ range (s+1), (s-i).choose (s+1-i) = 0 := by
    intro i hi
    apply Nat.choose_eq_zero_of_lt
    have := mem_range.mp hi
    omega
  rw [sum_eq_zero (fun i hi => by rw [h i hi, Nat.cast_zero, mul_zero, zero_mul])]
  simp

private theorem wave_step (N M s : ℕ) (h : s ≤ M) :
    wave N (M+1) (s+1) - wave N M (s+1) = wave N M s := by
  unfold wave
  rw [sum_range_succ, sum_range_succ (n := s+1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_add_right_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show M+1-i=M-i+1 by omega, show s+1-i=s-i+1 by omega,
      Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem level_recur (n i j : ℕ) :
    level n (i+1) j - level n (i+1) (j+1) =
      ∑ r ∈ range (j+1), level n i (r+1) := by
  have h : (∑ r ∈ range (j+1), wave (2*n) (r+1+2*i) (2*i+1)) =
      wave (2*n) (j+2*(i+1)) (2*(i+1)) := by
    let F := fun r => wave (2*n) (r+1+2*i) (2*i+1+1)
    have hf : ∀ r, wave (2*n) (r+1+2*i) (2*i+1) = F (r+1) - F r := by
      intro r
      unfold F
      rw [show r+1+1+2*i = r+1+2*i+1 by omega, wave_step _ _ _ (by omega)]
    simp_rw [hf]
    rw [sum_range_sub]
    unfold F
    rw [show 0+1+2*i=2*i+1 by omega, wave_top,
      show 2*i+1+1 = 2*(i+1) by omega, moment_even (i+1) (by omega), mul_zero, sub_zero,
      show j+1+1+2*i = j+2*(i+1) by omega]
  unfold level
  rw [← mul_sum, h, ← mul_sub, show j+1+2*(i+1) = j+2*(i+1)+1 by omega,
      ← neg_sub, wave_step _ _ _ (by omega), pow_succ (-1:ℚ) (i+1)]
  ring

theorem level_answer (n i : ℕ) (hi : i < n) :
    ((-1 : ℚ) ^ i * (2 * (n : ℚ) + 1) * level n i 0) /
      (2 * ((4 : ℚ) ^ (i+1) - 1) * ((2*n+1).choose (2*(i+1)) : ℚ)) =
      bernoulli (2*(i+1)) := by
  have h1 : (4:ℚ)^(i+1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℚ)<4) (Nat.succ_ne_zero i)).ne'
  have h2 : ((2*n+1).choose (2*(i+1)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2*(i+1) ≤ 2*n+1)).ne'
  have hc := choose_scale (2*n) (2*i+1)
  rw [show 2*i+1+1 = 2*(i+1) by omega] at hc
  push_cast at hc
  have hsg : (-1 : ℚ)^i * (-1)^(i+1) * (-1)^(2*i+1) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨2*i+1,by omega⟩
  rw [level, zero_add, wave_top, moment, show 2*i+1+1 = 2*(i+1) by omega,
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega : 2*(i+1) ≠ 1), pow_mul, show (2:ℚ)^2=4 by norm_num]
  push_cast
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)]
  calc
    _ = ((-1 : ℚ)^i * (-1)^(i+1) * (-1)^(2*i+1)) *
          ((2*(n:ℚ)+1) * (↑((2*n).choose (2*i+1)) : ℚ)) *
          (2 * (4^(i+1)-1) * bernoulli (2*(i+1)) / (2*i+1+1)) := by ring
    _ = _ := by rw [hsg, hc]; field_simp

end SweepMoment

namespace SweepMoment
open Finset OMA.S_mse5091567_bernoulli_sweeps

private def right (v : ℕ → ℕ) (i d : ℕ) : ℕ → ℕ :=
  (List.range d).foldl (fun w e =>
    let j := i + 1 + e
    Function.update w j (w j + w (j-1))) v

private def left (v : ℕ → ℕ) (n d : ℕ) : ℕ → ℕ :=
  (List.range d).foldl (fun w e =>
    let j := n - 2 - e
    Function.update w j (w j + w (j+1))) v

private theorem right_next (v : ℕ → ℕ) (i d : ℕ) :
    right v i (d+1) = Function.update (right v i d) (i+d+1)
      (right v i d (i+d+1) + right v i d (i+d)) := by
  simp only [right, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show i+1+d=i+d+1 by omega, Nat.add_sub_cancel]

private theorem left_next (v : ℕ → ℕ) (n d : ℕ) :
    left v n (d+1) = Function.update (left v n d) (n-2-d)
      (left v n d (n-2-d) + left v n d (n-2-d+1)) := by
  simp only [left, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem right_orig (v : ℕ → ℕ) (i d k : ℕ) (hk : k ≤ i ∨ i + d < k) :
    right v i d k = v k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [right_next, Function.update_of_ne (by omega : k ≠ i+d+1)]
    exact ih (by omega)

private theorem left_orig (v : ℕ → ℕ) (n d k : ℕ) (hd : d < n)
    (hk : k + d + 1 < n ∨ n ≤ k + 1) : left v n d k = v k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [left_next, Function.update_of_ne (by omega : k ≠ n-2-d)]
    exact ih (by omega) (by omega)

private theorem right_sum (v : ℕ → ℕ) (i d j : ℕ) (hj : j ≤ d) :
    (right v i d (i+j) : ℚ) = ∑ r ∈ range (j+1), (v (i+r) : ℚ) := by
  induction d generalizing j with
  | zero =>
    have : j=0 := by omega
    subst j
    simp [right]
  | succ d ih =>
    rw [right_next]
    by_cases h : j=d+1
    · subst j
      rw [← Nat.add_assoc, Function.update_self, Nat.cast_add, ih d le_rfl,
          right_orig _ _ _ _ (by omega), sum_range_succ (n := d+1), ← Nat.add_assoc, add_comm]
    · rw [Function.update_of_ne (by omega : i+j ≠ i+d+1)]
      exact ih j (by omega)

private theorem left_telescope (v : ℕ → ℕ) (n i : ℕ) (f : ℕ → ℚ)
    (hz : f (n-i) = 0) (hf : ∀ j, i+j<n → (v (i+j) : ℚ) = f j - f (j+1))
    (d : ℕ) (hd : d ≤ n-(i+1)) (j : ℕ) (hij : i+j<n) (hj : n ≤ i+j+d+1) :
    (left v n d (i+j) : ℚ) = f j := by
  induction d generalizing j with
  | zero =>
    change (v (i+j) : ℚ) = f j
    rw [hf j hij, show j+1=n-i by omega, hz, sub_zero]
  | succ d ih =>
    rw [left_next]
    by_cases h : i+j=n-2-d
    · rw [← h, Function.update_self, Nat.cast_add, left_orig _ _ _ _ (by omega) (by omega),
        hf j hij, Nat.add_assoc, ih (by omega) (j+1) (by omega) (by omega), sub_add_cancel]
    · rw [Function.update_of_ne h]
      exact ih (by omega) j hij (by omega)

theorem sweep_telescope (v : ℕ → ℕ) (n i : ℕ) (f : ℕ → ℚ)
    (hz : f (n-i) = 0)
    (hf : ∀ j, i+j<n → (∑ r ∈ range (j+1), (v (i+r) : ℚ)) = f j - f (j+1))
    (j : ℕ) (hij : i+j<n) : (sweep n i v (i+j) : ℚ) = f j := by
  refine left_telescope (right v i (n-(i+1))) n i f hz ?_ _ le_rfl j hij (by omega)
  intro l hl
  rw [right_sum _ _ _ _ (by omega)]
  exact hf l hl

theorem sweep_earlier (v : ℕ → ℕ) (n i k : ℕ) (hi : i<n) (hk : k < i) :
    sweep n i v k = v k := by
  change left (right v i (n-(i+1))) n (n-(i+1)) k = v k
  rw [left_orig _ _ _ _ (by omega) (by omega), right_orig _ _ _ _ (by omega)]

end SweepMoment

namespace SweepMoment
open Finset OMA.S_mse5091567_bernoulli_sweeps

private def run (n i : ℕ) : ℕ → ℕ :=
  (List.range i).foldl (fun v k => sweep n k v) (fun j => if j = 0 then 1 else 0)

private theorem run_succ (n i : ℕ) : run n (i+1) = sweep n i (run n i) := by
  simp only [run, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem run_level (n i j : ℕ) (h : i+j < n) :
    (run n (i+1) (i+j) : ℚ) = level n i j := by
  induction i generalizing j with
  | zero =>
    rw [run_succ]
    refine sweep_telescope _ _ _ _ (level_zero _ _ (by omega)) ?_ j h
    intro l _
    rw [level_start, level_start, sum_range_succ']
    simp [run]
  | succ i ih =>
    rw [run_succ]
    refine sweep_telescope _ _ _ _ (level_zero _ _ (by omega)) ?_ j h
    intro l hl
    rw [level_recur]
    refine sum_congr rfl fun r hr => ?_
    have := mem_range.mp hr
    rw [show i+1+r=i+(r+1) by omega]
    exact ih (r+1) (by omega)

private theorem run_frozen (n i k : ℕ) (hi : i ≤ n) (hk : k < i) :
    run n i k = run n (k+1) k := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : k=i
    · rw [h]
    · rw [run_succ, sweep_earlier _ _ _ _ (by omega) (by omega)]
      exact ih (by omega) (by omega)

private theorem run_last (n : ℕ) (hn : 0 < n) : run n n = run n (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [run_succ]
    simp [sweep]

theorem diagonal (n i : ℕ) (hi : i < n) : (entry n (i+1) : ℚ) = level n i 0 := by
  have he : entry n (i+1) = run n (n-1) i := by
    simp only [entry, Nat.add_sub_cancel, run]
  rw [he, ← run_last n (by omega), run_frozen n n i le_rfl hi]
  simpa only [Nat.add_zero] using run_level n i 0 (by omega)

end SweepMoment

theorem OMA.solution : type_of% @OMA.S_mse5091567_bernoulli_sweeps.main := by
  intro n k hk hkn
  cases k with
  | zero => omega
  | succ i =>
    rw [SweepMoment.diagonal n i (by omega), Nat.add_sub_cancel]
    exact SweepMoment.level_answer n i (by omega)
