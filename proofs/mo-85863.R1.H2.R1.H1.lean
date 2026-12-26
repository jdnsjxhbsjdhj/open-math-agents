import OMAReductions.R_mo_85863_R1_H2_R1
import Mathlib

-- Credit: @Valdemar1703
-- Source: https://mathoverflow.net/questions/85863 (Wadim Zudilin)
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/369865
/-!
# Stable coefficients of a signed Gaussian sum

We work entirely in the polynomial ring, truncating at the requested
degree r. P denotes the finite q-Pochhammer product. The proof goes
from the bottom of the file up through three identities.

* use_beta expands P(m) times the kernel. A truncated multiset sum
  inserts index i, while a is the original signed index.
* use_pascal uses two expansions of a polynomial in X^s. The second
  expansion replaces a by h, with a much simpler signed difference.
* use_shifts moves the negative terms first along i, then along h.
  A product P(k)/P(h) permits a further cancellation in the second move.

The resulting finalSum has a positive quotient by P(m). When h is
positive, a geometric factor absorbs the shift. When h is zero, assign
each negative term at i a distinct later positive term by division with
remainder. Two Pascal arguments suffice for the Gaussian comparisons.

For context on the classical consecutive Gaussian inequality see
Amdeberhan and Callan, Lemma 9 and Remark 5,
https://pages.stat.wisc.edu/~callan/papers/gaussian_inequality/gaussian_inequality.pdf
We give a direct double induction in ballot_good.
-/

noncomputable section
namespace StableSums
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1

/-- The other form of Pascal. -/
theorem pas {n j : ℕ} (_hj : j ≤ n) :
    qbinom (n+1) (j+1) = qbinom n (j+1) + X^(n-j) * qbinom n j := by
  rw [qbinom]
  have h := lower_ratio n j
  linear_combination -h

theorem first (n : ℕ) : qbinom n 0 = 1 := by rw [qbinom]

theorem recG (n j : ℕ) :
    qbinom (n+1) (j+1) = qbinom n j + X^(j+1) * qbinom n (j+1) := by rw [qbinom]

/-- Difference of consecutive Gaussian binomials. -/
def ballot (a b : ℕ) : ℤ[X] := qbinom (a+b+1) (b+1) - qbinom (a+b+1) b

theorem ballot_zero (b : ℕ) : ballot b b = 0 := by
  rw [ballot, ← gaussian_complement (show b ≤ b+b+1 by omega),
    show b+b+1-b=b+1 by omega, sub_self]

theorem ballot_first (a : ℕ) : ballot (a+1) 0 - ballot a 0 = X^(a+1) := by
  simp only [ballot, Nat.add_zero, pas (Nat.zero_le (a+1)), Nat.sub_zero]
  simp only [first]
  ring

theorem ballot_step (a b : ℕ) :
    ballot (a+1) (b+1) - ballot a (b+1) =
    ballot (a+1) b - ballot a b + X^(a+b+2)*ballot a b := by
  have f (i j : ℕ) :
      ballot (i+1) (j+1) - ballot i (j+1) =
      X^(i+1)*qbinom (i+j+1+1) (j+1) - X^(i+2)*qbinom (i+j+1+1) j := by
    unfold ballot
    rw [show i+1+(j+1)+1=i+j+1+1+1 by omega, show i+(j+1)=i+j+1 by omega,
      pas (show j+1 ≤ i+j+1+1 by omega), pas (show j ≤ i+j+1+1 by omega),
      show i+j+1+1-(j+1)=i+1 by omega, show i+j+1+1-j=i+2 by omega]
    ring
  rw [f]
  cases b with
  | zero =>
    rw [ballot_first, ballot, recG (a+0+1) 0]
    simp only [Nat.add_zero, first]
    ring
  | succ b =>
    rw [f, ballot, recG (a+(b+1)+1) (b+1), recG (a+(b+1)+1) b]
    rw [show a+(b+1)=a+b+1 by omega]
    ring

/-- Consecutive Gaussians increase coefficientwise up to the middle. -/
theorem ballot_good (a b : ℕ) (h : b ≤ a) : ∀ i, 0 ≤ (ballot a b).coeff i := by
  induction a generalizing b with
  | zero =>
    rw [show b = 0 by omega, ballot_zero]
    exact pos_zero
  | succ a ih =>
    by_cases he : b = a+1
    · rw [he, ballot_zero]
      exact pos_zero
    have d (j : ℕ) (hj : j ≤ a+1) : ∀ i, 0 ≤ (ballot (a+1) j - ballot a j).coeff i := by
      induction j with
      | zero => rw [ballot_first]; exact pos_x _
      | succ j hj' =>
        rw [ballot_step]
        exact pos_add (hj' (by omega)) (pos_mul (pos_x _) (ih j (by omega)))
    have e := pos_add (d b h) (ih b (by omega))
    rw [sub_add_cancel] at e
    exact e

/-- A rectangle of width w and height i. -/
def rect (w i : ℕ) := qbinom (w+i) i

theorem rect_zero (w : ℕ) : rect w 0 = 1 := first _

theorem rect_good (w i : ℕ) : ∀ n, 0 ≤ (rect w i).coeff n := pos_q _ _

theorem rect_up (w i : ℕ) :
    rect w (i+1) = rect w i + X^(i+1) * qbinom (w+i) (i+1) := by
  unfold rect
  rw [← Nat.add_assoc, recG]

theorem rect_wide (w i : ℕ) :
    rect (w+1) (i+1) = rect w (i+1) + X^(w+1)*rect (w+1) i := by
  unfold rect
  rw [← Nat.add_assoc, pas (show i ≤ w+1+i by omega),
    show w+1+i-i=w+1 by omega, show w+(i+1)=w+1+i by omega]

/-- Insert one part of size e in a rectangle, by the two Pascal rules. -/
theorem insert_part (w i e : ℕ) (he : e ≤ w) :
    ∀ n, 0 ≤ (rect w (i+1) - X^e*rect w i).coeff n := by
  induction w generalizing i with
  | zero =>
    rw [show e=0 by omega, rect_up, pow_zero, one_mul, add_sub_cancel_left]
    exact pos_mul (pos_x _) (pos_q _ _)
  | succ w ih =>
    by_cases h : e=w+1
    · rw [rect_wide, h, add_sub_cancel_right]
      exact rect_good _ _
    have hi := fun j => ih j (by omega)
    induction i with
    | zero =>
      have t := pos_add (hi 0) (pos_x (w+1))
      rw [rect_zero w] at t
      rw [rect_wide, rect_zero (w+1), mul_one, add_sub_right_comm]
      exact t
    | succ i hj =>
      have t := pos_add (hi (i+1)) (pos_mul (pos_x (w+1)) hj)
      have k : rect (w+1) (i+1+1) - X^e*rect (w+1) (i+1) =
          rect w (i+1+1) - X^e*rect w (i+1) +
            X^(w+1)*(rect (w+1) (i+1) - X^e*rect (w+1) i) := by
        rw [rect_wide w (i+1), rect_wide w i]
        ring
      rw [k]
      exact t

theorem inject_rect (w i j e : ℕ) (he : e ≤ w) (hj : i < j) :
    ∀ n, 0 ≤ (rect w j - X^e*rect w i).coeff n := by
  induction j, hj using Nat.le_induction with
  | base => exact insert_part w i e he
  | succ j _ ih =>
    rw [rect_up, add_sub_right_comm]
    exact pos_add ih (pos_mul (pos_x _) (pos_q _ _))

/-- For b = 0 there is no subtracted term. -/
def highG (m b : ℕ) := qbinom (m+b-1) b

def lowG (m : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | b+1 => qbinom (m+b) b

theorem low_good (m b : ℕ) : ∀ i, 0 ≤ (lowG m b).coeff i := by
  cases b with
  | zero => rw [lowG]; exact pos_zero
  | succ b => rw [lowG]; exact pos_q _ _

theorem high_low {m b : ℕ} (h : b ≤ m) :
    ∀ i, 0 ≤ (highG m b - lowG m b).coeff i := by
  cases b with
  | zero =>
    rw [lowG, sub_zero, highG]
    exact pos_q _ _
  | succ b =>
    rw [lowG, highG, show m+(b+1)-1=m+b by omega,
      show m+b=(m-1)+b+1 by omega]
    exact ballot_good _ _ (by omega)

def power (m h i : ℕ) := (m+1)*i+(m+2*i)*h
def cost (m h i : ℕ) := 2*m+i+h+1

def plusG (m h b i : ℕ) : ℤ[X] :=
  X^(power m h i) * highG m b * rect (m+b-1) i

def minusG (m h b i : ℕ) : ℤ[X] :=
  X^(power m h i + cost m h i) * lowG m b * rect (m+b-1) i

def side (m h b r : ℕ) := ∑ i ∈ range (r+1), (plusG m h b i - minusG m h b i)

theorem plus_good (m h b i : ℕ) : ∀ n, 0 ≤ (plusG m h b i).coeff n :=
  pos_mul (pos_mul (pos_x _) (pos_q _ _)) (rect_good _ _)

/-- Match a negative term at i to a later positive term.
The remainder e specifies the extra part in the rectangle. -/
def slot (m i : ℕ) := (power m 0 i + cost m 0 i) / (m+1)

theorem slot_gt (m i : ℕ) : i < slot m i := by
  unfold slot power cost
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega : 0 < m+1)]
  nlinarith

theorem slot_inj (m : ℕ) : Function.Injective (slot m) := by
  have sm : StrictMono (slot m) := by
    apply strictMono_nat_of_lt_succ
    intro i
    unfold slot power cost
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega : 0 < m+1)]
    have d := Nat.div_mul_le_self ((m+1)*i+(m+2*i)*0+(2*m+i+0+1)) (m+1)
    nlinarith only [d]
  exact sm.injective

theorem match_one (m b i : ℕ) (hb : 0 < b) (h : b ≤ m) :
    ∀ n, 0 ≤ (plusG m 0 b (slot m i) - minusG m 0 b i).coeff n := by
  let j := slot m i
  let e := (power m 0 i + cost m 0 i) % (m+1)
  have he : e < m+1 := Nat.mod_lt _ (by omega)
  have hj : power m 0 i + cost m 0 i = power m 0 j + e := by
    rw [show power m 0 j = (m+1)*j by simp [power]]
    exact (Nat.div_add_mod _ _).symm
  have u := pos_mul (high_low h) (rect_good (m+b-1) j)
  have v := pos_mul (low_good m b)
    (inject_rect (m+b-1) i j e (by omega) (slot_gt _ _))
  have p := pos_mul (pos_x (power m 0 j)) (pos_add u v)
  have eq : plusG m 0 b j - minusG m 0 b i =
       X^(power m 0 j) * ((highG m b - lowG m b) * rect (m+b-1) j +
         lowG m b * (rect (m+b-1) j - X^e*rect (m+b-1) i)) := by
    unfold plusG minusG
    rw [hj, pow_add]
    ring
  change ∀ n, 0 ≤ (plusG m 0 b j - minusG m 0 b i).coeff n
  rw [eq]
  exact p

/-- Terms whose partners lie beyond the truncation already vanish. -/
theorem pay_zero (m b r : ℕ) (hb : 0 < b) (h : b ≤ m) :
    ∀ n ≤ r, 0 ≤ (side m 0 b r).coeff n := by
  intro n hn
  let s := (range (r+1)).filter (fun i => slot m i ≤ r)
  have ss : s.image (slot m) ⊆ range (r+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hi).2)
  rw [side, sum_sub_distrib, coeff_sub, sub_nonneg, finsetSum_coeff, finsetSum_coeff]
  calc
    _ = ∑ i ∈ s, (minusG m 0 b i).coeff n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hx
      have hh : r < slot m i := lt_of_not_ge (fun hh => hx (mem_filter.mpr ⟨hi,hh⟩))
      have ht : n < power m 0 i + cost m 0 i :=
        lt_of_lt_of_le (lt_of_le_of_lt hn hh) (Nat.div_le_self _ _)
      rw [minusG, mul_assoc, coeff_X_pow_mul', if_neg (not_le.mpr ht)]
    _ ≤ ∑ i ∈ s, (plusG m 0 b (slot m i)).coeff n := by
      apply sum_le_sum
      intro i _
      have p := match_one m b i hb h n
      rwa [coeff_sub, sub_nonneg] at p
    _ = ∑ j ∈ s.image (slot m), (plusG m 0 b j).coeff n := by
      rw [sum_image (slot_inj m).injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ss (fun i _ _ => plus_good m 0 b i n)

/-- Equality of the coefficients needed at a finite cutoff. -/
def Agree (r : ℕ) (f g : ℤ[X]) : Prop := ∀ n ≤ r, f.coeff n = g.coeff n

variable {r : ℕ} {f g p q : ℤ[X]}

theorem Agree.same (f : ℤ[X]) : Agree r f f := fun _ _ => rfl

theorem Agree.of_eq (h : f = g) : Agree r f g := by
  rw [h]
  exact Agree.same _

theorem Agree.flip (a : Agree r f g) : Agree r g f := fun n hn => (a n hn).symm

theorem Agree.next (a : Agree r f g) (b : Agree r g p) : Agree r f p :=
  fun n hn => (a n hn).trans (b n hn)

theorem Agree.add (a : Agree r f g) (b : Agree r p q) : Agree r (f+p) (g+q) := by
  intro n hn
  rw [coeff_add, coeff_add, a n hn, b n hn]

theorem Agree.sub (a : Agree r f g) (b : Agree r p q) : Agree r (f-p) (g-q) := by
  intro n hn
  rw [coeff_sub, coeff_sub, a n hn, b n hn]

theorem Agree.mul (a : Agree r f g) (b : Agree r p q) : Agree r (f*p) (g*q) := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro v hv
  have he : v.1 + v.2 = n := HasAntidiagonal.mem_antidiagonal.mp hv
  rw [a v.1 (by omega), b v.2 (by omega)]

theorem Agree.left (a : Agree r f g) (p : ℤ[X]) : Agree r (p*f) (p*g) :=
  (Agree.same _).mul a

theorem Agree.right (a : Agree r f g) (p : ℤ[X]) : Agree r (f*p) (g*p) :=
  a.mul (Agree.same _)

theorem agree_sum (s : Finset ℕ) (F G : ℕ → ℤ[X]) (h : ∀ i ∈ s, Agree r (F i) (G i)) :
    Agree r (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro n hn
  simp only [finsetSum_coeff]
  exact sum_congr rfl fun i hi => h i hi n hn

theorem high_power {j : ℕ} (hj : r < j) (p : ℤ[X]) : Agree r (X^j*p) 0 := by
  intro n hn
  rw [coeff_X_pow_mul', if_neg (by omega : ¬ j ≤ n), coeff_zero]

theorem good_mul (hf : ∀ n ≤ r, 0 ≤ f.coeff n) (hg : ∀ n ≤ r, 0 ≤ g.coeff n) :
    ∀ n ≤ r, 0 ≤ (f*g).coeff n := by
  intro n hn
  rw [coeff_mul]
  apply sum_nonneg
  intro v hv
  have he : v.1 + v.2 = n := HasAntidiagonal.mem_antidiagonal.mp hv
  exact mul_nonneg (hf _ (by omega : v.1 ≤ r)) (hg _ (by omega : v.2 ≤ r))

/-- The quotient by a product denominator admits a nonnegative truncation. -/
def PositiveOver (r : ℕ) (d f : ℤ[X]) : Prop :=
  ∃ g : ℤ[X], Agree r f (d*g) ∧ ∀ n ≤ r, 0 ≤ g.coeff n

theorem ignore_high {j : ℕ} (hj : r < j) : Agree r (1-X^j) 1 := by
  intro n hn
  rw [coeff_sub, coeff_X_pow, if_neg (by omega : n ≠ j), sub_zero]

def series (j l : ℕ) : ℤ[X] := ∑ i ∈ range l, (X^j)^i

theorem series_good (j l : ℕ) : ∀ i, 0 ≤ (series j l).coeff i := by
  apply pos_sum
  intro i _
  rw [← pow_mul]
  exact pos_x _

theorem series_eq (j l : ℕ) : (1-X^j)*series j l = 1-X^(j*l) := by
  unfold series
  rw [mul_comm, geom_sum_mul_neg, pow_mul]

theorem series_cancel (r j : ℕ) (hj : 0 < j) : Agree r ((1-X^j)*series j (r+1)) 1 := by
  rw [series_eq]
  exact ignore_high (by nlinarith)

theorem PositiveOver.more {a b : ℕ} (h : PositiveOver r (qPoch a) f) (hab : a ≤ b) :
    PositiveOver r (qPoch b) f := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    obtain ⟨g,e,t⟩ := ih
    refine ⟨series (b+1) (r+1)*g, ?_, good_mul (fun i _ => series_good _ _ i) t⟩
    rw [poch_end, mul_assoc (qPoch b), ← mul_assoc (1-X^(b+1))]
    have u := ((series_cancel r (b+1) (by omega)).right g).left (qPoch b)
    rw [one_mul] at u
    exact e.next u.flip

theorem PositiveOver.plus {d : ℤ[X]} (a : PositiveOver r d f) (b : PositiveOver r d g) :
    PositiveOver r d (f+g) := by
  obtain ⟨p,hp,tp⟩ := a
  obtain ⟨q,hq,tq⟩ := b
  refine ⟨p+q, ?_, ?_⟩
  · rw [mul_add]
    exact hp.add hq
  · intro n hn
    rw [coeff_add]
    exact add_nonneg (tp n hn) (tq n hn)

theorem combine (s : Finset ℕ) (d : ℤ[X]) (F : ℕ → ℤ[X])
    (h : ∀ i ∈ s, PositiveOver r d (F i)) : PositiveOver r d (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    refine ⟨0, ?_, fun i _ => pos_zero i⟩
    rw [mul_zero]
    exact Agree.same _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem PositiveOver.scale {d : ℤ[X]} (a : PositiveOver r d f) (hp : ∀ n, 0 ≤ p.coeff n) :
    PositiveOver r d (p*f) := by
  obtain ⟨g,e,t⟩ := a
  refine ⟨p*g, ?_, good_mul (fun i _ => hp i) t⟩
  rw [mul_left_comm]
  exact e.left p

theorem poch_zero : qPoch 0 = 1 := by simp [qPoch]

/-- Divide a shifted difference by the first geometric factor. -/
theorem one_shift (r m b c : ℕ) (h : b ≤ m) :
    PositiveOver r (qPoch 1) (highG m b - X^c*lowG m b) := by
  let L := lowG m b
  let A := highG m b - L
  have t := pos_add (pos_mul (series_good 1 (r+1)) (high_low h))
    (pos_mul (series_good 1 c) (low_good m b))
  refine ⟨series 1 (r+1)*A + series 1 c*L, ?_, fun i _ => t i⟩
  rw [show (1:ℕ) = 0+1 from rfl, poch_end, poch_zero, one_mul, mul_add,
    ← mul_assoc, ← mul_assoc, series_eq 1 c, one_mul]
  have z := ((series_cancel r 1 (by decide)).right A).flip.add (Agree.same ((1-X^c)*L))
  rw [one_mul] at z
  refine Agree.next (Agree.of_eq ?_) z
  unfold A L
  ring

theorem pay_positive (r m b h i : ℕ) (hb : b ≤ m) (hh : 0 < h) :
    PositiveOver r (qPoch h) (plusG m h b i - minusG m h b i) := by
  have a := (one_shift r m b (cost m h i) hb).scale
    (pos_mul (pos_x (power m h i)) (rect_good (m+b-1) i))
  have e : plusG m h b i - minusG m h b i =
       X^(power m h i) * rect (m+b-1) i *
        (highG m b - X^(cost m h i)*lowG m b) := by
    unfold plusG minusG
    rw [pow_add]
    ring
  rw [e]
  exact a.more hh

/-- Product of factors in P(k) after the first h. -/
def band (k h : ℕ) := qbinom k h * qPoch (k-h)

theorem band_cancel {k h : ℕ} (hh : h ≤ k) :
    band k h * qPoch h = qPoch k := by
  rw [band, mul_assoc, mul_comm (qPoch _), qFactor hh]

theorem band_next {k h : ℕ} (hh : h < k) : band k (h+1) * (1-X^(h+1)) = band k h := by
  apply mul_right_cancel₀ (poch_ne h)
  rw [mul_assoc, mul_comm (1-X^(h+1)), ← poch_end, band_cancel hh, band_cancel hh.le]

def finalSum (m k r : ℕ) :=
  ∑ h ∈ range (k+1), band k h * side m h (k-h) r

theorem final_good (r m k : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    PositiveOver r (qPoch m) (finalSum m k r) := by
  apply PositiveOver.more _ hm
  apply combine
  intro h hh
  have hh' : h ≤ k := Nat.le_of_lt_succ (mem_range.mp hh)
  have ss : PositiveOver r (qPoch h) (side m h (k-h) r) := by
    cases h with
    | zero =>
      rw [Nat.sub_zero]
      refine ⟨_, ?_, pay_zero m k r hk hm⟩
      rw [poch_zero, one_mul]
      exact Agree.same _
    | succ h =>
      apply combine
      intro i _
      exact pay_positive _ _ _ _ _ (by omega) (by omega)
  obtain ⟨g,e,t⟩ := ss
  refine ⟨g, ?_, t⟩
  have s := e.left (band k h)
  rw [← mul_assoc, band_cancel hh'] at s
  exact s

/-- A rectangle supplies the truncated inverse of the finite product. -/
theorem inverse_rect (r m : ℕ) :
    Agree r (qbinom (m+r) m * qPoch m) 1 := by
  rw [q_cancel]
  have z (l : ℕ) (hl : l ≤ m) :
      Agree r (∏ i ∈ range l, (1-X^(m+r-i))) 1 := by
    induction l with
    | zero => rw [prod_range_zero]; exact Agree.same _
    | succ l ih =>
      rw [prod_range_succ]
      have h := (ih (by omega)).mul (ignore_high (by omega : r < m+r-l))
      rw [mul_one] at h
      exact h
  exact z m le_rfl

theorem Agree.remove (m : ℕ) (a : Agree r (qPoch m * f) (qPoch m * g)) :
    Agree r f g := by
  have e := inverse_rect r m
  have h := a.left (qbinom (m+r) m)
  rw [← mul_assoc, ← mul_assoc] at h
  have z := ((e.right f).flip.next h).next (e.right g)
  rwa [one_mul, one_mul] at z

theorem conclude (r m k : ℕ) (hk : 0 < k) (hm : k ≤ m)
    (a : Agree r (qPoch m * f) (finalSum m k r)) : 0 ≤ f.coeff r := by
  obtain ⟨g,h,t⟩ := final_good r m k hk hm
  rw [Agree.remove m (a.next h) r le_rfl]
  exact t r le_rfl

/-- Translating the index has no effect if all terms moved across an
endpoint vanish through the required degree. -/
theorem move_index (r a : ℕ) (F : ℕ → ℤ[X]) (lo : ∀ i < a, F i = 0)
    (hi : ∀ i, r < i → Agree r (F i) 0) :
    Agree r (∑ i ∈ range (r+1), F i) (∑ i ∈ range (r+1), F (a+i)) := by
  have e := sum_range_add F a (r+1)
  have z : (∑ i ∈ range a, F i) = 0 := sum_eq_zero fun i h => lo _ (mem_range.mp h)
  rw [z, zero_add, Nat.add_comm a, sum_range_add] at e
  have t := agree_sum (r:=r) (range a) (fun i => F (r+1+i)) (fun _ => 0)
    (fun i _ => hi _ (by omega))
  rw [sum_const_zero] at t
  rw [← e]
  have u := (Agree.same (∑ i ∈ range (r+1), F i)).add t
  rw [add_zero] at u
  exact u.flip

/-- Truncated multiset series, with w+1 consecutive allowed parts. -/
def roll (v w r : ℕ) := ∑ i ∈ range (r+1), X^(v*i) * rect w i

theorem roll_step (r v w : ℕ) (hv : 0 < v) :
    Agree r ((1-X^(v+w+1))*roll v (w+1) r) (roll v w r) := by
  let F (i : ℕ) := X^(v*i) * (rect (w+1) i - rect w i)
  have z (i : ℕ) (hi : i < 1) : F i = 0 := by
    simp [F, show i=0 by omega, rect_zero]
  have h (i : ℕ) (hi : r < i) : Agree r (F i) 0 := high_power (by nlinarith : r < v*i) _
  have s := move_index r 1 F z h
  have left : (∑ i ∈ range (r+1), F i) = roll v (w+1) r - roll v w r := by
    simp only [F, roll, mul_sub, sum_sub_distrib]
  have right : (∑ i ∈ range (r+1), F (1+i)) = X^(v+w+1)*roll v (w+1) r := by
    rw [roll, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold F
    rw [Nat.add_comm 1 i, rect_wide, add_sub_cancel_left, Nat.mul_succ, pow_add]
    ring
  rw [left,right] at s
  intro n hn
  have t := s n hn
  rw [coeff_sub] at t
  rw [sub_mul, one_mul, coeff_sub, ← t]
  ring

theorem roll_base (r v : ℕ) : roll v 0 r = series v (r+1) := by
  apply sum_congr rfl
  intro i _
  rw [rect, Nat.zero_add, OMA.R_mo_85863_R1.diag, mul_one, pow_mul]

/-- Beta sum in the polynomial ring, after clearing the denominator. -/
theorem roll_eval (r v w : ℕ) (hv : 0 < v) :
    Agree r (qPoch (v+w) * ((1-X^v)*roll v w r)) (qPoch v) := by
  induction w with
  | zero =>
    rw [Nat.add_zero, roll_base]
    have h := (series_cancel r v hv).left (qPoch v)
    rwa [mul_one] at h
  | succ w ih =>
    rw [← Nat.add_assoc, poch_end, mul_assoc,
      mul_left_comm (1-X^(v+w+1))]
    exact (((roll_step r v w hv).left _).left _).next ih

def tailG (i a : ℕ) := qbinom i a * qPoch a

theorem clear_tail (m a : ℕ) : qPoch m * tailG (m+a) a = qPoch (m+a) := by
  have e := qFactor (Nat.le_add_left a m)
  rw [Nat.add_sub_cancel] at e
  rw [tailG, mul_comm, mul_assoc]
  exact e

theorem beta_one (r m a : ℕ) (hm : 0 < m) :
    Agree r (qPoch m * ((tailG (m+a) a)^2 * qbinom (2*m+2*a+r) (2*m+2*a)))
      (tailG (m+a) a * ((1-X^(m+a))*roll (m+a) (m+a) r)) := by
  rw [show 2*m+2*a=(m+a)+(m+a) by omega]
  apply Agree.remove (m+a+(m+a))
  let v := m+a
  let P := qPoch (v+v)
  let A := tailG (m+a) a
  let J := qbinom (v+v+r) (v+v)
  have eq : P*(qPoch m*(A^2*J)) = A*(qPoch v*(J*P)) := by
    have hc : qPoch v = qPoch m*A := (clear_tail m a).symm
    rw [hc]
    ring
  rw [eq, mul_left_comm _ (tailG (m+a) a)]
  have l := (inverse_rect r (v+v)).left (qPoch v)
  rw [mul_one] at l
  exact (l.next (roll_eval r v v (by unfold v; omega)).flip).left A

/-- Numerator of the single sum, at the truncation in the statement. -/
def startFactor (m k a : ℕ) : ℤ[X] :=
  (-1)^a * X^(a*(2*m+a)+a.choose 2) * qbinom k a

def kernel (m k r : ℕ) : ℤ[X] := ∑ a ∈ range (k+1),
  startFactor m k a * (tailG (m+a) a)^2 * qbinom (2*m+2*a+r) (2*m+2*a)

def piece (i k s a : ℕ) : ℤ[X] :=
  (-1)^a * X^(a.choose 2 + s*a) * qbinom k a * tailG i a

def pieces (i k s : ℕ) := ∑ a ∈ range (k+1), piece i k s a

def column (m k i a : ℕ) :=
  X^(m*i) * rect m i * (piece i k (m+i) a - X^m * piece i k (m+i+1) a)

theorem tail_change (m a j : ℕ) :
    rect m (a+j) * tailG (a+j) a = tailG (m+a) a * rect (m+a) j := by
  have f := qFlag (B:=m+(a+j)) (Nat.le_add_left j a)
  have e := gaussian_complement (Nat.le_add_left j a)
  rw [Nat.add_sub_cancel] at e
  rw [← e, show m+(a+j)-j=m+a by omega, Nat.add_sub_cancel,
      ← Nat.add_assoc] at f
  unfold rect tailG
  rw [← mul_assoc, ← Nat.add_assoc, f]
  ring

theorem col_change (m k a j : ℕ) :
    column m k (a+j) a = startFactor m k a * (tailG (m+a) a *
      ((1-X^(m+a)) * (X^((m+a)*j) * rect (m+a) j))) := by
  have e := tail_change m a j
  unfold column piece startFactor
  have u : m*(a+j)+(a.choose 2+(m+(a+j))*a) =
      a*(2*m+a)+a.choose 2+(m+a)*j := by ring
  have v : m*(a+j)+m+(a.choose 2+(m+(a+j)+1)*a) =
      a*(2*m+a)+a.choose 2+(m+a)+(m+a)*j := by ring
  calc
    _ = (-1:ℤ[X])^a * qbinom k a *
          (rect m (a+j) * tailG (a+j) a) *
          (X^(m*(a+j)+(a.choose 2+(m+(a+j))*a)) -
            X^(m*(a+j)+m+(a.choose 2+(m+(a+j)+1)*a))) := by
      simp only [pow_add]
      ring
    _ = _ := by
      rw [e, u, v]
      simp only [pow_add]
      ring

theorem sum_col (r m k a : ℕ) (hm : 0 < m) :
    Agree r (qPoch m * (startFactor m k a * (tailG (m+a) a)^2 *
             qbinom (2*m+2*a+r) (2*m+2*a)))
      (∑ i ∈ range (r+1), column m k i a) := by
  have lo (i : ℕ) (hi : i < a) : column m k i a = 0 := by
    simp [column, piece, tailG, qzero hi]
  have hi (i : ℕ) (hi : r < i) : Agree r (column m k i a) 0 := by
    rw [column, mul_assoc]
    exact high_power (by nlinarith : r < m*i) _
  have s := move_index r a (fun i => column m k i a) lo hi
  simp only [col_change] at s
  rw [mul_assoc (startFactor m k a), mul_left_comm (qPoch m)]
  have t := (beta_one r m a hm).left (startFactor m k a)
  simp only [roll, mul_sum] at t
  exact t.next s.flip

def afterBeta (m k r : ℕ) := ∑ i ∈ range (r+1),
  X^(m*i)*rect m i * (pieces i k (m+i) - X^m * pieces i k (m+i+1))

theorem use_beta (r m k : ℕ) (hm : 0 < m) :
    Agree r (qPoch m * kernel m k r) (afterBeta m k r) := by
  have e : afterBeta m k r =
      ∑ a ∈ range (k+1), ∑ i ∈ range (r+1), column m k i a := by
    unfold afterBeta pieces column
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_comm
  rw [e, kernel, mul_sum]
  exact agree_sum _ _ _ (fun a _ => sum_col r m k a hm)

/-- Sum Pascal's rule against a weight which may depend on the top
index. Both endpoints are included. -/
theorem sum_pascal (k : ℕ) (f : ℕ → ℤ[X]) :
    (∑ a ∈ range (k+1+1), qbinom (k+1) a * f a) =
      ∑ a ∈ range (k+1), qbinom k a * (X^a * f a + f (a+1)) := by
  let G (a : ℕ) := qbinom k a * (X^a*f a)
  have e := sum_range_succ' G (k+1)
  rw [sum_range_succ G (k+1)] at e
  have g : G (k+1) = 0 := by simp [G, qzero (show k<k+1 by omega)]
  rw [g, add_zero] at e
  have s (a : ℕ) : qbinom (k+1) (a+1)*f (a+1) =
      G (a+1) + qbinom k a * f (a+1) := by
    rw [recG]
    unfold G
    ring
  rw [sum_range_succ']
  simp only [s, sum_add_distrib, mul_add (qbinom k _)]
  rw [e]
  simp [G, first, add_comm, add_left_comm]

theorem tail_step (i a : ℕ) :
    X^a * tailG i (a+1) = (X^a-X^i)*tailG i a := by
  by_cases h : a ≤ i
  · have t : tailG i (a+1) = tailG i a * (1-X^(i-a)) := by
      simp only [tailG, q_cancel, prod_range_succ]
    rw [t]
    have e : X^a*(1-X^(i-a)) = (X^a-X^i : ℤ[X]) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h]
    rw [← e]
    ring
  · simp [tailG, qzero (by omega : i < a+1), qzero (by omega : i < a)]

def letter (i s a : ℕ) : ℤ[X] := (-1)^a * X^(a.choose 2 + s*a) * tailG i a

theorem letter_eq (i s a : ℕ) :
    X^a * letter i s a + letter i s (a+1) =
      X^(s+i)*letter i s a + (1-X^s)*letter i (s+1) a := by
  have e : (a+1).choose 2 + s*(a+1) = a.choose 2 + s*a + s + a := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  have e' : a.choose 2 + (s+1)*a = a.choose 2 + s*a + a := by ring
  unfold letter
  rw [e, e', pow_succ (-1:ℤ[X]), pow_add _ (a.choose 2 + s*a + s),
    mul_assoc ((-1:ℤ[X])^a * -1), mul_assoc _ (X^a), tail_step]
  simp only [pow_add]
  ring

theorem pieces_step (i k s : ℕ) :
    pieces i (k+1) s = X^(s+i)*pieces i k s + (1-X^s)*pieces i k (s+1) := by
  have e (k s : ℕ) :
      pieces i k s = ∑ a ∈ range (k+1), qbinom k a * letter i s a := by
    apply sum_congr rfl
    intro a _
    unfold piece letter
    ring
  rw [e, e k, e k (s+1), sum_pascal, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [letter_eq]
  ring

def shortProduct (s b : ℕ) := tailG (s+b-1) b

theorem short_next (s b : ℕ) :
    shortProduct s (b+1) = (1-X^s) * shortProduct (s+1) b := by
  unfold shortProduct tailG
  rw [show s+(b+1)-1=s+b by omega, show s+1+b-1=s+b by omega, q_cancel, q_cancel,
    prod_range_succ, Nat.add_sub_cancel, mul_comm]

def word (i k s h : ℕ) : ℤ[X] := X^((s+i)*h) * shortProduct s (k-h)

def words (i k s : ℕ) := ∑ h ∈ range (k+1), qbinom k h * word i k s h

theorem words_step (i k s : ℕ) :
    words i (k+1) s = X^(s+i)*words i k s + (1-X^s)*words i k (s+1) := by
  unfold words
  rw [sum_pascal, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  have hh' := mem_range.mp hh
  unfold word
  rw [show k+1-h=k-h+1 by omega, Nat.succ_sub_succ_eq_sub, short_next,
    show (s+1+i)*h=(s+i)*h+h by ring, Nat.mul_succ, pow_add, pow_add]
  ring

/-- Two descriptions of the same polynomial by Pascal recurrence. -/
theorem pieces_eq_words (i k s : ℕ) : pieces i k s = words i k s := by
  induction k generalizing s with
  | zero => simp [pieces, words, piece, word, shortProduct, tailG, first, poch_zero]
  | succ k ih => rw [pieces_step, words_step, ih, ih]

theorem words_term (i k s h : ℕ) :
    qbinom k h * word i k s h =
    X^((s+i)*h) * band k h * highG s (k-h) := by
  unfold word band highG shortProduct tailG
  ring

/-- Exponent before matching two consecutive i terms. -/
def startPower (m h i : ℕ) := m*i+(m+2*i)*h

def lhsG (m h b i : ℕ) : ℤ[X] :=
  X^(startPower m h i) * rect m i * highG (m+i) b

def rhsG (m h b i : ℕ) : ℤ[X] :=
  X^(startPower m h i + m+h) * rect m i * highG (m+i+1) b

def afterPascal (m k r : ℕ) := ∑ h ∈ range (k+1),
  band k h * ∑ i ∈ range (r+1), (lhsG m h (k-h) i - rhsG m h (k-h) i)

theorem use_pascal (r m k : ℕ) : afterBeta m k r = afterPascal m k r := by
  unfold afterBeta afterPascal
  simp only [pieces_eq_words, words, words_term, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro i _
  unfold lhsG rhsG startPower
  ring

/-- Choose disjoint sets of sizes a and b in either order. -/
theorem disjointG (n a b : ℕ) :
    qbinom n a * qbinom (n-a) b = qbinom n b * qbinom (n-b) a := by
  have ha := qFlag (B:=n) (Nat.le_add_right a b)
  have hb := qFlag (B:=n) (Nat.le_add_left b a)
  have e := gaussian_complement (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at ha e
  rw [Nat.add_sub_cancel, e] at hb
  exact ha.symm.trans hb

theorem flag_plus (m i b : ℕ) (hm : 0 < m) :
    qbinom (m+i) (i+1) * highG (m+(i+1)) b =
      highG m b * rect (m+b-1) (i+1) := by
  have e := disjointG (m+i+b) b (i+1)
  rw [Nat.add_sub_cancel, show m+i+b-(i+1)=m+b-1 by omega] at e
  unfold highG rect
  rw [show m+(i+1)+b-1=m+i+b by omega, show m+b-1+(i+1)=m+i+b by omega,
    mul_comm, e, mul_comm]

theorem flag_minus (m i b : ℕ) :
    rect m i * highG (m+i+1) b =
      lowG m (b+1) * rect (m+(b+1)-1) i := by
  have e := disjointG (m+i+b) b i
  rw [Nat.add_sub_cancel, show m+i+b-i=m+b by omega] at e
  unfold rect highG
  rw [lowG, show m+i+1+b-1=m+i+b by omega, show m+(b+1)-1+i=m+i+b by omega,
    mul_comm, e, mul_comm]

/-- Difference moved from i+1 to i in the first cancellation. -/
def carryG (m h b i : ℕ) : ℤ[X] :=
  X^(startPower m h i + m+h) * (1-X^h) * rect m i * highG (m+i+1) b

theorem shift_i (m h b i : ℕ) (hm : 0 < m) :
    lhsG m h b (i+1) - plusG m h b (i+1) =
    rhsG m h b i - carryG m h b i := by
  unfold lhsG plusG rhsG carryG
  have e : power m h (i+1) = startPower m h (i+1)+(i+1) := by
    unfold power startPower
    ring
  have d : startPower m h (i+1) = startPower m h i + m+h+h := by
    unfold startPower
    ring
  rw [mul_assoc (X^(power m h (i+1))), ← flag_plus m i b hm, rect_up, e, d,
    show m+(i+1)=m+i+1 by omega]
  simp only [pow_add]
  ring

theorem sum_i (r m h b : ℕ) (hm : 0 < m) :
    Agree r (∑ i ∈ range (r+1), (lhsG m h b i - rhsG m h b i))
      (∑ i ∈ range (r+1), (plusG m h b i - carryG m h b i)) := by
  let F (i : ℕ) := lhsG m h b i - plusG m h b i
  have lo (i : ℕ) (hi : i < 1) : F i = 0 := by
    simp [F, show i=0 by omega, lhsG, plusG, rect_zero, startPower, power]
  have hi (i : ℕ) (hi : r < i) : Agree r (F i) 0 := by
    have a : Agree r (lhsG m h b i) 0 := by
      rw [lhsG, mul_assoc]
      exact high_power (by unfold startPower; nlinarith : r < startPower m h i) _
    have c : Agree r (plusG m h b i) 0 := by
      rw [plusG, mul_assoc]
      exact high_power (by unfold power; nlinarith : r < power m h i) _
    have t := a.sub c
    rw [sub_zero] at t
    exact t
  have t := move_index r 1 F lo hi
  have e (i : ℕ) : F (1+i) = rhsG m h b i - carryG m h b i := by
    rw [Nat.add_comm 1 i]
    exact shift_i _ _ _ _ hm
  simp only [e] at t
  simp only [F, sum_sub_distrib] at t
  intro n hn
  have z := t n hn
  simp only [sum_sub_distrib, coeff_sub] at z ⊢
  linarith

theorem shift_h (m k i h : ℕ) (hh : h < k) :
    band k (h+1) * carryG m (h+1) (k-(h+1)) i =
    band k h * minusG m h (k-h) i := by
  let b := k-(h+1)
  have he : k-h=b+1 := by unfold b; omega
  have e : startPower m (h+1) i + m+(h+1) = power m h i + cost m h i := by
    unfold startPower power cost
    ring
  unfold carryG minusG
  rw [e, he, mul_assoc _ (rect m i), flag_minus m i b]
  rw [← band_next hh]
  ring

theorem sum_h (r m k : ℕ) :
    (∑ h ∈ range (k+1), band k h * ∑ i ∈ range (r+1), carryG m h (k-h) i) =
     ∑ h ∈ range (k+1), band k h * ∑ i ∈ range (r+1), minusG m h (k-h) i := by
  have lead : band k 0 * (∑ i ∈ range (r+1), carryG m 0 (k-0) i) = 0 := by
    simp [carryG]
  have last : band k k * (∑ i ∈ range (r+1), minusG m k (k-k) i) = 0 := by
    simp [minusG, lowG]
  rw [sum_range_succ', lead, sum_range_succ (fun h => band k h *
    ∑ i ∈ range (r+1), minusG m h (k-h) i) k, last]
  apply congrArg (· + 0)
  apply sum_congr rfl
  intro h hh
  rw [mul_sum, mul_sum]
  exact sum_congr rfl (fun i _ => shift_h m k i h (mem_range.mp hh))

theorem use_shifts (r m k : ℕ) (hm : 0 < m) :
    Agree r (afterPascal m k r) (finalSum m k r) := by
  have e : finalSum m k r =
      ∑ h ∈ range (k+1), band k h *
        ∑ i ∈ range (r+1), (plusG m h (k-h) i - carryG m h (k-h) i) := by
    simp only [finalSum, side, sum_sub_distrib, mul_sub, sum_h]
  rw [e]
  apply agree_sum
  intro h _
  exact (sum_i r m h (k-h) hm).left (band k h)

/-- Positivity of the finite form of the stable series. -/
theorem stable_positive : OMA.R_mo_85863_R1_H2_R1.H1 := by
  intro m k r hk hm
  have hm' : 0 < m := hk.trans_le hm
  change 0 ≤ (kernel m k r).coeff r
  apply conclude r m k hk hm
  have e := use_beta r m k hm'
  rw [use_pascal] at e
  exact e.next (use_shifts r m k hm')

end StableSums
end

theorem OMA.solution : OMA.R_mo_85863_R1_H2_R1.H1 :=
  StableSums.stable_positive
