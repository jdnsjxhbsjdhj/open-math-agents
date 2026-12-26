import OMAReductions.R_mo_462058_R2_H3_R1

-- Reduction mo-462058.R2.H3.R1.H1.R1 of step mo-462058.R2.H3.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Two layers in the quarter-plane walk problem

GSofer's question (https://mathoverflow.net/questions/462058), formalized
by Brean0. This follows the squared-binomial approach of Timothy Chow and
domotorp, the radius-14 collision of follperson and the next-layer tests
of vavo. See #363950 and the Gram identity of @a458312 in #362018.

Fold both symmetric rows, dividing a central coefficient by two.
For d ≤ 44 check the two equations together in the kernel. At larger d
the first and last nonzero folded indices l,c obey
  d-l divides lcm(l+1,...,c), and c divides lcm(d-c+1,...,d-l).
In particular a nontrivial support spans at least three places.

For three consecutive places clear both binomial ratios. H1 isolates
the classical Pythagorean and weighted patterns treated by F. Luca
and L. Szalay. The row-62 exception is excluded here from the second
equation by modular arithmetic. H2 concerns wider support, and H3
retains the second equation for the other signed patterns. For example,
row 254 contains a triple proportional to 7,8,9, giving a first-layer
relation with coefficients -2,-1,2.

References for H1 (the classification is an explicit hypothesis):
https://www.fq.math.ca/Scanned/40-1/luca.pdf
https://real.mtak.hu/142351/1/AAPASM_30_from173to177.pdf
-/

namespace OMA.R_mo_462058_R2_H3_R1_H1_R1
open Finset

theorem interval_divides (a b L : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → i ∣ L) : a * b.choose a ∣ L := by
  induction gap : b - a generalizing a b with
  | zero =>
    have e : b = a := by omega
    subst b
    simpa using h a le_rfl le_rfl
  | succ k ih =>
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    obtain ⟨x, ex⟩ := ih a b ha (by omega) (fun i l u => h i l (by omega)) (by omega)
    obtain ⟨y, ey⟩ := ih (a+1) (b+1) (by omega) (by omega)
      (fun i l u => h i (by omega) u) (by omega)
    refine ⟨x - y, Nat.eq_of_mul_eq_mul_left (show 0 < b+1-a by omega) ?_⟩
    have key : (b+1-a) * (a * (b+1).choose a) = a * ((b+1) * b.choose a) := by
      rw [mul_left_comm, mul_comm (b+1-a), ← Nat.choose_mul_succ_eq b a, mul_comm _ (b+1)]
    rw [Nat.sub_mul, ← mul_assoc, key, Nat.mul_sub]
    congr 1
    · rw [ex]
      ring
    · rw [ey, Nat.add_one_mul_choose_eq]
      ring

open Finset

theorem fold_sum (d : ℕ) (a W : ℕ → ℤ) (symm : ∀ i ≤ d, a (d-i) = a i)
    (ws : ∀ i ≤ d, W (d-i) = W i) (center : ∀ i, 2*i = d → 2 ∣ a i) :
    (∑ i ∈ range (d+1), a i * W i) =
      2 * (∑ i ∈ range (d/2+1), (if 2*i=d then a i/2 else a i) * W i) := by
  let f (i : ℕ) := if 2*i ≤ d then (if 2*i=d then a i/2 else a i) * W i else 0
  have hf : (∑ i ∈ range (d+1), f i) =
      ∑ i ∈ range (d/2+1), (if 2*i=d then a i/2 else a i) * W i := by
    have sub : range (d/2+1) ⊆ range (d+1) := range_mono (by omega)
    rw [← sum_subset sub (f := f) (by
      intro i _ hi
      rw [mem_range] at hi
      exact if_neg (by omega))]
    exact sum_congr rfl fun i hi => if_pos (by have := mem_range.mp hi; omega)
  rw [← hf, two_mul]
  conv_rhs => rhs; rw [← sum_range_reflect f (d+1)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel]
  rcases lt_trichotomy (2*i) d with h | h | h
  · simp [f, h.le, h.ne, show ¬ 2*(d-i) ≤ d by omega]
  · have e : a i/2 + a i/2 = a i := by have := center i h; omega
    rw [show d-i=i by omega]
    simp only [f, h, le_refl, if_true, ← add_mul, e]
  · simp [f, not_le.mpr h, show 2*(d-i) ≤ d by omega, show 2*(d-i) ≠ d by omega,
      symm i hid, ws i hid]

namespace RowSearch
open Finset

/- The first two layers suffice at small radii, even allowing either
central coefficient to have the full range from −2 to 2. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem finite_case (d : ℕ) (a b : ℕ → ℤ) (hd : d ≤ 44)
    (ha : ∀ i ≤ d/2, |a i| ≤ 2) (hb : ∀ i ≤ (d+1)/2, |b i| ≤ 2)
    (ne : ∃ i ≤ d/2, a i ≠ 0)
    (eq : (∑ i ∈ range (d/2+1), a i * (d.choose i : ℤ)^2) = 0) :
    (∑ i ∈ range (d/2+1), a i * (2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i))) +
    (∑ i ∈ range ((d+1)/2+1), b i * ((d+1).choose i : ℤ)^2) ≠ 0 := by
  -- Process indices in decreasing order. The unused prefix must still
  -- be able to cancel the partial total x. The same coefficient also
  -- contributes to y, the amount passed to the next layer.
  let room := fun w : ℕ → ℤ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun i h => h + 2 * (w i).natAbs)
  let scan := fun (w v : ℕ → ℤ) (finish : ℤ → Bool → Bool) =>
    Nat.rec (motive := fun _ => ℤ → ℤ → Bool → Bool)
      (fun x y z => (x != 0) || finish y z)
      (fun i next x y z =>
        let branch := fun k : ℤ =>
          let u : ℤ := x + k * w i
          (!Nat.ble u.natAbs (room w i)) || next u (y + k * v i) (z || (k != 0))
        branch (-2) && branch (-1) && branch 0 && branch 1 && branch 2)
  have cap (w c : ℕ → ℤ) (n : ℕ) (hc : ∀ i < n, |c i| ≤ 2) :
      (∑ i ∈ range n, c i * w i).natAbs ≤ room w n := by
    induction n with
    | zero => simp [room]
    | succ n ih =>
      rw [sum_range_succ]
      change _ ≤ room w n + 2 * (w n).natAbs
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add
        (ih fun i hi => hc i (by omega)) ?_)
      rw [Int.natAbs_mul]
      have := abs_le.mp (hc n (by omega))
      exact Nat.mul_le_mul_right _ (by omega)
  -- If the row really cancels x then the corresponding branch cannot
  -- be pruned. A nonzero row sets the flag before the continuation runs.
  have sound (w v : ℕ → ℤ) (finish : ℤ → Bool → Bool)
      (c : ℕ → ℤ) (n : ℕ) (hc : ∀ i < n, |c i| ≤ 2)
      (x y : ℤ) (z : Bool) (ok : scan w v finish n x y z = true)
      (cancel : x + (∑ i ∈ range n, c i * w i) = 0)
      (nz : z = true ∨ ∃ i < n, c i ≠ 0) :
      finish (y + ∑ i ∈ range n, c i * v i) true = true := by
    induction n generalizing x y z with
    | zero =>
      simp only [range_zero, sum_empty, add_zero] at cancel ⊢
      simp at nz
      subst x z
      exact ok
    | succ n ih =>
      let branch := fun k : ℤ =>
        (!Nat.ble (x + k * w n).natAbs (room w n)) ||
          scan w v finish n (x + k * w n) (y + k * v n) (z || (k != 0))
      change (branch (-2) && branch (-1) && branch 0 && branch 1 && branch 2) = true at ok
      have hit : branch (c n) = true := by
        simp only [Bool.and_eq_true] at ok
        have := abs_le.mp (hc n (by omega))
        have choices : c n = -2 ∨ c n = -1 ∨ c n = 0 ∨ c n = 1 ∨ c n = 2 := by omega
        rcases choices with e | e | e | e | e <;> rw [e] <;> tauto
      have hc' : ∀ i < n, |c i| ≤ 2 := fun i hi => hc i (by omega)
      rw [sum_range_succ] at cancel
      have res : x + c n * w n = -(∑ i ∈ range n, c i * w i) := by omega
      have keep : (x + c n * w n).natAbs ≤ room w n := by
        rw [res, Int.natAbs_neg]
        exact cap w c n hc'
      simp only [branch, Nat.ble_eq_true_of_le keep, Bool.not_true, Bool.false_or] at hit
      rw [sum_range_succ, add_comm (∑ i ∈ range n, c i * v i), ← add_assoc]
      apply ih hc' _ _ _ hit (by omega)
      rcases nz with e | ⟨i, hi, e⟩
      · left; simp [e]
      · rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
        · subst i; left; simp [e]
        · exact Or.inr ⟨i, h, e⟩
  -- The second scan has no nonzero requirement, so its flag starts true.
  let check := fun d : ℕ =>
    let w := fun d i : ℕ => (Nat.fast_choose d i : ℤ)^2
    let v := fun i : ℕ => 2 * (Nat.fast_choose d i : ℤ) *
      (((i : ℤ)+1) * Nat.fast_choose (d+2) (d-i) + (((d-i : ℕ) : ℤ)+1) * Nat.fast_choose (d+2) i)
    let finish := fun (y : ℤ) (z : Bool) => (!z) ||
      scan (w (d+1)) (fun _ => 0) (fun _ _ => false) ((d+1)/2+1) y 0 true
    scan (w d) v finish (d/2+1) 0 0 false
  have table : ∀ i : Fin 45, check i.val = true := by
    unfold check scan room
    decide +kernel
  intro fail
  rw [Nat.choose_eq_fast_choose] at eq fail
  let w := fun i j : ℕ => (Nat.fast_choose i j : ℤ)^2
  let v := fun i : ℕ => 2 * (Nat.fast_choose d i : ℤ) *
      (((i : ℤ)+1) * Nat.fast_choose (d+2) (d-i) + (((d-i : ℕ) : ℤ)+1) * Nat.fast_choose (d+2) i)
  let finish := fun (y : ℤ) (z : Bool) => (!z) ||
      scan (w (d+1)) (fun _ => 0) (fun _ _ => false) ((d+1)/2+1) y 0 true
  have first := sound (w d) v finish a (d/2+1) (fun i h => ha i (by omega))
    0 0 false (table ⟨d, by omega⟩) (by rw [zero_add]; exact eq)
    (Or.inr (by simpa using ne))
  rw [zero_add] at first
  have second := sound (w (d+1)) (fun _ => 0) (fun _ _ => false) b ((d+1)/2+1)
    (fun i h => hb i (by omega)) (∑ i ∈ range (d/2+1), a i * v i) 0 true first fail (Or.inl rfl)
  contradiction

end RowSearch

open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem special62 (b : ℕ → ℤ) (hb : ∀ i ≤ 31, |b i| ≤ 2) (k : ℤ) (hk : k ≠ 0)
    (hbound : |k| ≤ 2) :
    k * 577582860037702504535991998405493568 +
      (∑ i ∈ range 32, b i * ((63 : ℕ).choose i : ℤ)^2) ≠ 0 := by
  intro eq
  have red (p : ℤ) : p ∣ k * (577582860037702504535991998405493568 % p) +
      (∑ i ∈ range 32, b i * (((63 : ℕ).choose i : ℤ)^2 % p)) := by
    apply Int.modEq_zero_iff_dvd.mp
    rw [← eq]
    refine ((Int.mod_modEq _ _).mul_left k).add ?_
    exact Int.ModEq.sum fun i _ => (Int.mod_modEq _ _).mul_left (b i)
  norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial,
    Nat.factorial] at red
  have h61 := red 3721
  have h31 := red 961
  have h59 := red 3481
  have h29 := red 841
  norm_num at h61 h31 h59 h29
  clear eq red
  have bounds (i : ℕ) (h : i ≤ 31) := abs_le.mp (hb i h)
  have h0 := bounds 0 (by decide)
  have h1 := bounds 1 (by decide)
  obtain ⟨l2, u2⟩ := bounds 2 (by decide)
  have low : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
    clear h31 h59 h29
    obtain ⟨t, ht⟩ := h61
    have et : t = 0 := by omega
    rw [et] at ht
    interval_cases b 2 <;> omega
  obtain ⟨e0, e1, e2⟩ := low
  have h3 := bounds 3 (by decide)
  obtain ⟨l4, u4⟩ := bounds 4 (by decide)
  have h5 := bounds 5 (by decide)
  have h'31 := bounds 31 (by decide)
  have h'29 := bounds 29 (by decide)
  have h30 := bounds 30 (by decide)
  simp [e0, e1, e2] at h31 h59 h29
  clear h61
  have e31 : b 31 = 0 := by
    clear h59 h29
    obtain ⟨t, ht⟩ := h31
    have : t = 0 := by omega
    omega
  have mid : b 3 = 0 ∧ b 4 = 0 := by
    clear h29 h31
    obtain ⟨t, ht⟩ := h59
    have et : t = 0 := by omega
    rw [et] at ht
    interval_cases b 4 <;> omega
  obtain ⟨e3, e4⟩ := mid
  simp [e3, e4, e31] at h29
  have scaled : 841 ∣ 174*k + 37*b 5 + 3*b 29 - 41*b 30 := by
    obtain ⟨t, ht⟩ := h29
    refine ⟨385*t - (106*k + 173*b 5 + 347*b 29 + 6*b 30), ?_⟩
    linear_combination 385 * ht
  clear h31 h59 h29
  have := abs_le.mp hbound
  obtain ⟨t, ht⟩ := scaled
  have : t = 0 := by omega
  omega

open Finset

/-- Three consecutive places after clearing the two binomial ratios.
Here m = l+1, n = d-l. The exceptional triple is proportional to 3,4,5. -/
def H1 : Prop := ∀ (m n : ℕ) (x y z : ℤ),
  1 ≤ m → m+3 ≤ n → 45 ≤ m+n-1 →
  n ∣ m*(m+1) → m+1 ∣ n*(n-1) →
  |x| ≤ 2 → |y| ≤ 2 → |z| ≤ 2 → x ≠ 0 → z ≠ 0 →
  ((x = -z ∧ y = -z) ∨ (x = -z ∧ y = -2*z) ∨ (x = -2*z ∧ y = -z)) →
  x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0 →
  m = 27 ∧ n = 36 ∧ x = y ∧ z = -x

/-- Wider supports in a single half of each row, with necessary
divisibility conditions at both ends of the support. -/
def H2 : Prop := ∀ (d l c : ℕ) (a b : ℕ → ℤ),
  45 ≤ d → l+3 ≤ c → c ≤ d/2 → d < 3*c →
  a l ≠ 0 → a c ≠ 0 → (∀ i ≤ d/2, a i ≠ 0 → l ≤ i ∧ i ≤ c) →
  ((∀ L : ℕ, (∀ j, l < j → j ≤ c → j ∣ L) → d-l ∣ L) ∧
      (∀ L : ℕ, (∀ j, d-c < j → j ≤ d-l → j ∣ L) → c ∣ L)) →
  (∀ i ≤ d/2, |a i| ≤ 2) → (∀ i ≤ (d+1)/2, |b i| ≤ 2) →
  (∀ i, 2*i = d → |a i| ≤ 1) → (∀ i, 2*i = d+1 → |b i| ≤ 1) →
  (∑ i ∈ range (d/2+1), a i * (d.choose i : ℤ)^2) = 0 →
  (∑ i ∈ range (d/2+1), a i * (2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i))) +
    (∑ i ∈ range ((d+1)/2+1), b i * ((d+1).choose i : ℤ)^2) ≠ 0

/-- Other signed triples still have to pass the next layer. Here the
three polynomial terms alone may cancel, e.g. at row 254. -/
def H3 : Prop := ∀ (d l : ℕ) (x y z : ℤ) (b : ℕ → ℤ),
  45 ≤ d → l+2 ≤ d/2 → d < 3*(l+2) →
  |x| ≤ 2 → |y| ≤ 2 → |z| ≤ 2 → x ≠ 0 → z ≠ 0 →
  ¬ ((x = -z ∧ y = -z) ∨ (x = -z ∧ y = -2*z) ∨ (x = -2*z ∧ y = -z)) →
  (∀ i ≤ (d+1)/2, |b i| ≤ 2) → (∀ i, 2*i = d+1 → |b i| ≤ 1) →
  (2*(l+2) = d → |z| ≤ 1) →
  let m := l+1
  let n := d-l
  let W := fun i : ℕ => 2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i)
  n ∣ m*(m+1) → m+1 ∣ n*(n-1) →
  x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0 →
  x * W l + y * W (l+1) + z * W (l+2) +
    (∑ i ∈ range ((d+1)/2+1), b i * ((d+1).choose i : ℤ)^2) ≠ 0

/-- A nonzero coefficient of absolute value at most two has no nontrivial square divisor. -/
theorem square_cancel {x y z : ℕ} (hx : 0 < x) (hz : 0 < z) (hb : z ≤ 2)
    (h : x^2 ∣ z * y^2) : x ∣ y := by
  let g := x.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have cx := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have cy := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have cop : (x/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have hq : (x/g)^2 ∣ z * (y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rw [mul_left_comm (g^2) z, ← mul_pow, ← mul_pow, cx, cy]
    exact h
  have sm : (x/g)^2 ≤ 2 :=
    (Nat.le_of_dvd hz (((cop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hq)).trans hb
  have nz : x/g ≠ 0 := by
    intro he
    have hxg : g * (x/g) = x := cx
    rw [he,mul_zero] at hxg
    omega
  have one : x/g = 1 := by nlinarith
  have eq : g * (x/g) = x := cx
  rw [one,mul_one] at eq
  exact eq ▸ (show g ∣ y from Nat.gcd_dvd_right x y)

/-- To the right of k, a common multiple of intervening indices
clears the extra factor d-k from the ratio of binomial coefficients. -/
private theorem clear_coeff (d k i L : ℕ) (ki : k < i) (id : i ≤ d)
    (common : ∀ j, k < j → j ≤ i → j ∣ L) :
    d.choose k * (d-k) ∣ d.choose i * L := by
  have step : i.choose k * (i-k) ∣ L := by
    rw [← Nat.choose_succ_right_eq i k, mul_comm]
    exact interval_divides (k+1) i L (by omega) ki common
  apply dvd_trans _ (mul_dvd_mul_left (d.choose i) step)
  rw [← mul_assoc,Nat.choose_mul ki.le,mul_assoc]
  apply mul_dvd_mul_left
  have eq := Nat.add_one_mul_choose_eq (d-k-1) (i-k-1)
  rw [show d-k-1+1 = d-k by omega,show i-k-1+1 = i-k by omega] at eq
  exact ⟨_,eq.symm⟩

private theorem support_edge {d N k : ℕ} {a : ℕ → ℤ}
    (hk : k ≤ N) (ha : |a k| ≤ 2) (hne : a k ≠ 0)
    (eq : (∑ i ∈ range (N+1), a i * (d.choose i : ℤ)^2) = 0)
    (p : ℕ → ℕ) (pk : p k < d) (symm : ∀ i ≤ N, d.choose (p i) = d.choose i)
    (top : ∀ i ≤ N, p i ≤ d)
    (minimal : ∀ i ≤ N, a i ≠ 0 → i ≠ k → p k < p i)
    (L : ℕ) (common : ∀ i ≤ N, a i ≠ 0 → ∀ j, p k < j → j ≤ p i → j ∣ L) :
    d-p k ∣ L := by
  let w := d.choose (p k)
  let D := w * (d-p k)
  have wp : 0 < w := Nat.choose_pos pk.le
  have dp : 0 < D := Nat.mul_pos wp (by omega)
  have all : (D : ℤ)^2 ∣
      (∑ i ∈ (range (N+1)).erase k, a i * (d.choose i : ℤ)^2) * (L : ℤ)^2 := by
    rw [sum_mul]
    apply dvd_sum
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have le : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases zero : a i = 0
    · simp [zero]
    have hc : D ∣ d.choose i * L := by
      rw [← symm i le]
      exact clear_coeff d _ _ _ (minimal i le zero ne) (top i le) (common i le zero)
    have hh : (D : ℤ) ∣ (d.choose i : ℤ) * L := by exact_mod_cast hc
    rw [mul_assoc, ← mul_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hh 2) _
  rw [sum_erase_eq_sub (mem_range.mpr (show k < N+1 by omega)),eq,zero_sub,
    neg_mul,dvd_neg, mul_assoc, ← mul_pow, ← symm k hk] at all
  have ab := Int.natAbs_dvd_natAbs.mpr all
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at ab
  obtain ⟨low,high⟩ := abs_le.mp ha
  have dv : D ∣ w * L := square_cancel dp (by omega : 0 < (a k).natAbs) (by omega) ab
  exact Nat.dvd_of_mul_dvd_mul_left wp dv

private theorem sum_three {N l : ℕ} {a : ℕ → ℤ} (W : ℕ → ℤ)
    (hi : l+2 ≤ N) (support : ∀ i ≤ N, a i ≠ 0 → l ≤ i ∧ i ≤ l+2) :
    (∑ i ∈ range (N+1), a i * W i) =
      a l * W l + a (l+1) * W (l+1) + a (l+2) * W (l+2) := by
  have sub : {l,l+1,l+2} ⊆ range (N+1) := by
    intro i mem
    simp only [mem_insert,mem_singleton] at mem
    exact mem_range.mpr (by omega)
  rw [← sum_subset sub (by
    intro i hi hn
    simp only [mem_insert,mem_singleton] at hn
    by_cases hz : a i = 0
    · simp [hz]
    · have := support i (Nat.le_of_lt_succ (mem_range.mp hi)) hz
      omega)]
  simp [add_assoc]

private theorem to_poly {d l : ℕ} {x y z : ℤ}
    (le : l+2 ≤ d)
    (eq : x * (d.choose l : ℤ)^2 + y * (d.choose (l+1) : ℤ)^2 +
      z * (d.choose (l+2) : ℤ)^2 = 0) :
    let m := l+1
    let n := d-l
    x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0 := by
  let m := l+1
  let n := d-l
  let A : ℤ := d.choose l
  let B : ℤ := d.choose (l+1)
  let C : ℤ := d.choose (l+2)
  have az : A ≠ 0 := by
    unfold A
    exact_mod_cast (Nat.choose_pos (show l ≤ d by omega)).ne'
  have ab : B * m = A * n := by
    unfold B A m n
    exact_mod_cast Nat.choose_succ_right_eq d l
  have bc : C * ((m:ℤ)+1) = B * ((n:ℤ)-1) := by
    have h := Nat.choose_succ_right_eq d (l+1)
    rw [show d-(l+1) = n-1 by unfold n; omega] at h
    have e : ((n-1:ℕ) : ℤ) = n-1 := by
      have : 1 ≤ n := by unfold n; omega
      omega
    rw [← e]
    unfold C B m
    exact_mod_cast h
  change x*A^2 + y*B^2 + z*C^2 = 0 at eq
  change x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0
  apply mul_left_cancel₀ (pow_ne_zero 2 az)
  rw [mul_zero]
  linear_combination
    ((m:ℤ) * (m+1))^2 * eq -
    (y * (m+1)^2 * (B*m+A*n) + z * (n-1)^2 * (B*m+A*n)) * ab -
    z * (m:ℤ)^2 * (C*(m+1)+B*(n-1)) * bc

private theorem support_bounds {d : ℕ} {a : ℕ → ℤ}
    (hd : 45 ≤ d) (ha : ∀ i ≤ d/2, |a i| ≤ 2)
    (ne : ∃ i ≤ d/2, d < 3*i ∧ a i ≠ 0)
    (eq : (∑ i ∈ range (d/2+1), a i * (d.choose i : ℤ)^2) = 0) :
    ∃ l c : ℕ, l+2 ≤ c ∧ c ≤ d/2 ∧ d < 3*c ∧
      a l ≠ 0 ∧ a c ≠ 0 ∧ (∀ i ≤ d/2, a i ≠ 0 → l ≤ i ∧ i ≤ c) ∧
      (∀ L : ℕ, (∀ j, l < j → j ≤ c → j ∣ L) → d-l ∣ L) ∧
      (∀ L : ℕ, (∀ j, d-c < j → j ≤ d-l → j ∣ L) → c ∣ L) := by
  let K := (range (d/2+1)).filter fun i => a i ≠ 0
  obtain ⟨i,hi,high,nonzero⟩ := ne
  have ik : i ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega),nonzero⟩
  have kn : K.Nonempty := ⟨i,ik⟩
  let l := K.min' kn
  let c := K.max' kn
  obtain ⟨hl,al⟩ := mem_filter.mp (show l ∈ K from K.min'_mem kn)
  obtain ⟨hc,ac⟩ := mem_filter.mp (show c ∈ K from K.max'_mem kn)
  rw [mem_range] at hl hc
  have supp (j : ℕ) (hj : j ≤ d/2) (nz : a j ≠ 0) : l ≤ j ∧ j ≤ c := by
    have jm : j ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega),nz⟩
    exact ⟨K.min'_le j jm,K.le_max' j jm⟩
  have ic := (supp i hi nonzero).2
  have lc := (supp c (by omega) ac).1
  have left (L : ℕ) (hL : ∀ j, l < j → j ≤ c → j ∣ L) : d-l ∣ L := by
    apply support_edge (k:=l) (by omega) (ha _ (by omega)) al eq (fun j => j)
      (by omega) (fun _ _ => rfl) (fun _ _ => by omega) _ L
    · intro j hj nz x lx xj
      exact hL x lx (xj.trans (supp j hj nz).2)
    · intro j hj nz idx
      exact lt_of_le_of_ne (supp j hj nz).1 (Ne.symm idx)
  have gap : l+2 ≤ c := by
    by_contra! h
    by_cases e : l = c
    · have := Nat.le_of_dvd (by decide : 0 < 1) (left 1 (by intros; omega))
      omega
    have small := left (l+1) (by
      intro j lj jc
      rw [show j = l+1 by omega])
    have := Nat.le_of_dvd (by omega : 0 < l+1) small
    omega
  refine ⟨l,c,gap,by omega,by omega,al,ac,supp,left,?_⟩
  intro L hL
  have th := support_edge (k:=c) (by omega) (ha _ (by omega)) ac eq (fun j => d-j)
    (by omega) (fun _ hj => Nat.choose_symm (by omega)) (fun _ _ => Nat.sub_le _ _)
    (by
      intro j hj nz idx
      have := (supp j hj nz).2
      omega) L (by
      intro j hj nz x cx xj
      have := (supp j hj nz).1
      exact hL x cx (by omega))
  rwa [Nat.sub_sub_self (show c ≤ d by omega)] at th

set_option maxHeartbeats 1000000 in
private theorem folded_count (special : H1) (wide : H2) (other : H3)
    (d : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ i ≤ d/2, |a i| ≤ 2) (hb : ∀ i ≤ (d+1)/2, |b i| ≤ 2)
    (ca : ∀ i, 2*i = d → |a i| ≤ 1) (cb : ∀ i, 2*i = d+1 → |b i| ≤ 1)
    (ne : ∃ i ≤ d/2, d < 3*i ∧ a i ≠ 0)
    (eq : (∑ i ∈ range (d/2+1), a i * (d.choose i : ℤ)^2) = 0) :
    (∑ i ∈ range (d/2+1), a i * (2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i))) +
    (∑ i ∈ range ((d+1)/2+1), b i * ((d+1).choose i : ℤ)^2) ≠ 0 := by
  by_cases small : d ≤ 44
  · obtain ⟨i,hi,_,nz⟩ := ne
    exact RowSearch.finite_case d a b small ha hb ⟨i,hi,nz⟩ eq
  obtain ⟨l,c,gap,cc,middle,al,ac,supp,left,right⟩ :=
    support_bounds (by omega) ha ne eq
  by_cases lg : l+3 ≤ c
  · exact wide d l c a b (by omega) lg cc middle al ac supp ⟨left,right⟩ ha hb ca cb eq
  have h : c = l+2 := by omega
  subst c
  have ds : d-l ∣ (l+1)*(l+1+1) := by
    apply left
    intro j hj hj'
    rcases (show j = l+1 ∨ j = l+1+1 by omega) with h | h
    · exact h ▸ dvd_mul_right _ _
    · exact h ▸ dvd_mul_left _ _
  have es : l+1+1 ∣ (d-l)*(d-l-1) := by
    apply right
    intro j hj hj'
    rcases (show j = d-l ∨ j = d-l-1 by omega) with h | h
    · exact h ▸ dvd_mul_right _ _
    · exact h ▸ dvd_mul_left _ _
  let W := fun i : ℕ => 2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i)
  rw [sum_three (fun i => (d.choose i : ℤ)^2) cc supp] at eq
  have poly := to_poly (by omega : l+2 ≤ d) eq
  have hx := ha l (by omega)
  have hy := ha (l+1) (by omega)
  have hz := ha (l+2) cc
  rw [sum_three W cc supp]
  by_cases pattern : ((a l = -a (l+2) ∧ a (l+1) = -a (l+2)) ∨ (a l = -a (l+2) ∧ a (l+1) = -2*a (l+2)) ∨ (a l = -2*a (l+2) ∧ a (l+1) = -a (l+2)))
  · obtain ⟨m,n,xy,zx⟩ :=
      special (l+1) (d-l) _ _ _ (by omega) (by omega) (by omega) ds es hx hy hz al ac pattern poly
    have dl : d = 62 := by omega
    have ll : l = 26 := by omega
    subst d
    subst l
    have wt : W 26 + W (26+1) - W (26+2) = 577582860037702504535991998405493568 := by
      unfold W
      rw [Nat.choose_eq_fast_choose]
      decide +kernel
    rw [zx,← xy,neg_mul,← sub_eq_add_neg,← mul_add,← mul_sub,wt]
    exact special62 b hb (a 26) al hx
  · exact other d l _ _ _ b (by omega) cc middle hx hy hz al ac pattern hb cb (ca (l+2)) ds es poly

private theorem half_cap {d : ℕ} {a : ℕ → ℤ} (ha : ∀ i ≤ d, |a i| ≤ 2) :
    (∀ i ≤ d/2, |if 2*i=d then a i/2 else a i| ≤ 2) ∧
    (∀ i, 2*i = d → |if 2*i=d then a i/2 else a i| ≤ 1) := by
  constructor
  · intro i hi
    obtain ⟨lo,up⟩ := abs_le.mp (ha i (by omega))
    split_ifs <;> rw [abs_le] <;> omega
  · intro i hi
    obtain ⟨lo,up⟩ := abs_le.mp (ha i (by omega))
    rw [if_pos hi,abs_le]
    omega

theorem main : H1 → H2 → H3 → OMA.R_mo_462058_R2_H3_R1.H1 := by
  intro special wide other d a b ha hb sa sb ca cb ne eq
  let R := fun n i : ℕ => (n.choose i : ℤ)^2
  let W := fun i : ℕ => 2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i)
  have rs (n : ℕ) (i : ℕ) (le : i ≤ n) : R n (n-i) = R n i := by
    unfold R
    rw [Nat.choose_symm le]
  have ws (i : ℕ) (le : i ≤ d) : W (d-i) = W i := by
    unfold W
    rw [Nat.choose_symm le,Nat.sub_sub_self le]
    ring
  let A := fun i => if 2*i = d then a i/2 else a i
  let B := fun i => if 2*i = d+1 then b i/2 else b i
  have nonzero : ∃ i ≤ d/2, d < 3*i ∧ A i ≠ 0 := by
    obtain ⟨i,_,hi,le,nz⟩ := ne
    refine ⟨i,by omega,hi,?_⟩
    unfold A
    split_ifs with h
    · have := ca i h
      omega
    exact nz
  have first : (∑ i ∈ range (d/2+1), A i * R d i) = 0 := by
    have h := fold_sum d a (R d) sa (rs d) ca
    change (∑ i ∈ range (d+1), a i * R d i) = 0 at eq
    rw [eq] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by decide)
  have h := folded_count special wide other d A B (half_cap ha).1 (half_cap hb).1
    (half_cap ha).2 (half_cap hb).2 nonzero first
  change (∑ i ∈ range (d+1), a i * W i) +
    (∑ i ∈ range (d+1+1), b i * R (d+1) i) ≠ 0
  rw [fold_sum d a W sa ws ca,fold_sum (d+1) b (R (d+1)) sb (rs (d+1)) cb,← mul_add]
  exact mul_ne_zero (by decide) h

end OMA.R_mo_462058_R2_H3_R1_H1_R1
