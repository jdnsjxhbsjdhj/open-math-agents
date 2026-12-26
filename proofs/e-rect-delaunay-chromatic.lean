import OMAStatements.S_e_rect_delaunay_chromatic
import Mathlib

/-!
# Rectangle Delaunay graphs with large chromatic number

Credit: @mjkang-estrella
Statement by @thatoneguy006, adapted for Left to Solve from the problem
originating with Even, Lotker, Ron and Smorodinsky. The literature
comparison on the problem page was also checked by @perturbedmuffin.

This disproves the proposed fixed-power upper bound. For each K > 1
and all sufficiently large t we obtain a permutation with log size at
most C(K) t^K and independence ratio at most exp(-t). Just the
increasing cover pairs suffice. The construction is inspired by the
hierarchical slices in István Tomon, Box-Delaunay graphs of large
chromatic number, arXiv:2609.01439, Section 2. For the upper bound
and the formulation with closed rectangles see Chaya Keller,
Subpolynomial Coloring of Rectangle Delaunay Graphs, arXiv:2612.09149.

We amplify *weighted* estimates. A random permutation has coefficient
a if the expected maximum independent weight, normalized by the
number of points, is at most a times the normalized p-mean of the
weights. Here p is just above 1. The starting permutation is a pentagon.

* For a pair of factors with coefficients a,b, use independent copies
  in rows and columns, with two new multiplicities U,V. Each position
  in a copy becomes a decreasing bundle. Rotate the second factor
  at random for uniform marginals, changing b to β = 2^(1-1/p) b.
* For weights in [0,1], first expose the columns. Whatever independent
  subsets are selected in the columns, the effective weights at the
  rows have expected p-th moment at most β times the original moment
  plus a small error. This uses concentration of available mass before
  selection and the first moment bound after selection.
* The row estimate can then be used even for adaptive choices of
  column subsets. Pay for all possible choices by taking V large
  relative to U times the first factor's size. The resulting
  coefficient is at most a β^(1/p) plus a small error, after
  truncation. For errors exponentially small in t, the log size
  costs twice the first log size plus the second plus O(1+t).
* Recurse very asymmetrically, with the first factor much smaller.
  This absorbs the doubling of its cost for any fixed K > 1.
-/
namespace OMA.S_e_rect_delaunay_chromatic
namespace Lift
noncomputable section
open Finset Real
open scoped Classical
open scoped BigOperators

/-! Uniform finite averages and a bound on the cost of choosing a test
after observing independent samples. -/

section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem avg_le {f g : X → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i := expect_le_expect fun i _ => h i

theorem avg_nn {f : X → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ 𝔼 i, f i := expect_nonneg fun i _ => h i

theorem avg_eq {f g : X → ℝ} (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i := expect_congr rfl fun i _ => h i

theorem avg_swap (f : X → Y → ℝ) :
    (𝔼 i, 𝔼 j, f i j) = 𝔼 j, 𝔼 i, f i j := expect_comm _ _ _

theorem avg_pair (f : X × Y → ℝ) :
    (𝔼 i, f i) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ, expect_product]

theorem avg_reindex (e : X ≃ Y) (f : Y → ℝ) :
    (𝔼 x, f (e x)) = 𝔼 y, f y := Fintype.expect_equiv e _ _ fun _ => rfl

theorem avg_sum (f : X → Y → ℝ) :
    (𝔼 x, ∑ y, f x y) = ∑ y, 𝔼 x, f x y := by
  simp only [expect_eq_sum_div_card, ← sum_div, sum_comm (s := (univ : Finset X))
    (t := (univ : Finset Y))]

theorem avg_pi_prod [DecidableEq X] (f : X → Y → ℝ) :
    (𝔼 ω : X → Y, ∏ i, f i (ω i)) = ∏ i, 𝔼 y, f i y := by
  simp only [expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum f,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem avg_lt_top [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) :
    (𝔼 x, f x) ≤ a := expect_le univ_nonempty fun i _ => h i

theorem avg_jensen [Nonempty X] {s : Set ℝ} {φ : ℝ → ℝ} (hc : ConvexOn ℝ s φ)
    {f : X → ℝ} (hf : ∀ x, f x ∈ s) :
    φ (𝔼 x, f x) ≤ 𝔼 x, φ (f x) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have h := hc.map_sum_le (t := univ) (w := fun _ : X => (Fintype.card X : ℝ)⁻¹)
    (p := f) (fun _ _ => by positivity) (by simp [hcard]) (fun i _ => hf i)
  simpa only [smul_eq_mul, ← mul_sum, expect_eq_sum_div_card, card_univ,
    div_eq_inv_mul] using h

theorem avg_eval [DecidableEq X] [Nonempty Y] (i : X) (f : Y → ℝ) :
    (𝔼 ω : X → Y, f (ω i)) = 𝔼 y, f y := by
  have h := avg_pi_prod (fun j : X => fun y => if j = i then f y else (1 : ℝ))
  simpa [apply_ite (fun g : Y → ℝ => 𝔼 y, g y), Fintype.expect_const,
    show (fun (j : X) => 𝔼 y, if j = i then f y else (1 : ℝ)) =
      (fun j => if j = i then 𝔼 y, f y else 1) from by
        funext j; by_cases hj : j = i <;> simp [hj]] using h

theorem avg_mgf [Nonempty X] {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (f : X → ℝ) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    (𝔼 i, exp (d * (f i - 𝔼 j, f j))) ≤ exp (d ^ 2) := by
  let m := 𝔼 j, f j
  have hm : 0 ≤ m := avg_nn fun i => (hf i).1
  have h1 : m ≤ 1 := avg_lt_top fun i => (hf i).2
  calc
    _ ≤ 𝔼 i, (d ^ 2 + 1 + d * (f i - m)) := by
      apply avg_le
      intro i
      have ha : |d * (f i - m)| ≤ d := by
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_of_le_one_right hd (abs_le.mpr ⟨by linarith [(hf i).1],
          by linarith [(hf i).2]⟩)
      have hb := le_trans (le_abs_self _) (abs_exp_sub_one_sub_id_le (ha.trans hd1))
      have hs := sq_le_sq.mpr (ha.trans (le_abs_self d))
      change exp (d * (f i - m)) ≤ _
      linarith
    _ = d ^ 2 + 1 := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect,
        expect_sub_distrib, Fintype.expect_const]
      simp [m]
    _ ≤ _ := add_one_le_exp _

theorem adapt [Nonempty X] [Nonempty Y] [DecidableEq X]
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hcard : (Fintype.card Z : ℝ) ≤ exp (Fintype.card X * d ^ 2))
    (f : Z → X → Y → ℝ) (hf : ∀ z i y, f z i y ∈ Set.Icc 0 1)
    (g : (X → Y) → Z) :
    (𝔼 ω, 𝔼 i, f (g ω) i (ω i)) ≤
      (𝔼 ω, 𝔼 i, 𝔼 y, f (g ω) i y) + 2 * d := by
  let h := fun z i y => f z i y - 𝔼 b, f z i b
  let a := fun z (ω : X → Y) => ∑ i, d * h z i (ω i)
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have hm (z : Z) : (𝔼 ω, exp (a z ω)) ≤ exp (n * d ^ 2) := by
    simp only [a, exp_sum]
    rw [avg_pi_prod (fun i y => exp (d * h z i y))]
    calc
      _ ≤ ∏ _ : X, exp (d ^ 2) := by
        exact prod_le_prod (fun i _ => avg_nn fun y => (exp_pos _).le)
          (fun i _ => avg_mgf hd.le hd1 _ (hf z i))
      _ = _ := by rw [prod_const, card_univ, ← exp_nat_mul]
  have hx : (𝔼 ω, a (g ω) ω) ≤ n * d ^ 2 + n * d ^ 2 := by
    apply exp_le_exp.mp
    calc
      _ ≤ 𝔼 ω, exp (a (g ω) ω) :=
        avg_jensen convexOn_exp (fun _ => Set.mem_univ _)
      _ ≤ 𝔼 ω, ∑ z, exp (a z ω) := avg_le fun ω =>
        single_le_sum (f := fun z => exp (a z ω)) (fun _ _ => (exp_pos _).le) (mem_univ _)
      _ ≤ ∑ _ : Z, exp (n * d ^ 2) := by
        rw [avg_sum]
        exact sum_le_sum fun z _ => hm z
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, exp_add]
        exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le
  have he (z : Z) (ω : X → Y) : a z ω =
      (n * d) * ((𝔼 i, f z i (ω i)) - 𝔼 i, 𝔼 y, f z i y) := by
    simp only [a, h, ← mul_sum, sum_sub_distrib, expect_eq_sum_div_card, card_univ]
    unfold n
    have hne : (Fintype.card X : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [he, ← mul_expect, expect_sub_distrib] at hx
  apply le_of_mul_le_mul_left _ (show 0 < n * d by positivity)
  linarith

end

section
variable {X Y : Type} [Fintype X] [Fintype Y] {p : ℝ}

def pm (p : ℝ) (w : X → ℝ) := (𝔼 x, w x ^ p) ^ p⁻¹

theorem pm_nn {w : X → ℝ} (p : ℝ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ pm p w := rpow_nonneg (avg_nn fun i => rpow_nonneg (hw i) _) _

theorem pm_pow {w : X → ℝ} (hp : 0 < p) (hw : ∀ x, 0 ≤ w x) :
    pm p w ^ p = 𝔼 x, w x ^ p :=
  rpow_inv_rpow (avg_nn fun i => rpow_nonneg (hw i) _) hp.ne'

theorem avg_le_pm [Nonempty X] {w : X → ℝ} (hp : 1 ≤ p) (hw : ∀ x, 0 ≤ w x) :
    (𝔼 x, w x) ≤ pm p w := by
  have hp0 : 0 < p := by linarith
  apply (rpow_le_rpow_iff (avg_nn hw) (pm_nn _ hw) hp0).mp
  rw [pm_pow hp0 hw]
  exact avg_jensen (convexOn_rpow hp) hw

theorem pm_pair (hp : 0 < p) {w : X → Y → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    pm p (fun i => pm p (w i)) = (𝔼 i, 𝔼 j, w i j ^ p) ^ p⁻¹ := by
  unfold pm
  apply congrArg (fun z : ℝ => z ^ p⁻¹)
  exact avg_eq fun i => pm_pow hp (hw i)

theorem pm_avg [Nonempty X] (hp : 1 ≤ p) {w : X → Y → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    (𝔼 i, pm p (w i)) ≤ (𝔼 i, 𝔼 j, w i j ^ p) ^ p⁻¹ := by
  rw [← pm_pair (by linarith : 0 < p) hw]
  exact avg_le_pm hp fun i => pm_nn _ (hw i)

theorem pm_add_aux {a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p⁻¹ + b ^ p⁻¹ ≤ 2 ^ (1 - p⁻¹) * (a + b) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h := (convexOn_rpow hp).2 (show a ^ p⁻¹ ∈ Set.Ici (0 : ℝ) from rpow_nonneg ha _)
    (show b ^ p⁻¹ ∈ Set.Ici (0 : ℝ) from rpow_nonneg hb _)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, rpow_inv_rpow ha hp0.ne', rpow_inv_rpow hb hp0.ne'] at h
  have ht := rpow_le_rpow (by positivity) h (inv_nonneg.mpr hp0.le)
  rw [rpow_rpow_inv (by positivity) hp0.ne',
    show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
    div_rpow (by positivity) (by norm_num)] at ht
  rw [rpow_sub (by norm_num : (0:ℝ) < 2), rpow_one]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem pow_chord {z t s : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hz : 0 ≤ z) (hzt : z ≤ t) (ht : t ≤ 1) (hs : 0 ≤ s) :
    z ^ p ≤ s ^ (p - 1) * z + max (t - s) 0 := by
  have hp0 : 0 < p - 1 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ p = x ^ (p - 1) * x := by
    simpa only [sub_add_cancel, rpow_one] using rpow_add' hx (by linarith : p - 1 + 1 ≠ 0)
  rw [hpow z hz]
  rcases le_total z s with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hz h hp0.le) hz) (le_max_right _ _)
  have hz1 := hzt.trans ht
  have hzq : z ^ (p - 1) ≤ 1 := rpow_le_one hz hz1 hp0.le
  have hcross : z ^ (p - 1) * s ≤ s ^ (p - 1) * z := by
    have h' := mul_le_mul_of_nonneg_left (rpow_le_rpow hs h
      (show 0 ≤ 2 - p by linarith))
      (show 0 ≤ z ^ (p - 1) * s ^ (p - 1) by positivity)
    have hmul (x : ℝ) (hx : 0 ≤ x) : x ^ (p - 1) * x ^ (2 - p) = x := by
      rw [← rpow_add' hx (by linarith : p - 1 + (2 - p) ≠ 0),
        show p - 1 + (2 - p) = 1 by ring, rpow_one]
    rw [mul_assoc, hmul s hs, mul_comm (z ^ (p - 1)) (s ^ (p - 1)), mul_assoc, hmul z hz] at h'
    exact h'
  nlinarith [le_max_left (t - s) 0, mul_le_mul_of_nonneg_right hzq (sub_nonneg.mpr h)]

end

section
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq X]

theorem excess {d s : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hcard : 1 ≤ Fintype.card X * d ^ 2)
    (f : X → Y → ℝ) (hf : ∀ i y, f i y ∈ Set.Icc 0 1)
    (hs : (𝔼 i, 𝔼 y, f i y) ≤ s) :
    (𝔼 ω : X → Y, max ((𝔼 i, f i (ω i)) - s) 0) ≤ 2 * d := by
  let g := fun (ω : X → Y) => decide (s ≤ 𝔼 i, f i (ω i))
  let u := fun (z : Bool) i y => if z then f i y else 0
  have hc : (Fintype.card Bool : ℝ) ≤ exp (Fintype.card X * d ^ 2) := by
    norm_num
    linarith [add_one_le_exp (Fintype.card X * d ^ 2)]
  have h := adapt hd hd1 hc u (fun z i y => by
    cases z
    · simp [u]
    · exact hf i y) g
  rw [← sub_le_iff_le_add', ← expect_sub_distrib] at h
  refine le_trans (avg_le ?_) h
  intro ω
  by_cases hw : s ≤ 𝔼 i, f i (ω i)
  · rw [max_eq_left (sub_nonneg.mpr hw)]
    simpa [u, g, hw] using sub_le_sub_left hs (𝔼 i, f i (ω i))
  · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hw).le)]
    simp [u, g, hw]

end

/-! Permutation graphs. We use only the increasing cover pairs. -/

def takeW (b : Bool) (w : ℝ) := if b then w else 0

theorem takeW_bd {b : Bool} {w : ℝ} (hw : 0 ≤ w) : takeW b w ∈ Set.Icc 0 w := by
  cases b <;> simp [takeW, hw]

section
variable {X Y Ω : Type} [LinearOrder X] [LinearOrder Y]

def Free (σ : X ≃ Y) (s : X → Bool) : Prop :=
  ∀ x y, s x → s y → x < y → σ x < σ y →
    ∃ z, x < z ∧ z < y ∧ σ x < σ z ∧ σ z < σ y

variable [Fintype X]

def valW (s : X → Bool) (w : X → ℝ) := 𝔼 x, takeW (s x) (w x)

theorem best_exists (σ : X ≃ Y) (w : X → ℝ) :
    ∃ s, Free σ s ∧ ∀ t, Free σ t → valW t w ≤ valW s w := by
  have : Nonempty {s // Free σ s} := ⟨⟨fun _ => false, by simp [Free]⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_max (fun s : {s // Free σ s} => valW s.val w)
  exact ⟨s.val, s.property, fun t ht => hs ⟨t,ht⟩⟩

def best (σ : X ≃ Y) (w : X → ℝ) := Classical.choose (best_exists σ w)

theorem best_free (σ : X ≃ Y) (w : X → ℝ) : Free σ (best σ w) :=
  (Classical.choose_spec (best_exists σ w)).1

def score (σ : X ≃ Y) (w : X → ℝ) := valW (best σ w) w

theorem le_score {σ : X ≃ Y} {s : X → Bool} (hs : Free σ s) (w : X → ℝ) :
    valW s w ≤ score σ w := (Classical.choose_spec (best_exists σ w)).2 _ hs

theorem score_bd [Nonempty X] (σ : X ≃ Y) {w : X → ℝ} (hw : ∀ x, w x ∈ Set.Icc 0 1) :
    score σ w ∈ Set.Icc 0 1 :=
  ⟨avg_nn fun i => (takeW_bd (hw i).1).1,
    avg_lt_top fun i => (takeW_bd (hw i).1).2.trans (hw i).2⟩

def Bound [Fintype Ω] (A : Ω → X ≃ Y) (p a : ℝ) : Prop :=
  ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (𝔼 o, score (A o) w) ≤ a * pm p w

def Mixed [Fintype Ω] (A : Ω → X ≃ Y) : Prop :=
  ∀ (i : Y) (w : X → ℝ), (𝔼 o, w ((A o).symm i)) = 𝔼 x, w x

end

/-! Random cyclic shifts flatten the one-point marginals. Cutting at the
wrap costs a factor of at most 2^(1-1/p) in the weighted estimate. -/

section
variable {X Y Ω : Type} [LinearOrder X] [LinearOrder Y]
  [Fintype X] [Fintype Ω] [Nonempty Ω] {n : ℕ} [NeZero n]

def turn (e : X ≃o Fin n) (h : Fin n) : X ≃ X :=
  (e.toEquiv.trans (Equiv.addRight h)).trans e.symm.toEquiv

def carry (e : X ≃o Fin n) (h : Fin n) (x : X) : Bool :=
  decide (n ≤ (e x).val + h.val)

omit [Fintype X] in
theorem turn_lt (e : X ≃o Fin n) (h : Fin n) {x y : X} (hxy : x < y)
    (hc : carry e h x = carry e h y) : turn e h x < turn e h y := by
  change e.symm (e x + h) < e.symm (e y + h)
  rw [e.symm.lt_iff_lt, Fin.lt_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]
  have hv := Fin.lt_def.mp (e.strictMono hxy)
  simp only [carry, decide_eq_decide] at hc
  split_ifs <;> omega

def spin (A : Ω → X ≃ Y) (e : X ≃o Fin n) (o : Ω × Fin n) : X ≃ Y :=
  (turn e o.2).symm.trans (A o.1)

omit [LinearOrder Y] in
theorem spin_mixed (A : Ω → X ≃ Y) (e : X ≃o Fin n) : Mixed (spin A e) := by
  intro i w
  rw [avg_pair]
  conv_rhs => rw [← Fintype.expect_const (ι := Ω) (𝔼 x, w x)]
  exact avg_eq fun o => avg_reindex ((Equiv.addLeft (e ((A o).symm i))).trans e.symm.toEquiv) w

omit [Fintype X] in
theorem spin_cut (σ : X ≃ Y) (e : X ≃o Fin n) (h : Fin n)
    (s : X → Bool) (hs : Free ((turn e h).symm.trans σ) s)
    (b : Bool) :
    Free σ (fun x => decide (carry e h x = b) && s (turn e h x)) := by
  intro x y hx hy hxy hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have hc := hx.1.trans hy.1.symm
  obtain ⟨z,hxz,hzy,hu,hv⟩ := hs _ _ hx.2 hy.2 (turn_lt e h hxy hc)
    (by simpa using hσ)
  let t := (turn e h).symm z
  have ht : turn e h t = z := Equiv.apply_symm_apply _ _
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have hvx := Fin.lt_def.mp (e.strictMono hxy)
    rw [← ht] at hxz hzy
    change e.symm (e x + h) < e.symm (e t + h) at hxz
    change e.symm (e t + h) < e.symm (e y + h) at hzy
    simp only [e.symm.lt_iff_lt, Fin.lt_def, Fin.val_add_eq_ite] at hxz hzy
    simp only [carry, decide_eq_decide] at hc
    rw [← e.lt_iff_lt, Fin.lt_def]
    split_ifs at hxz hzy <;> omega
  · have hvx := Fin.lt_def.mp (e.strictMono hxy)
    rw [← ht] at hxz hzy
    change e.symm (e x + h) < e.symm (e t + h) at hxz
    change e.symm (e t + h) < e.symm (e y + h) at hzy
    simp only [e.symm.lt_iff_lt, Fin.lt_def, Fin.val_add_eq_ite] at hxz hzy
    simp only [carry, decide_eq_decide] at hc
    rw [← e.lt_iff_lt, Fin.lt_def]
    split_ifs at hxz hzy <;> omega
  · simpa [t] using hu
  · simpa [t] using hv

omit [Nonempty Ω] in
theorem spin_bound {A : Ω → X ≃ Y} {p a : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hA : Bound A p a) (e : X ≃o Fin n) :
    Bound (spin A e) p (2 ^ (1 - p⁻¹) * a) := by
  intro w hw
  rw [avg_pair, avg_swap]
  apply avg_lt_top
  intro h
  let v := fun (b : Bool) x => if carry e h x = b then w (turn e h x) else 0
  have hv (b : Bool) (x : X) : 0 ≤ v b x := by unfold v; split; exact hw _; exact le_rfl
  have hsum : (𝔼 x, v false x ^ p) + (𝔼 x, v true x ^ p) = 𝔼 x, w x ^ p := by
    rw [← expect_add_distrib, ← avg_reindex (turn e h) (fun x => w x ^ p)]
    apply avg_eq
    intro x
    cases hx : carry e h x <;> simp [v, hx, zero_rpow (by linarith : p ≠ 0)]
  calc
    _ ≤ 𝔼 o, (score (A o) (v false) + score (A o) (v true)) := by
      apply avg_le
      intro o
      let s := best (spin A e (o,h)) w
      let t := fun (b : Bool) x => decide (carry e h x = b) && s (turn e h x)
      have ht (b : Bool) : Free (A o) (t b) := spin_cut (A o) e h s (best_free _ _) b
      refine le_trans ?_ (add_le_add (le_score (ht false) (v false)) (le_score (ht true) (v true)))
      change valW s w ≤ _
      unfold valW
      rw [← expect_add_distrib, ← avg_reindex (turn e h) (fun x => takeW (s x) (w x))]
      apply le_of_eq
      apply avg_eq
      intro x
      cases hx : carry e h x <;> simp [v, t, hx, takeW]
    _ ≤ a * pm p (v false) + a * pm p (v true) := by
      rw [expect_add_distrib]
      exact add_le_add (hA _ (hv false)) (hA _ (hv true))
    _ ≤ _ := by
      rw [← mul_add, mul_comm _ a, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha
      unfold pm
      rw [← hsum]
      exact pm_add_aux hp (avg_nn fun i => rpow_nonneg (hv _ i) _)
        (avg_nn fun i => rpow_nonneg (hv _ i) _)

end

/-- A five-cycle of increasing cover pairs. -/
def pentagon : Fin 5 ≃ Fin 5 where
  toFun := ![0,3,1,2,4]
  invFun := ![0,2,3,1,4]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

theorem pentagon_size (s : Fin 5 → Bool) (hs : Free pentagon s) :
    (∑ i, (s i).toNat) ≤ 2 := by
  have h : ∀ a b c d e : Bool, Free pentagon ![a,b,c,d,e] →
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat ≤ 2 := by
    unfold Free
    decide
  rw [Fin.sum_univ_five]
  apply h
  rwa [show ![s 0,s 1,s 2,s 3,s 4] = s by funext x; fin_cases x <;> rfl]

theorem pentagon_bound {p : ℝ} (hp : 1 < p) :
    Bound (fun _ : Unit => pentagon) p ((2/5 : ℝ) ^ (1 - p⁻¹)) := by
  intro w hw
  rw [Fintype.expect_const]
  let s := best pentagon w
  let u := fun i => ((s i).toNat : ℝ)
  have hu (i : Fin 5) : 0 ≤ u i := Nat.cast_nonneg _
  have hcard : (∑ i, u i) ≤ 2 := by
    unfold u
    exact_mod_cast pentagon_size s (best_free _ _)
  let q := p.conjExponent
  have hq : p.HolderConjugate q := HolderConjugate.conjExponent hp
  have hi : q⁻¹ = 1 - p⁻¹ := by linarith [hq.inv_add_inv_eq_one]
  have he : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hne : q ≠ 0 := by intro h; rw [h, inv_zero] at hi; linarith
  have hpow (i : Fin 5) : (u i) ^ q = u i := by
    unfold u
    cases s i <;> simp [zero_rpow hne]
  have hh := inner_le_Lp_mul_Lq_of_nonneg univ hq (fun i _ => hw i) (fun i _ => hu i)
  simp only [one_div, hi, hpow] at hh
  have hw' (i : Fin 5) : takeW (s i) (w i) = w i * u i := by
    unfold u
    cases s i <;> simp [takeW]
  change (𝔼 i, takeW (s i) (w i)) ≤ _
  simp only [hw', expect_eq_sum_div_card, card_univ, Fintype.card_fin, Nat.cast_ofNat,
    pm]
  have hsum : 0 ≤ ∑ i, w i ^ p := sum_nonneg fun i _ => rpow_nonneg (hw i) _
  calc
    _ ≤ ((∑ i, w i ^ p) ^ p⁻¹ * (2 : ℝ) ^ (1 - p⁻¹)) / 5 := by
      gcongr
      exact hh.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (sum_nonneg fun i _ => hu i) hcard he.le) (by positivity))
    _ = _ := by
      rw [div_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 5),
        div_rpow hsum (by norm_num : (0:ℝ) ≤ 5), div_mul_div_comm, ← rpow_add (by norm_num : (0:ℝ) < 5),
        sub_add_cancel, rpow_one, mul_comm]

/-!
The product has a copy of A for each (i,v), a copy of B for each (j,u).
At their intersection put a single point. The last digit is *reversed*
in both orders, so a row sees complete decreasing bundles of size U,
and a column sees complete decreasing bundles of size V. Every cover
between two positions lifts to all pairs between their bundles.
-/

abbrev Quad (J U L V : Type) := J ×ₗ (U ×ₗ (L ×ₗ Vᵒᵈ))

section
variable {J K L I V U : Type}

def pack (j : J) (u : U) (b : L) (v : V) : Quad J U L V :=
  toLex (j, toLex (u, toLex (b, OrderDual.toDual v)))

def packEquiv : (J × U × L × V) ≃ Quad J U L V where
  toFun x := pack x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun x := ((ofLex x).1, (ofLex (ofLex x).2).1, (ofLex (ofLex (ofLex x).2).2).1,
    OrderDual.ofDual (ofLex (ofLex (ofLex x).2).2).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pack_all (x : Quad J U L V) : ∃ j u b v, x = pack j u b v := by
  obtain ⟨⟨j,u,b,v⟩,rfl⟩ := packEquiv.surjective x
  exact ⟨j,u,b,v,rfl⟩

theorem avg_quad [Fintype J] [Fintype U] [Fintype L] [Fintype V]
    (w : Quad J U L V → ℝ) :
    (𝔼 x, w x) = 𝔼 j, 𝔼 u, 𝔼 b, 𝔼 v, w (pack j u b v) := by
  rw [← avg_reindex packEquiv w, avg_pair]
  exact avg_eq fun _ => (avg_pair _).trans (avg_eq fun _ => avg_pair _)

variable (R : I × V → J ≃ K) (C : J → U → L ≃ I)

def weave : Quad J U L V ≃ Quad I V K U where
  toFun x :=
    let t := packEquiv.symm x
    let i := C t.1 t.2.1 t.2.2.1
    pack i t.2.2.2 (R (i,t.2.2.2) t.1) t.2.1
  invFun y :=
    let t := packEquiv.symm y
    let j := (R (t.1,t.2.1)).symm t.2.2.1
    pack j t.2.2.2 ((C j t.2.2.2).symm t.1) t.2.1
  left_inv x := by
    obtain ⟨j,u,b,v,rfl⟩ := pack_all x
    change pack ((R (C j u b,v)).symm (R (C j u b,v) j)) u
      ((C ((R (C j u b,v)).symm (R (C j u b,v) j)) u).symm (C j u b)) v = _
    simp
  right_inv y := by
    obtain ⟨i,v,a,u,rfl⟩ := pack_all y
    change pack (C ((R (i,v)).symm a) u ((C ((R (i,v)).symm a) u).symm i)) v
      (R (C ((R (i,v)).symm a) u ((C ((R (i,v)).symm a) u).symm i),v) ((R (i,v)).symm a)) u = _
    simp

def atRow (i : I) (v : V) (j : J) (u : U) :=
  pack j u ((C j u).symm i) v

theorem weave_row (i : I) (v : V) (j : J) (u : U) :
    weave R C (atRow C i v j u) = pack i v (R (i,v) j) u := by
  change pack (C j u ((C j u).symm i)) v (R (C j u ((C j u).symm i),v) j) u = _
  rw [Equiv.apply_symm_apply]

theorem row_all (x : Quad J U L V) : ∃ i v j u, x = atRow C i v j u := by
  obtain ⟨j,u,b,v,rfl⟩ := pack_all x
  exact ⟨C j u b,v,j,u,by simp [atRow]⟩

variable [LinearOrder J] [LinearOrder K] [LinearOrder L] [LinearOrder I]
  [LinearOrder U] [LinearOrder V]

theorem pack_lt {j j' : J} {u u' : U} {b b' : L} {v v' : V} :
    pack j u b v < pack j' u' b' v' ↔ j < j' ∨ j = j' ∧
      (u < u' ∨ u = u' ∧ (b < b' ∨ b = b' ∧ v' < v)) := by
  simp only [pack, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual]

theorem row_lt {i : I} {v : V} {j j' : J} {u u' : U}
    (h : atRow C i v j u < atRow C i v j' u')
    (hg : weave R C (atRow C i v j u) < weave R C (atRow C i v j' u')) :
    j < j' ∧ R (i,v) j < R (i,v) j' := by
  rw [weave_row, weave_row, pack_lt] at hg
  rcases pack_lt.mp h with hj | ⟨rfl, hh⟩
  · exact ⟨hj, (hg.resolve_left (lt_irrefl _)).2.resolve_left (lt_irrefl _) |>.2.resolve_right
      (fun he => hj.ne ((R (i,v)).injective he.1))⟩
  · simp only [lt_self_iff_false, false_or, true_and] at hg
    rcases hh with hu | ⟨rfl,_⟩
    · exact absurd hg (not_lt_of_ge hu.le)
    · exact absurd hg (lt_irrefl _)

def rowHit (s : Quad J U L V → Bool) (i : I) (v : V) (j : J) :=
  decide (∃ u, s (atRow C i v j u) = true)

theorem row_free {s : Quad J U L V → Bool} (hs : Free (weave R C) s) (i : I) (v : V) :
    Free (R (i,v)) (rowHit C s i v) := by
  intro j k hj hk hjk ha
  obtain ⟨u,hu⟩ := of_decide_eq_true hj
  obtain ⟨w,hw⟩ := of_decide_eq_true hk
  obtain ⟨x,hx,hy,hb,hc⟩ := hs _ _ hu hw (pack_lt.mpr (.inl hjk))
    (by rw [weave_row, weave_row]; exact pack_lt.mpr (.inr ⟨rfl,.inr ⟨rfl,.inl ha⟩⟩))
  obtain ⟨l,t,m,r,rfl⟩ := row_all C x
  have he : i = l ∧ v = t := by
    rw [weave_row, weave_row, pack_lt] at hb hc
    have hli : i = l := le_antisymm (hb.elim le_of_lt (fun h => h.1.le))
      (hc.elim le_of_lt (fun h => h.1.le))
    subst l
    exact ⟨rfl, le_antisymm
      (((hb.resolve_left (lt_irrefl _)).2).elim le_of_lt (fun h => h.1.le))
      (((hc.resolve_left (lt_irrefl _)).2).elim le_of_lt (fun h => h.1.le))⟩
  obtain ⟨rfl,rfl⟩ := he
  have h₁ := row_lt R C hx hb
  have h₂ := row_lt R C hy hc
  exact ⟨m,h₁.1,h₂.1,h₁.2,h₂.2⟩

end

section
variable {J K L I V U : Type}
variable (R : I × V → J ≃ K) (C : J → U → L ≃ I)

def colHit (s : Quad J U L V → Bool) (j : J) (u : U) (b : L) :=
  decide (∃ v, s (pack j u b v) = true)

theorem row_seen {s : Quad J U L V → Bool} (i : I) (v : V) (j : J) (u : U)
    (hu : s (atRow C i v j u)) : rowHit C s i v j := decide_eq_true ⟨u,hu⟩

theorem col_seen {s : Quad J U L V → Bool} (i : I) (v : V) (j : J) (u : U)
    (hu : s (atRow C i v j u)) : colHit s j u ((C j u).symm i) := decide_eq_true ⟨v,hu⟩

def sl [Fintype U] (D : U → L ≃ I) (q : U → L → Bool) (w : U → L → ℝ) (i : I) :=
  𝔼 u, takeW (q u ((D u).symm i)) (w u ((D u).symm i))

def strip (w : Quad J U L V → ℝ) (j : J) (v : V) (u : U) (b : L) :=
  w (pack j u b v)

def supply [Fintype U] (q : J → U → L → Bool) (w : Quad J U L V → ℝ)
    (r : I × V) (j : J) := sl (C j) (q j) (strip w j r.2) r.1

theorem avg_rows [Fintype J] [Fintype U] [Fintype L] [Fintype V] [Fintype I]
    (w : Quad J U L V → ℝ) :
    (𝔼 x, w x) = 𝔼 r : I × V, 𝔼 j, 𝔼 u, w (atRow C r.1 r.2 j u) := by
  rw [avg_quad]
  calc
    _ = 𝔼 j, 𝔼 u, 𝔼 r : I × V, w (atRow C r.1 r.2 j u) := by
      apply avg_eq; intro j
      apply avg_eq; intro u
      rw [avg_pair]
      exact (avg_reindex (C j u).symm (fun b => 𝔼 v, w (pack j u b v))).symm
    _ = _ := by
      simp_rw [avg_swap (X := U) (Y := I × V)]
      rw [avg_swap]

variable [LinearOrder J] [LinearOrder K] [LinearOrder L] [LinearOrder I]
  [LinearOrder U] [LinearOrder V]

theorem col_free {s : Quad J U L V → Bool} (hs : Free (weave R C) s) (j : J) (u : U) :
    Free (C j u) (colHit s j u) := by
  let f := weave R C
  let T := fun r : J × U => (C r.1 r.2).symm
  let D := fun i v => (R (i,v)).symm
  have h : Free (weave T D) (fun y => s (f.symm y)) := by
    change Free f.symm _
    intro a b ha hb hab hxy
    obtain ⟨z,h₁,h₂,h₃,h₄⟩ := hs _ _ ha hb hxy (by change f _ < f _; simpa)
    exact ⟨f z,by simpa [f] using h₃,by simpa [f] using h₄,by simpa using h₁,by simpa using h₂⟩
  have he (b : L) : rowHit D (fun y => s (f.symm y)) j u (C j u b) = colHit s j u b := by
    have hx (v : V) : f.symm (atRow D j u (C j u b) v) = pack j u b v := by
      apply f.symm_apply_eq.mpr
      rfl
    simp only [rowHit, colHit, hx]
  intro a b ha hb hab hxy
  rw [← he] at ha hb
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := row_free T D h j u _ _ ha hb hxy (by simpa [T])
  simp only [T, Equiv.symm_apply_apply] at h₃ h₄
  exact ⟨(C j u).symm i,h₃,h₄,by simpa using h₁,by simpa using h₂⟩

variable [Fintype J] [Fintype U] [Fintype L] [Fintype V] [Fintype I]

theorem via_rows {s : Quad J U L V → Bool} (hs : Free (weave R C) s)
    {w : Quad J U L V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    valW s w ≤ 𝔼 r, score (R r) (supply C (colHit s) w r) := by
  unfold valW
  rw [avg_rows C]
  apply avg_le
  rintro ⟨i,v⟩
  refine le_trans ?_ (le_score (row_free R C hs i v) _)
  apply avg_le
  intro j
  change (𝔼 u, takeW (s (atRow C i v j u)) (w (atRow C i v j u))) ≤
    takeW (rowHit C s i v j) (sl (C j) (colHit s j) (strip w j v) i)
  have ht (b : Bool) (z : U → ℝ) : takeW b (𝔼 u, z u) = 𝔼 u, takeW b (z u) := by
    cases b <;> simp [takeW]
  unfold sl
  rw [ht]
  apply avg_le
  intro u
  cases hu : s (atRow C i v j u) with
  | false =>
    exact (takeW_bd (takeW_bd (hw (atRow C i v j u))).1).1
  | true =>
    have hr : rowHit C s i v j = true := row_seen C i v j u hu
    have hc : colHit s j u ((C j u).symm i) = true := col_seen C i v j u hu
    rw [hr,hc]
    exact le_rfl

end

/-! In a column group the total available weight at i, before making
any selection, has a uniform mean and a small expected excess. This
controls the p-th moment even if the choices depend on all samples. -/

section
variable {L I U Ω : Type} [Fintype L] [Fintype I] [Fintype U] [Fintype Ω]
  [Nonempty L] [Nonempty I] [Nonempty U] [Nonempty Ω]
  [LinearOrder L] [LinearOrder I] [DecidableEq U]
  {B : Ω → L ≃ I} {p d b : ℝ}

omit [Fintype L] [Fintype I] [Nonempty L] [Nonempty I] [LinearOrder L] [LinearOrder I] [DecidableEq U] in
theorem sl_bd (D : U → L ≃ I) (q : U → L → Bool)
    {w : U → L → ℝ} (hw : ∀ u l, w u l ∈ Set.Icc 0 1) (i : I) :
    sl D q w i ∈ Set.Icc 0 1 :=
  ⟨avg_nn fun u => (takeW_bd (hw u _).1).1,
    avg_lt_top fun u => (takeW_bd (hw u _).1).2.trans (hw u _).2⟩

omit [Nonempty L] [Nonempty I] [Nonempty U] [DecidableEq U] in
theorem sl_first (D : U → L ≃ I) (q : U → L → Bool)
    (w : U → L → ℝ) (hq : ∀ u, Free (D u) (q u)) :
    (𝔼 i, sl D q w i) ≤ 𝔼 u, score (D u) (w u) := by
  unfold sl
  rw [avg_swap]
  apply avg_le
  intro u
  rw [avg_reindex (D u).symm (fun l => takeW (q u l) (w u l))]
  exact le_score (hq u) _

def mass (D : U → L ≃ I) (w : U → L → ℝ) (i : I) := 𝔼 u, w u ((D u).symm i)
def scaleP (p : ℝ) (w : U → L → ℝ) := (𝔼 u, 𝔼 l, w u l ^ p) ^ p⁻¹

def cap (p : ℝ) (D : U → L ≃ I) (w : U → L → ℝ) :=
  scaleP p w ^ (p-1) * (𝔼 u, score (D u) (w u)) +
    𝔼 i, max (mass D w i - scaleP p w) 0

omit [Nonempty L] [Nonempty I] [DecidableEq U] in
theorem sl_cap (hp : 1 < p) (hp2 : p ≤ 2)
    (D : U → L ≃ I) (q : U → L → Bool)
    {w : U → L → ℝ} (hw : ∀ u l, w u l ∈ Set.Icc 0 1) (hq : ∀ u, Free (D u) (q u)) :
    (𝔼 i, sl D q w i ^ p) ≤ cap p D w := by
  have hs : 0 ≤ scaleP p w := rpow_nonneg
    (avg_nn fun u => avg_nn fun l => rpow_nonneg (hw u l).1 _) _
  calc
    _ ≤ 𝔼 i, (scaleP p w ^ (p-1) * sl D q w i + max (mass D w i - scaleP p w) 0) := by
      apply avg_le
      intro i
      exact pow_chord hp hp2 (sl_bd D q hw i).1 (avg_le fun u => (takeW_bd (hw u _).1).2)
        (avg_lt_top fun u => (hw u _).2) hs
    _ ≤ _ := by
      rw [expect_add_distrib, ← mul_expect]
      exact add_le_add (mul_le_mul_of_nonneg_left (sl_first D q w hq) (by positivity)) le_rfl

theorem avg_cap (hp : 1 < p) (hb : 0 ≤ b) (hB : Bound B p b) (hm : Mixed B)
    (hd : 0 < d) (hd1 : d ≤ 1) (hcard : 1 ≤ Fintype.card U * d ^ 2)
    {w : U → L → ℝ} (hw : ∀ u l, w u l ∈ Set.Icc 0 1) :
    (𝔼 o : U → Ω, cap p (fun u => B (o u)) w) ≤ b * (𝔼 u, 𝔼 l, w u l ^ p) + 2 * d := by
  have hp0 : 0 < p := by linarith
  have hw0 (u : U) (l : L) : 0 ≤ w u l := (hw u l).1
  have hz : 0 ≤ 𝔼 u, 𝔼 l, w u l ^ p :=
    avg_nn fun u => avg_nn fun l => rpow_nonneg (hw0 u l) _
  have hs : 0 ≤ scaleP p w := rpow_nonneg hz _
  unfold cap
  rw [expect_add_distrib, ← mul_expect]
  apply add_le_add
  · rw [avg_swap]
    have ht : (𝔼 u, 𝔼 o : U → Ω, score (B (o u)) (w u)) ≤ b * scaleP p w := by
      calc
        _ ≤ 𝔼 u, b * pm p (w u) := by
          apply avg_le
          intro u
          rw [avg_eval u (fun z => score (B z) (w u))]
          exact hB _ (hw0 u)
        _ ≤ _ := by
          rw [← mul_expect]
          exact mul_le_mul_of_nonneg_left (pm_avg hp.le hw0) hb
    refine le_trans (mul_le_mul_of_nonneg_left ht (rpow_nonneg hs _)) ?_
    rw [mul_left_comm, ← rpow_add_one' hs (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel,
      scaleP, rpow_inv_rpow hz hp0.ne']
  · rw [avg_swap]
    apply avg_lt_top
    intro i
    apply excess hd hd1 hcard (fun u z => w u ((B z).symm i)) (fun u z => hw u _)
    simp_rw [hm i]
    exact (avg_le (fun u => avg_le_pm hp.le (hw0 u))).trans (pm_avg hp.le hw0)

end

/-! Combining the moment estimates. Conditioning first on the columns
leaves the row orders independent. There is no assumption that the
independent sets in the columns were chosen before seeing the rows. -/

section
variable {J K L I V U Ω Γ : Type}
  [Fintype J] [Fintype L] [Fintype I] [Fintype U] [Fintype V]
  [Fintype Ω] [Fintype Γ] [Nonempty J] [Nonempty L] [Nonempty I]
  [Nonempty U] [Nonempty V] [Nonempty Ω] [Nonempty Γ]
  [LinearOrder J] [LinearOrder K] [LinearOrder L] [LinearOrder I]
  [LinearOrder U] [LinearOrder V]
  {A : Ω → J ≃ K} {B : Γ → L ≃ I} {p a b d : ℝ}

def totalCap (p : ℝ) (C : J → U → L ≃ I) (w : Quad J U L V → ℝ) :=
  𝔼 v, 𝔼 j, cap p (C j) (strip w j v)

omit [Nonempty J] [Nonempty I] [Nonempty U] [Nonempty V] [LinearOrder J] [LinearOrder U] [LinearOrder V] in
theorem total_nn (p : ℝ) (C : J → U → L ≃ I) {w : Quad J U L V → ℝ}
    (hw : ∀ x, w x ∈ Set.Icc 0 1) : 0 ≤ totalCap p C w := by
  apply avg_nn; intro v
  apply avg_nn; intro j
  have hs : 0 ≤ scaleP p (strip w j v) := rpow_nonneg
    (avg_nn fun u => avg_nn fun l => rpow_nonneg (hw (pack j u l v)).1 _) _
  exact add_nonneg (mul_nonneg (rpow_nonneg hs _)
    (avg_nn fun u => (score_bd (C j u) (fun l => hw (pack j u l v))).1))
      (avg_nn fun i => le_max_right _ _)

omit [Nonempty J] [Nonempty L] [LinearOrder J] [LinearOrder U] [LinearOrder V] in
set_option maxHeartbeats 350000 in
theorem avg_supply (hp : 1 < p) (hp2 : p ≤ 2)
    (C : J → U → L ≃ I) (q : J → U → L → Bool) {w : Quad J U L V → ℝ}
    (hw : ∀ x, w x ∈ Set.Icc 0 1) (hq : ∀ j u, Free (C j u) (q j u)) :
    (𝔼 r, pm p (supply C q w r)) ≤ totalCap p C w ^ p⁻¹ := by
  have hnn (r : I × V) (j : J) : 0 ≤ supply C q w r j :=
    (sl_bd (C j) (q j) (fun u l => hw (pack j u l r.2)) r.1).1
  have hh (v : V) (j : J) :
      (𝔼 i, supply C q w (i,v) j ^ p) ≤ cap p (C j) (strip w j v) := by
    unfold supply
    exact sl_cap hp hp2 (C j) (q j) (w := strip w j v) (fun u l => hw _) (hq j)
  have hsum : (𝔼 r, 𝔼 j, supply C q w r j ^ p) ≤ totalCap p C w := by
    unfold totalCap
    rw [avg_pair, avg_swap]
    apply avg_le
    intro v
    rw [avg_swap]
    exact avg_le (hh v)
  have hp0 : 0 < p := by linarith
  have hx : 0 ≤ 𝔼 r, 𝔼 j, supply C q w r j ^ p :=
    avg_nn fun r => avg_nn fun j => rpow_nonneg (hnn r j) p
  exact (pm_avg hp.le (w := supply C q w) hnn).trans
    (rpow_le_rpow hx hsum (inv_nonneg.mpr hp0.le))

omit [Nonempty L] in
theorem rows_estimate (hp : 1 < p) (hp2 : p ≤ 2) (ha : 0 ≤ a) (hA : Bound A p a)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hcard : (Fintype.card (J → U → L → Bool) : ℝ) ≤ exp (Fintype.card (I × V) * d ^ 2))
    (C : J → U → L ≃ I) {w : Quad J U L V → ℝ} (hw : ∀ x, w x ∈ Set.Icc 0 1) :
    (𝔼 o : I × V → Ω, score (weave (fun r => A (o r)) C) w) ≤
      a * totalCap p C w ^ p⁻¹ + 2 * d := by
  let R := fun (o : I × V → Ω) r => A (o r)
  let S := fun o => best (weave (R o) C) w
  let g := fun o => colHit (S o)
  let f := fun (q : J → U → L → Bool) r z => score (A z) (supply C q w r)
  have hw' (q : J → U → L → Bool) (r : I × V) (j : J) :
      supply C q w r j ∈ Set.Icc 0 1 :=
    sl_bd (C j) (q j) (fun u l => hw (pack j u l r.2)) _
  have hf (q : J → U → L → Bool) (r : I × V) (z : Ω) : f q r z ∈ Set.Icc 0 1 :=
    score_bd (A z) (hw' q r)
  calc
    _ ≤ 𝔼 o, 𝔼 r, f (g o) r (o r) := avg_le fun o =>
      via_rows (R o) C (best_free _ w) (fun x => (hw x).1)
    _ ≤ _ := by
      refine (adapt hd hd1 hcard f hf g).trans (add_le_add ?_ le_rfl)
      apply avg_lt_top
      intro o
      calc
        _ ≤ 𝔼 r, a * pm p (supply C (g o) w r) :=
          avg_le fun r => hA _ (fun j => (hw' (g o) r j).1)
        _ ≤ _ := by
          rw [← mul_expect]
          exact mul_le_mul_of_nonneg_left
            (avg_supply hp hp2 C (g o) hw (col_free (R o) C (best_free _ w))) ha

omit [LinearOrder V] in
theorem avg_total (hp : 1 < p) (hb : 0 ≤ b) (hB : Bound B p b) (hm : Mixed B)
    (hd : 0 < d) (hd1 : d ≤ 1) (hcard : 1 ≤ Fintype.card U * d ^ 2)
    {w : Quad J U L V → ℝ} (hw : ∀ x, w x ∈ Set.Icc 0 1) :
    (𝔼 o : J → U → Γ, totalCap p (fun j u => B (o j u)) w) ≤
      b * (𝔼 x, w x ^ p) + 2 * d := by
  unfold totalCap
  rw [avg_swap]
  calc
    _ ≤ 𝔼 v, 𝔼 j, (b * (𝔼 u, 𝔼 l, w (pack j u l v) ^ p) + 2 * d) := by
      apply avg_le; intro v
      rw [avg_swap]
      apply avg_le; intro j
      rw [avg_eval j (fun z : U → Γ => cap p (fun u => B (z u)) (strip w j v))]
      exact avg_cap hp hb hB hm hd hd1 hcard (fun u l => hw (pack j u l v))
    _ = _ := by
      simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      rw [avg_quad, avg_swap]
      congr 2
      apply avg_eq
      intro j
      rw [avg_swap]
      exact avg_eq fun u => avg_swap _

end

section
variable {J K L I V U Ω Γ : Type}

def composeG (U V : Type) {J K L I Ω Γ : Type}
    (A : Ω → J ≃ K) (B : Γ → L ≃ I)
    (t : (J → U → Γ) × (I × V → Ω)) : Quad J U L V ≃ Quad I V K U :=
  weave (fun r => A (t.2 r)) (fun j u => B (t.1 j u))

variable [Fintype J] [Fintype L] [Fintype I] [Fintype U] [Fintype V]
  [Fintype Ω] [Fintype Γ] [Nonempty J] [Nonempty L] [Nonempty I]
  [Nonempty U] [Nonempty V] [Nonempty Ω] [Nonempty Γ]
  [LinearOrder J] [LinearOrder K] [LinearOrder L] [LinearOrder I]
  [LinearOrder U] [LinearOrder V]
  {A : Ω → J ≃ K} {B : Γ → L ≃ I} {p a b d : ℝ}

set_option maxHeartbeats 1000000 in
theorem compose_bd (hp : 1 < p) (hp2 : p ≤ 2) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hA : Bound A p a) (hb : 0 ≤ b) (hB : Bound B p b) (hm : Mixed B)
    (hd : 0 < d) (hd1 : d ≤ 1) (hU : 1 ≤ Fintype.card U * d ^ 2)
    (hV : (Fintype.card (J → U → L → Bool) : ℝ) ≤ exp (Fintype.card (I × V) * d ^ 2))
    {w : Quad J U L V → ℝ} (hw : ∀ x, w x ∈ Set.Icc 0 1) :
    (𝔼 t, score (composeG U V A B t) w) ≤
      a * b ^ p⁻¹ * pm p w + ((2*d) ^ p⁻¹ + 2*d) := by
  have hp0 : 0 < p := by linarith
  let T := fun (o : J → U → Γ) => totalCap p (fun j u => B (o j u)) w
  have ht (o : J → U → Γ) : 0 ≤ T o := total_nn p _ hw
  have hw' : 0 ≤ 𝔼 x, w x ^ p := avg_nn fun x => rpow_nonneg (hw x).1 _
  have hmain : (𝔼 o, T o ^ p⁻¹) ≤ (b * (𝔼 x, w x ^ p) + 2*d) ^ p⁻¹ := by
    refine (avg_le_pm hp.le (fun o => rpow_nonneg (ht o) p⁻¹)).trans ?_
    unfold pm
    simp_rw [fun o => rpow_inv_rpow (ht o) hp0.ne']
    exact rpow_le_rpow (avg_nn ht) (avg_total hp hb hB hm hd hd1 hU hw) (by positivity)
  rw [avg_pair]
  calc
    _ ≤ 𝔼 o, (a * T o ^ p⁻¹ + 2*d) := avg_le fun o =>
      rows_estimate hp hp2 ha hA hd hd1 hV (fun j u => B (o j u)) hw
    _ ≤ a * ((b * (𝔼 x, w x ^ p)) ^ p⁻¹ + (2*d) ^ p⁻¹) + 2*d := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmain.trans
        (rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
          (inv_lt_one_of_one_lt₀ hp).le)) ha) le_rfl
    _ ≤ _ := by
      rw [mul_rpow hb hw']
      unfold pm
      linarith [mul_le_mul_of_nonneg_right ha1 (rpow_nonneg (by positivity : 0 ≤ 2*d) p⁻¹)]

end

/-! Remove the restriction to [0,1] by truncating at a large multiple
of the p-mean. -/

section
variable {X Y Ω : Type} [Fintype X] [Fintype Ω] [Nonempty X] [Nonempty Ω]
  [LinearOrder X] [LinearOrder Y]
  {G : Ω → X ≃ Y} {p c e L : ℝ}

theorem cut_scalar (hp : 1 < p) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 < z) (s : Bool) :
    takeW s w ≤ z * takeW s (min (w / z) 1) + w ^ p / z ^ (p-1) := by
  have hh : 0 ≤ w ^ p / z ^ (p-1) := by positivity
  cases s
  · simpa [takeW] using hh
  simp only [takeW, if_true]
  rcases le_total w z with h | h
  · rw [min_eq_left ((div_le_one hz).mpr h), mul_div_cancel₀ _ hz.ne']
    exact le_add_of_nonneg_right hh
  rw [min_eq_right ((one_le_div hz).mpr h)]
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ w * w ^ (p-1) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hz.le h (by linarith)) hw
    _ = w ^ p := by
      rw [mul_comm, ← rpow_add_one' hw (by linarith : p-1+1 ≠ 0), sub_add_cancel]

theorem cut_bound (hp : 1 < p) (hc : 0 ≤ c) (hL : 0 < L)
    (h : ∀ w, (∀ x, w x ∈ Set.Icc (0:ℝ) 1) → (𝔼 o, score (G o) w) ≤ c * pm p w + e) :
    Bound G p (c + L * e + 1 / L ^ (p-1)) := by
  intro w hw
  have hp0 : 0 < p := by linarith
  rcases (pm_nn p hw).eq_or_lt with h0 | hm
  · rw [← h0, mul_zero]
    exact avg_lt_top fun o => (avg_le (fun i => (takeW_bd (b := best (G o) w i) (hw i)).2)).trans
      ((avg_le_pm hp.le hw).trans h0.ge)
  let z := L * pm p w
  have hz : 0 < z := mul_pos hL hm
  let v := fun i => min (w i / z) 1
  have hv (i : X) : v i ∈ Set.Icc 0 1 :=
    ⟨le_min (div_nonneg (hw i) hz.le) zero_le_one, min_le_right _ _⟩
  have hpm : pm p v ≤ pm p w / z := by
    apply (rpow_le_rpow_iff (pm_nn _ (fun i => (hv i).1)) (by positivity) hp0).mp
    rw [pm_pow hp0 (fun i => (hv i).1), div_rpow hm.le hz.le, pm_pow hp0 hw, expect_div]
    exact avg_le fun i => by
      rw [← div_rpow (hw i) hz.le]
      exact rpow_le_rpow (hv i).1 (min_le_left _ _) hp0.le
  have htail : (𝔼 i, w i ^ p / z ^ (p - 1)) = (1 / L ^ (p-1)) * pm p w := by
    rw [← expect_div, ← pm_pow hp0 hw]
    unfold z
    rw [mul_rpow hL.le hm.le, rpow_sub hm p 1, rpow_one]
    have hpow : 0 < pm p w ^ p := by positivity
    field_simp
  calc
    _ ≤ 𝔼 o, (z * score (G o) v + (𝔼 i, w i ^ p / z ^ (p-1))) := by
      apply avg_le
      intro o
      have hs := le_score (best_free (G o) w) v
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hs hz.le) le_rfl)
      unfold score valW
      rw [mul_expect, ← expect_add_distrib]
      exact avg_le fun i => cut_scalar hp (hw i) hz _
    _ ≤ z * (c * (pm p w / z) + e) + 1 / L ^ (p-1) * pm p w := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, htail]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((h v hv).trans (add_le_add (mul_le_mul_of_nonneg_left hpm hc) le_rfl)) hz.le) le_rfl
    _ = _ := by
      rw [mul_add, mul_left_comm z c, mul_div_cancel₀ _ hz.ne']
      unfold z
      ring

end

/-! Quantitative parameters. The key feature is that the logarithmic
cost of the first factor doubles but that of the second does not. -/

def Can (p a s : ℝ) : Prop :=
  ∃ (X Y Ω : Type) (_ : LinearOrder X) (_ : LinearOrder Y)
    (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Ω)
    (_ : Nonempty X) (_ : Nonempty Y) (_ : Nonempty Ω) (A : Ω → X ≃ Y),
      log (Fintype.card X) ≤ s ∧ Bound A p a

theorem Can.mono {p a s b t : ℝ} (h : Can p a s) (hab : a ≤ b) (hst : s ≤ t) :
    Can p b t := by
  obtain ⟨X,Y,Ω,ox,oy,fx,fy,fo,nx,ny,no,A,hs,ha⟩ := h
  exact ⟨X,Y,Ω,ox,oy,fx,fy,fo,nx,ny,no,A,hs.trans hst,
    fun w hw => (ha w hw).trans (mul_le_mul_of_nonneg_right hab (pm_nn p hw))⟩

theorem Can.start {p : ℝ} (hp : 1 < p) :
    Can p ((2/5 : ℝ) ^ (1 - p⁻¹)) (log 5) :=
  ⟨Fin 5,Fin 5,Unit,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,_,by simp,pentagon_bound hp⟩

def countD (d : ℝ) := ⌈1 / d ^ 2⌉₊

theorem countD_pos {d : ℝ} (hd : 0 < d) : 0 < countD d :=
  Nat.ceil_pos.mpr (by positivity)

theorem countD_lb {d : ℝ} (hd : 0 < d) : 1 ≤ countD d * d ^ 2 :=
  (div_le_iff₀ (by positivity : 0 < d ^ 2)).mp (Nat.le_ceil _)

theorem countD_log {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    log (countD d) ≤ 1 - 2 * log d := by
  have hh : (countD d : ℝ) ≤ 2 / d ^ 2 := by
    have h := (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1 / d ^ 2)).le
    have h2 : 1 ≤ 1 / d ^ 2 := (le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr (by nlinarith)
    exact h.trans (by rw [show 2 / d ^ 2 = 1 / d ^ 2 + 1 / d ^ 2 by ring]; linarith)
  refine (log_le_log (by exact_mod_cast countD_pos hd) hh).trans ?_
  rw [log_div (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem choices_bound (J L I : Type) [Fintype J] [Fintype L] [Fintype I]
    [DecidableEq J] [DecidableEq L] (he : Fintype.card L = Fintype.card I)
    {d : ℝ} (hd : 0 < d) :
    (Fintype.card (J → Fin (countD d) → L → Bool) : ℝ) ≤
      exp (Fintype.card (I × Fin (Fintype.card J * countD d * countD d)) * d ^ 2) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, he]
  have htwo : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ ((exp 1 ^ Fintype.card I) ^ countD d) ^ Fintype.card J := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (countD_lb hd)
        (show 0 ≤ (Fintype.card J : ℝ) * countD d * Fintype.card I by positivity)
      linarith

theorem cost_bound (J L : Type) [Fintype J] [Fintype L] [Nonempty J] [Nonempty L]
    {d s t : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hJ : log (Fintype.card J) ≤ s) (hL : log (Fintype.card L) ≤ t) :
    log (Fintype.card (Quad J (Fin (countD d)) L
      (Fin (Fintype.card J * countD d * countD d)))) ≤ 2*s+t+3*(1-2*log d) := by
  have hc := countD_pos hd
  rw [← Fintype.card_congr packEquiv]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  repeat rw [log_mul (by positivity) (by positivity)]
  linarith [countD_log hd hd1]

set_option maxHeartbeats 900000 in
theorem Can.step {p a b d s t H : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hH : 0 < H) (hA : Can p a s) (hB : Can p b t) :
    Can p (a * (2 ^ (1 - p⁻¹) * b) ^ p⁻¹ +
      H * ((2*d) ^ p⁻¹ + 2*d) + 1 / H ^ (p-1)) (2*s+t+3*(1-2*log d)) := by
  obtain ⟨J,K,Ω,oj,ok,fj,fk,fo,nj,nk,no,A,hJ,hA⟩ := hA
  obtain ⟨L,I,Γ,ol,oi,fl,fi,fg,nl,ni,ng,B,hL,hB⟩ := hB
  let U := Fin (countD d)
  let V := Fin (Fintype.card J * countD d * countD d)
  have hl : Fintype.card L = Fintype.card I :=
    Fintype.card_congr (B (Classical.choice ng))
  have hc := countD_pos hd
  have : NeZero (countD d) := ⟨(countD_pos hd).ne'⟩
  have : NeZero (Fintype.card J * countD d * countD d) := ⟨by positivity⟩
  have : NeZero (Fintype.card L) := ⟨by positivity⟩
  let e : L ≃o Fin (Fintype.card L) := (Fintype.orderIsoFinOfCardEq L rfl).symm
  let T := spin B e
  let G := composeG U V A T
  refine ⟨Quad J U L V, Quad I V K U, (J → U → Γ × Fin (Fintype.card L)) × (I × V → Ω),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G, cost_bound J L hd hd1 hJ hL, ?_⟩
  apply cut_bound hp (by positivity) hH
  intro w hw
  have hu : 1 ≤ (Fintype.card U : ℝ) * d ^ 2 := by simpa [U] using countD_lb hd
  exact compose_bd hp hp2 ha ha1 hA (by positivity) (spin_bound hp.le hb hB e)
    (spin_mixed B e) hd hd1 hu (choices_bound J L I hl hd) hw

section

theorem split_parameters {K : ℝ} (hK : 1 < K) :
    ∃ a b p : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 1 < p ∧ p ≤ 2 ∧
      2 * a ^ K + b ^ K < 1 ∧ 1 ≤ a + b * p⁻¹ := by
  let a := (1/16 : ℝ) ^ (K-1)⁻¹
  let b := 1 - a/4
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := rpow_lt_one (by norm_num) (by norm_num) (by
    apply inv_pos.mpr; linarith)
  have hb : 0 < b := by unfold b; linarith
  have hb1 : b < 1 := by unfold b; linarith
  refine ⟨a,b,b⁻¹,ha,ha1,hb,hb1,(one_lt_inv₀ hb).mpr hb1,?_,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hb]
    unfold b
    linarith
  · have hpow : a ^ K = 1/16 * a := by
      have h : a ^ (K-1) = 1/16 := rpow_inv_rpow (by norm_num) (by linarith)
      have h' := rpow_add_one ha.ne' (K-1)
      rwa [sub_add_cancel,h] at h'
    rw [hpow]
    have hle := rpow_le_self_of_le_one hb.le hb1.le hK.le
    unfold b at *
    linarith
  · rw [inv_inv]
    unfold b
    nlinarith

theorem slack {p : ℝ} (hp : 1 < p) :
    ∃ H c t₀ : ℝ, 0 < H ∧ H ≤ 1 ∧ 0 ≤ c ∧ 0 < t₀ ∧
      ((2/5 : ℝ) ^ (1-p⁻¹)) ≤ H * exp (-t₀) ∧
      H * (2 ^ (1-p⁻¹) * H) ^ p⁻¹ + 3 * exp (-c) ≤ H := by
  have hp0 : 0 < p := by linarith
  have he : 0 < 1-p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  let M := (2/5 : ℝ) ^ (1-p⁻¹)
  let H := (9/20 : ℝ) ^ (1-p⁻¹)
  have hm : 0 < M := by unfold M; positivity
  have hH : 0 < H := by unfold H; positivity
  have hH1 : H < 1 := rpow_lt_one (by norm_num) (by norm_num) he
  have hMH : M < H := rpow_lt_rpow (by norm_num) (by norm_num) he
  let q := (2 ^ (1-p⁻¹) * H) ^ p⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by
    apply rpow_lt_one (by positivity) _ (by positivity)
    unfold H
    rw [← mul_rpow (by norm_num) (by norm_num)]
    exact rpow_lt_one (by norm_num) (by norm_num) he
  let y := (H - H*q)/3
  have hy : 0 < y := by unfold y; nlinarith
  have hy1 : y ≤ 1 := by unfold y; nlinarith
  refine ⟨H,-log y,-log (M/H),hH,hH1.le,neg_nonneg.mpr (log_nonpos hy.le hy1),
    neg_pos.mpr (log_neg (by positivity) ((div_lt_one hH).mpr hMH)),?_,?_⟩
  · rw [neg_neg, exp_log (by positivity), mul_div_cancel₀ _ hH.ne']
  · rw [neg_neg, exp_log hy]
    change H * q + 3 * y ≤ H
    unfold y
    linarith

theorem errors {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ∃ d L : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < L ∧
      L * ((2*d) ^ p⁻¹ + 2*d) + 1 / L ^ (p-1) ≤ 3 * exp (-c) * exp (-t) ∧
      3*(1-2*log d) ≤ D*(1+t) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p-1 := by linarith
  let m := p * (1 + (p-1)⁻¹)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨9 + 6*m*(1+c),by positivity,?_⟩
  intro t ht
  let l := (c+t)/(p-1)
  let r := -(c+t) - l
  let d := exp (r*p) / 2
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : r ≤ 0 := by unfold r; linarith
  have hrp : r*p ≤ r := by nlinarith
  have hde : 2*d = exp (r*p) := by unfold d; ring
  have hde1 : 2*d ≤ exp r := by rw [hde]; exact exp_le_exp.mpr hrp
  refine ⟨d,exp l,by unfold d; positivity,by linarith [exp_le_one_iff.mpr hr],exp_pos _,?_,?_⟩
  · have he : (2*d) ^ p⁻¹ = exp r := by
      rw [hde, exp_mul, rpow_rpow_inv (exp_pos _).le hp0.ne']
    have he' : exp l ^ (p-1) = exp (c+t) := by
      rw [← exp_mul, show l * (p-1) = c+t from div_mul_cancel₀ _ hq.ne']
    have hex : exp l * exp r = exp (-(c+t)) := by
      rw [← exp_add, show l+r = -(c+t) by unfold r; ring]
    rw [he, he', one_div, ← exp_neg, mul_assoc, ← exp_add, ← neg_add]
    linarith [mul_le_mul_of_nonneg_left hde1 (exp_pos l).le]
  · have hd : log d = -(m * (c+t)) - log 2 := by
      unfold d
      rw [log_div (exp_pos _).ne' (by norm_num), log_exp]
      unfold r l m
      ring
    rw [hd]
    have hh : m * (c+t) ≤ m * ((1+c)*(1+t)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hm.le
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end

theorem budget {D K g s : ℝ} (hD : 0 < D) (hK : 1 < K) (hg : 0 < g) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, s ≤ t →
      log 5 ≤ C * t ^ K ∧ D*(1+t) ≤ C * g * t ^ K := by
  let C := max (5 / s ^ K) (D * (1+s) / (g * s ^ K))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro t hst
  have ht := hs.trans_le hst
  constructor
  · have hh : 5 ≤ C * s ^ K := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
    exact (show log 5 ≤ 5 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]).trans
      (hh.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le hst (by linarith)) hC.le))
  · have hh : D * (1+s) ≤ C * (g*s^K) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    have hr := (one_le_div hs).mpr hst
    calc
      _ ≤ D * (1+s) * (t/s) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hD.le
        rw [add_mul, one_mul, mul_div_cancel₀ _ hs.ne']
        linarith
      _ ≤ C * (g*s^K) * (t/s)^K := mul_le_mul hh (self_le_rpow_of_one_le hr hK.le)
        (by positivity) (by positivity)
      _ = _ := by rw [div_rpow ht.le hs.le]; field_simp

theorem main_term {a b p H c t : ℝ} (ht : 0 ≤ t) (hH : 0 < H)
    (hgain : 1 ≤ a + b * p⁻¹)
    (hsl : H * (2 ^ (1-p⁻¹) * H) ^ p⁻¹ + 3 * exp (-c) ≤ H) :
    (H * exp (-(a*t))) * (2 ^ (1-p⁻¹) * (H * exp (-(b*t)))) ^ p⁻¹ +
      3 * exp (-c) * exp (-t) ≤ H * exp (-t) := by
  let q := (2 ^ (1-p⁻¹) * H) ^ p⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have he : exp (-(a*t) + -(b*t) * p⁻¹) ≤ exp (-t) := by
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hgain ht]
  rw [← mul_assoc (2 ^ (1-p⁻¹)) H, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hH.le hq)
  rw [exp_add] at hh
  change H * exp (-(a*t)) * (q * exp (-(b*t)*p⁻¹)) + _ ≤ _
  change H * q + _ ≤ H at hsl
  linarith [mul_le_mul_of_nonneg_right hsl (exp_pos (-t)).le]

/-- For each fixed K above 1, reach independence ratio exp(-t) at
logarithmic cost O(t^K). Use a very asymmetric split. -/
theorem grow {K : ℝ} (hK : 1 < K) :
    ∃ p C s : ℝ, 1 < p ∧ 0 < C ∧ 0 < s ∧ ∀ t : ℝ, s ≤ t →
      Can p (exp (-t)) (C * t ^ K) := by
  obtain ⟨a,b,p,ha,ha1,hb,hb1,hp,hp2,hsize,hgain⟩ := split_parameters hK
  obtain ⟨H,c,T,hH,hH1,hc,hT,hbase,hsl⟩ := slack hp
  obtain ⟨D,hD,he⟩ := errors hp hc
  let s := min a b * T
  let Δ := (1 - max a b) * T
  have hs : 0 < s := mul_pos (lt_min ha hb) hT
  have hΔ : 0 < Δ := mul_pos (sub_pos.mpr (max_lt ha1 hb1)) hT
  obtain ⟨C,hC,hh⟩ := budget hD hK (sub_pos.mpr hsize) hs
  have induction_bound (n : ℕ) (t : ℝ) (hst : s ≤ t) (htn : t ≤ n * Δ) :
      Can p (H * exp (-t)) (C * t ^ K) := by
    induction n generalizing t with
    | zero => simp only [Nat.cast_zero,zero_mul] at htn; linarith
    | succ n ih =>
      obtain ⟨h₁,h₂⟩ := hh t hst
      rcases le_total t T with htT | hTt
      · exact (Can.start hp).mono (hbase.trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (neg_le_neg htT)) hH.le)) h₁
      have ht := hs.trans_le hst
      have child (x : ℝ) (hx : min a b ≤ x) (hx' : x ≤ max a b) :
          Can p (H * exp (-(x*t))) (C * (x*t) ^ K) := by
        apply ih
        · exact mul_le_mul hx hTt hT.le ((lt_min ha hb).le.trans hx)
        · have hd : Δ ≤ (1-x) * t :=
            mul_le_mul (sub_le_sub_left hx' _) hTt hT.le
              (sub_nonneg.mpr (hx'.trans (max_lt ha1 hb1).le))
          rw [Nat.cast_succ] at htn
          linarith
      have hA := child a (min_le_left _ _) (le_max_left _ _)
      have hB := child b (min_le_right _ _) (le_max_right _ _)
      obtain ⟨d,L,hd,hd1,hL,her,hcost⟩ := he t ht.le
      have ha' : H * exp (-(a*t)) ≤ 1 := mul_le_one₀ hH1 (exp_pos _).le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      apply (Can.step hp hp2 (by positivity) ha' (by positivity) hd hd1 hL hA hB).mono
      · linarith only [her,main_term ht.le hH hgain hsl]
      · rw [mul_rpow ha.le ht.le, mul_rpow hb.le ht.le]
        linarith only [h₂,hcost]
  refine ⟨p,C,s,hp,hC,hs,?_⟩
  intro t hst
  obtain ⟨n,hn⟩ := exists_nat_ge (t / Δ)
  exact (induction_bound n t hst ((div_le_iff₀ hΔ).mp hn)).mono
    (mul_le_of_le_one_left (exp_pos _).le hH1) le_rfl

/-! From permutation diagrams to closed axis-parallel rectangles. -/

section
variable {X Y : Type} [Fintype X] [Fintype Y] [LinearOrder X] [LinearOrder Y]

def coord (x : X) : ℝ :=
  ((Fintype.orderIsoFinOfCardEq X rfl).symm x).val

theorem coord_strict : StrictMono (coord (X := X)) := by
  intro x y h
  exact Nat.cast_lt.mpr <| Fin.lt_def.mp ((Fintype.orderIsoFinOfCardEq X rfl).symm.strictMono h)

def pt (σ : X ≃ Y) (x : X) : Point := (coord x, coord (σ x))
def points (σ : X ≃ Y) : Finset Point := univ.image (pt σ)

theorem pt_inj (σ : X ≃ Y) : Function.Injective (pt σ) :=
  fun _ _ h => coord_strict.injective (congrArg Prod.fst h)

theorem points_size (σ : X ≃ Y) : (points σ).card = Fintype.card X := by
  rw [points, card_image_of_injective _ (pt_inj σ), card_univ]

def asPt (σ : X ≃ Y) (x : X) : points σ :=
  ⟨pt σ x, mem_image_of_mem _ (mem_univ _)⟩

theorem coord_between {x y z : X} (h : x < y)
    (hz : between (coord x) (coord y) (coord z)) : x ≤ z ∧ z ≤ y := by
  have hh := (coord_strict h).le
  simpa [between,min_eq_left hh,max_eq_right hh,coord_strict.le_iff_le] using hz

theorem color_free (σ : X ≃ Y) {m : ℕ} (f : points σ → Fin m)
    (hf : ∀ p q, neighbours (points σ) p q → f p ≠ f q) (k : Fin m) :
    Free σ (fun x => decide (f (asPt σ x) = k)) := by
  intro x y hx hy hxy hσ
  have he : f (asPt σ x) = f (asPt σ y) :=
    (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm
  by_contra hn
  apply hf _ _ _ he
  refine ⟨fun h => hxy.ne (pt_inj σ (congrArg Subtype.val h)),?_⟩
  rintro ⟨p,hp⟩ hpx hpy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := coord_between hxy hpx
  obtain ⟨h₃,h₄⟩ := coord_between hσ hpy
  by_cases hxz : x = z
  · subst z; exact .inl rfl
  by_cases hzy : z = y
  · subst z; exact .inr rfl
  exact False.elim (hn ⟨z,h₁.lt_of_ne hxz,h₂.lt_of_ne hzy,h₃.lt_of_ne
    (σ.injective.ne hxz),h₄.lt_of_ne (σ.injective.ne hzy)⟩)

theorem score_colors [Nonempty X] (σ : X ≃ Y) {m : ℕ} (f : points σ → Fin m)
    (hf : ∀ p q, neighbours (points σ) p q → f p ≠ f q) :
    1 ≤ m * score σ (fun _ => 1) := by
  let s := fun k x => decide (f (asPt σ x) = k)
  calc
    _ = ∑ k, valW (s k) (fun _ => 1) := by
      unfold valW
      rw [← avg_sum]
      simp [s, takeW]
    _ ≤ ∑ _ : Fin m, score σ (fun _ => 1) :=
      sum_le_sum fun k _ => le_score (color_free σ f hf k) _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end

theorem ratio_incompatible {p t S c k : ℝ} (h : Can p (exp (-t)) S)
    (hc : 0 < c) (hk : 0 < k)
    (hupper : ∀ P : Finset Point,
      ∃ m : ℕ, (m : ℝ) ≤ exp (c * (log ((P.card : ℝ) + 2)) ^ k) ∧
        ∃ f : P → Fin m, ∀ p q : P, neighbours P p q → f p ≠ f q) :
    t ≤ c * (S+2) ^ k := by
  obtain ⟨X,Y,Ω,ox,oy,fx,fy,fo,nx,ny,no,A,hs,hA⟩ := h
  let w := fun _ : X => (1:ℝ)
  have hn : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hlog : log ((Fintype.card X : ℝ)+2) ≤ S+2 := by
    have h' := log_le_log (by positivity : 0 < (Fintype.card X : ℝ)+2)
      (by linarith : (Fintype.card X : ℝ)+2 ≤ 3 * Fintype.card X)
    rw [log_mul (by norm_num) (by positivity)] at h'
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))]
  have hh : 1 ≤ exp (c * (S+2)^k) * exp (-t) := by
    calc
      _ ≤ 𝔼 o, exp (c * (S+2)^k) * score (A o) w := by
        apply le_expect univ_nonempty
        intro o _
        obtain ⟨m,hm,f,hf⟩ := hupper (points (A o))
        rw [points_size] at hm
        refine (score_colors (A o) f hf).trans (mul_le_mul_of_nonneg_right
          (hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (rpow_le_rpow (log_nonneg (by linarith)) hlog hk.le) hc.le))) ?_)
        exact (score_bd _ (w := w) (by simp [w])).1
      _ ≤ _ := by
        rw [← mul_expect]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa [pm,w,Fintype.expect_const] using hA w (by simp [w])
  rw [← exp_add, one_le_exp_iff] at hh
  linarith

theorem impossible {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (hk1 : k < 1)
    (hupper : ∀ P : Finset Point,
      ∃ m : ℕ, (m : ℝ) ≤ exp (c * (log ((P.card : ℝ) + 2)) ^ k) ∧
        ∃ f : P → Fin m, ∀ p q : P, neighbours P p q → f p ≠ f q) : False := by
  let K := (1+k⁻¹)/2
  have hK : 1 < K := by unfold K; linarith [(one_lt_inv₀ hk).mpr hk1]
  have he : 0 < 1-K*k := by unfold K; rw [div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ hk.ne']; linarith
  obtain ⟨p,C,s,_,hC,hs,hg⟩ := grow hK
  let M := c * (C+2)^k
  have hM : 0 < M := by unfold M; positivity
  let t := max (max 1 s) ((M+1) ^ (1-K*k)⁻¹)
  have ht : 1 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hts : s ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht0 : 0 < t := by linarith
  have hlt : M < t ^ (1-K*k) := by
    have h := rpow_le_rpow (by positivity : 0 ≤ (M+1) ^ (1-K*k)⁻¹)
      (show (M+1) ^ (1-K*k)⁻¹ ≤ t from le_max_right _ _) he.le
    rw [rpow_inv_rpow (by positivity) he.ne'] at h
    linarith
  have htk : 1 ≤ t ^ K := one_le_rpow ht (by linarith)
  have h₁ := ratio_incompatible (hg t hts) hc hk hupper
  have h₂ : t < t := by
    calc
      _ ≤ c * ((C+2) * t ^ K) ^ k := h₁.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (by linarith) hk.le) hc.le)
      _ = M * t ^ (K*k) := by rw [mul_rpow (by positivity) (by positivity), ← rpow_mul ht0.le, ← mul_assoc]
      _ < t ^ (1-K*k) * t ^ (K*k) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = t := by rw [← rpow_add ht0, sub_add_cancel, rpow_one]
  exact lt_irrefl _ h₂

end
end Lift
end OMA.S_e_rect_delaunay_chromatic

theorem OMA.disproof : ¬ (type_of% @OMA.S_e_rect_delaunay_chromatic.main) := by
  rintro ⟨c,k,hc,hk,hk1,h⟩
  exact OMA.S_e_rect_delaunay_chromatic.Lift.impossible hc hk hk1 h
