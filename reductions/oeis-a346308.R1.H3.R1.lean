import OMAReductions.R_oeis_a346308_R1

/-!
# OEIS A346308, R1.H3 via sparse returns

C(t) counts common positive Beatty values strictly below t.
At simultaneous near-integer returns of t/√2 and t/√3, a block occurs
both forward and in reverse. Each hypothesis requires some returns
whose discrepancy on one side is at most half the width already seen
in a prefix. That width grows without bound. No fixed bound, average
estimate or prescribed rank is assumed.
-/

-- Credit: @StarrySky123123 (sparse-return criterion, prefix reflection and width argument)
-- Credit: @Interne52105110 (statement), @thread3d (R1), @damred (R2)
-- Credit: @mjkang-estrella (simultaneous approximation and finite crossing certificate)
-- Credit: @jh005479-sudo (radius 117 crossing window, notes 895801 and 898125)
-- Source: https://oeis.org/A346308
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/reductions/oeis-a346308.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a346308.R2.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a346308.R2.H2.lean (via LTS Wiki)

namespace OMA.R_oeis_a346308_R1_H3_R1

open OMA.S_oeis_a346308 Real Finset Filter
open scoped Classical Topology

/-- At arbitrarily large scales M there is a simultaneous return with
discrepancy bounded from above by half the prefix width. The two prefix
indices witness a spread at least as large as the required amount. -/
def H1 : Prop :=
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  let D (n : ℕ) : ℝ := C n - n * (1 / √6)
  ∀ N : ℕ, ∃ M > N, ∃ t > M, ∃ u v : ℤ,
    10 * (M : ℝ) * |(t : ℝ) * (1 / √2) - u| < 1 ∧
    10 * (M : ℝ) * |(t : ℝ) * (1 / √3) - v| < 1 ∧
    ∃ i j : ℕ, 0 < i ∧ i ≤ M ∧ 0 < j ∧ j ≤ M ∧ 2 * D t ≤ D j - D i

/-- At arbitrarily large scales M there is a simultaneous return with
discrepancy bounded from below by minus half the prefix width. The two prefix
indices witness a spread at least as large as the required amount. -/
def H2 : Prop :=
  let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
  let D (n : ℕ) : ℝ := C n - n * (1 / √6)
  ∀ N : ℕ, ∃ M > N, ∃ t > M, ∃ u v : ℤ,
    10 * (M : ℝ) * |(t : ℝ) * (1 / √2) - u| < 1 ∧
    10 * (M : ℝ) * |(t : ℝ) * (1 / √3) - v| < 1 ∧
    ∃ i j : ℕ, 0 < i ∧ i ≤ M ∧ 0 < j ∧ j ≤ M ∧ -(2 * D t) ≤ D j - D i

/-! ## Auxiliary facts from R2 and the approximation part of R2.H1 -/

lemma event_iff {x : ℝ} (hx : 0 < x) (hirr : Irrational x) (n : ℕ) :
    InBeatty x n ↔ ⌊(n:ℝ)*(1/x)⌋ < ⌊((n:ℝ)+1)*(1/x)⌋ := by
  simp only [← div_eq_mul_one_div]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨h₁,h₂⟩ := (Nat.floor_eq_iff (show 0 ≤ (k:ℝ)*x by positivity)).mp he.symm
    have ht : n < (k:ℝ)*x := h₁.lt_of_ne ((hirr.natCast_mul hk.ne').ne_nat n).symm
    have h₃ := Int.floor_lt.mpr ((div_lt_iff₀ hx).mpr ht : (n:ℝ)/x < ((k:ℤ):ℝ))
    have h₄ := Int.le_floor.mpr ((le_div_iff₀ hx).mpr h₂.le : ((k:ℤ):ℝ) ≤ ((n:ℝ)+1)/x)
    exact h₃.trans_le h₄
  · intro h
    let l := ⌊((n:ℝ)+1)/x⌋
    have hl : (n:ℝ)/x < (l:ℝ) := Int.floor_lt.mp h
    have hk : 0 < l := by
      have : 0 < (l:ℝ) := lt_of_le_of_lt (by positivity) hl
      exact_mod_cast this
    let k := l.toNat
    have kk : 0 < k := by omega
    have e : (k:ℝ) = (l:ℝ) := by exact_mod_cast (show (k:ℤ)=l by omega)
    have u : (k:ℝ)*x ≤ n+1 := (le_div_iff₀ hx).mp (e.le.trans (Int.floor_le _))
    refine ⟨k,kk,((Nat.floor_eq_iff (by positivity : 0 ≤ (k:ℝ)*x)).mpr ⟨?_,?_⟩).symm⟩
    · rw [e]; exact ((div_lt_iff₀ hx).mp hl).le
    · exact u.lt_of_ne (by simpa using (hirr.natCast_mul kk.ne').ne_nat (n+1))

lemma irrThree : Irrational (√3) := by
  have h : ¬ IsSquare (3 : ℕ) := by decide +kernel
  simpa using (irrational_sqrt_natCast_iff.mpr h)

lemma roots_bounds :
    (1.4142:ℝ) < √2 ∧ √2 < 1.4143 ∧ (1.7320:ℝ) < √3 ∧ √3 < 1.7321 ∧
    (2.4494:ℝ) < √6 ∧ √6 < 2.4495 := by
  have h₂ := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₆ := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have h₂' := sqrt_nonneg (2:ℝ)
  have h₃' := sqrt_nonneg (3:ℝ)
  have h₆' := sqrt_nonneg (6:ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma sqrt_mul_eq : √2 * √3 = (√6 : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma divide_error {x a b r : ℝ} (hx : 1 ≤ x) (he : |a-b*x| ≤ r) :
    |a*(1/x)-b| ≤ r := by
  have hp : 0 < x := by linarith
  have hr := (abs_nonneg _).trans he
  have hh : a*(1/x)-b = (a-b*x)/x := by field_simp
  rw [hh, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact he.trans (by nlinarith)

lemma half_gap {x : ℝ} {d : ℕ} (h : |x-(d+1/2)| < 1/4) (j : ℤ) :
    1/4 ≤ |(j:ℝ)-x| := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rcases le_or_gt j (d:ℤ) with hj | hj
  · have hj' : (j:ℝ) ≤ d := by exact_mod_cast hj
    linarith [neg_le_abs ((j:ℝ)-x)]
  · have hj' : (d:ℝ)+1 ≤ j := by exact_mod_cast hj
    linarith [le_abs_self ((j:ℝ)-x)]

/- From the biquadratic construction of R2.H1. No average estimate is
needed here. The first two rotations return near zero while the third
stays a definite distance from every integer. -/
set_option maxHeartbeats 1200000 in
lemma simultaneous (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℕ, (∃ b : ℤ, |(t:ℝ)*(1/√2)-b| < δ) ∧
      (∃ c : ℤ, |(t:ℝ)*(1/√3)-c| < δ) ∧
      ∃ d : ℕ, |(t:ℝ) * (1/√6) - (d+1/2)| < 1/4 := by
  let embedding (x y : ℝ) (a b c d : ℕ) : ℝ :=
    a + (b:ℝ) * x + (c:ℝ) * y + ((d:ℝ)+1/2) * (x*y)

  let multiplier (x y : ℝ) : ℝ := 59 + 42*x + 34*y + 24*(x*y)

  have embedding_step (x y : ℝ) (hx : x^2 = 2) (hy : y^2 = 3) (a b c d : ℕ) :
      embedding x y (59*a+84*b+102*c+144*d+72) (42*a+59*b+72*c+102*d+51)
        (34*a+48*b+59*c+84*d+42) (24*a+34*b+42*c+59*d+29)
      = multiplier x y * embedding x y a b c d := by
    unfold embedding multiplier
    push_cast
    linear_combination
      -(42*b+24*b*y+42*(d+1/2:ℝ)*y+24*(d+1/2:ℝ)*y^2)*hx
      - (34*c+24*c*x+34*(d+1/2:ℝ)*x+48*(d+1/2:ℝ))*hy

  have multipliers :
      |multiplier (-√2) (√3)| ≤ 3/4 ∧ |multiplier (√2) (-√3)| ≤ 3/4 ∧
        |multiplier (-√2) (-√3)| ≤ 3/4 := by
    obtain ⟨a,b,c,d,e,f⟩ := roots_bounds
    simp only [multiplier, neg_mul, mul_neg, neg_neg, sqrt_mul_eq]
    refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

  /- Start at √6/2 and repeatedly multiply by 59 + 42√2 + 34√3 + 24√6.
  All three conjugates other than the main embedding shrink. -/
  have shrink (n : ℕ) :
      ∃ a b c d : ℕ, |embedding (-√2) (√3) a b c d| ≤ 2*(3/4)^n ∧
        |embedding (√2) (-√3) a b c d| ≤ 2*(3/4)^n ∧
        |embedding (-√2) (-√3) a b c d| ≤ 2*(3/4)^n := by
    induction n with
    | zero =>
      refine ⟨0,0,0,0, ?_⟩
      obtain ⟨_,_,_,_,e,f⟩ := roots_bounds
      simp only [embedding, Nat.cast_zero, zero_mul, zero_add, neg_mul, mul_neg,
        neg_neg, sqrt_mul_eq, pow_zero, mul_one]
      refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
    | succ n ih =>
      obtain ⟨a,b,c,d,h₁,h₂,h₃⟩ := ih
      have hs : ∀ x y : ℝ, x^2 = 2 → y^2 = 3 → |multiplier x y| ≤ 3/4 →
          |embedding x y a b c d| ≤ 2*(3/4)^n →
          |embedding x y (59*a+84*b+102*c+144*d+72) (42*a+59*b+72*c+102*d+51)
            (34*a+48*b+59*c+84*d+42) (24*a+34*b+42*c+59*d+29)| ≤ 2*(3/4)^(n+1) := by
        intro x y hx hy hm he
        rw [embedding_step _ _ hx hy, abs_mul, pow_succ]
        calc
          _ ≤ 3/4 * (2*(3/4:ℝ)^n) := mul_le_mul hm he (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      have h₂' := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have h₃' := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      have hn₂ : (-√2:ℝ)^2 = 2 := by rw [neg_sq, h₂']
      have hn₃ : (-√3:ℝ)^2 = 3 := by rw [neg_sq, h₃']
      obtain ⟨hm₁,hm₂,hm₃⟩ := multipliers
      exact ⟨_,_,_,_, hs _ _ hn₂ h₃' hm₁ h₁, hs _ _ h₂' hn₃ hm₂ h₂,
        hs _ _ hn₂ hn₃ hm₃ h₃⟩

  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds
    (show (0:ℝ) < min δ (1/4) / 2 by positivity))).exists
  change (3/4:ℝ)^n < min δ (1/4) / 2 at hn
  have hm : 2*(3/4:ℝ)^n < min δ (1/4) := by linarith
  obtain ⟨hsmall,hquarter⟩ := lt_min_iff.mp hm
  obtain ⟨a,b,c,d,h₁,h₂,h₃⟩ := shrink n
  simp only [embedding, neg_mul, mul_neg, neg_neg, sqrt_mul_eq, abs_le] at h₁ h₂ h₃
  have ha : |(a:ℝ)-b*√2| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  have hb : |(a:ℝ)-c*√3| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  have hc : |(a:ℝ)-(d+1/2)*√6| ≤ 2*(3/4)^n := abs_le.mpr (by constructor <;> linarith)
  obtain ⟨h2,_,h3,_,h6,_⟩ := roots_bounds
  refine ⟨a, ⟨b, ?_⟩, ⟨c, ?_⟩, d, ?_⟩
  · rw [Int.cast_natCast]
    exact lt_of_le_of_lt (divide_error (by linarith) ha) hsmall
  · rw [Int.cast_natCast]
    exact lt_of_le_of_lt (divide_error (by linarith) hb) hsmall
  · exact lt_of_le_of_lt (divide_error (by linarith) hc) hquarter

/-! ## A quantitative reflection principle

For r = 1/√2 or 1/√3, the distance of j r to an integer is bounded
below by 1/(10 M) when 1 ≤ j ≤ M. The reflected floor identity is
false at the discontinuity j = 0, which is deliberately left out. -/

lemma distance_to_integer {r : ℝ} (irr : Irrational r) (pos : 0 < r) (small : r ≤ 1)
    (d : ℤ) (hd : 0 < d) (hd' : d ≤ 3) (sq : (d : ℝ) * r ^ 2 = 1)
    (M j : ℕ) (hj : 0 < j) (hM : j ≤ M) (z : ℤ) :
    1 ≤ 10 * (M : ℝ) * |(j : ℝ) * r - z| := by
  let y := (j : ℝ) * r
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsmall : (d : ℝ) ≤ 3 := by exact_mod_cast hd'
  have eq : (j : ℝ)^2 = d * y^2 := by
    unfold y
    linear_combination -(j : ℝ)^2 * sq
  have ne : (j : ℤ)^2 - d * z^2 ≠ 0 := by
    intro h
    have he : (j : ℝ)^2 = d * (z : ℝ)^2 := by exact_mod_cast sub_eq_zero.mp h
    have same : y^2 = (z : ℝ)^2 := mul_left_cancel₀ hpos.ne' (eq.symm.trans he)
    have iy : Irrational y := irr.natCast_mul hj.ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with h | h
    · exact iy.ne_int z h
    · exact iy.ne_int (-z) (by rw [Int.cast_neg]; exact h)
  have gap : (1 : ℝ) ≤ |(j : ℝ)^2 - d * (z : ℝ)^2| := by
    exact_mod_cast (show (1 : ℤ) ≤ |(j : ℤ)^2 - d * z^2| by
      have := abs_pos.mpr ne
      omega)
  have m : (1 : ℝ) ≤ M := by exact_mod_cast show 1 ≤ M by omega
  have ylow : 0 ≤ y := by unfold y; positivity
  have yhigh : y ≤ M := by
    have hj' : (j : ℝ) ≤ M := by exact_mod_cast hM
    unfold y
    nlinarith
  by_cases h : |y - z| < 1
  · obtain ⟨l, u⟩ := abs_lt.mp h
    have sum : |y + z| ≤ 3 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ |(j : ℝ)^2 - d * (z : ℝ)^2| := gap
      _ = (d : ℝ) * |y + z| * |y - z| := by
        rw [eq, ← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_pos hpos, mul_assoc]
      _ ≤ 10 * M * |y - z| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        nlinarith
  · change 1 ≤ 10 * (M : ℝ) * |y - z|
    nlinarith [not_lt.mp h]

lemma mirror_floor {r : ℝ} (irr : Irrational r) (pos : 0 < r) (small : r ≤ 1)
    (d : ℤ) (hd : 0 < d) (hd' : d ≤ 3) (sq : (d : ℝ) * r ^ 2 = 1)
    {M t : ℕ} {u : ℤ} (ret : 10 * (M : ℝ) * |(t : ℝ) * r - u| < 1)
    (j : ℕ) (hj : 0 < j) (hM : j ≤ M) :
    ⌊((t + j : ℕ) : ℝ) * r⌋ = u + ⌊(j : ℝ) * r⌋ ∧
    (j ≤ t → ⌊((t - j : ℕ) : ℝ) * r⌋ = u - ⌊(j : ℝ) * r⌋ - 1) := by
  let w := (j : ℝ) * r
  have sep (z : ℤ) : |(t : ℝ) * r - u| < |w - z| :=
    lt_of_mul_lt_mul_left
      (ret.trans_le (distance_to_integer irr pos small d hd hd' sq M j hj hM z))
      (by positivity)
  have a := sep ⌊w⌋
  have b := sep (⌊w⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le w))] at a
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one w))] at b
  obtain ⟨al, au⟩ := abs_lt.mp a
  obtain ⟨bl, bu⟩ := abs_lt.mp b
  constructor
  · rw [Int.floor_eq_iff, Nat.cast_add t j, add_mul (t : ℝ), Int.cast_add]
    change (u : ℝ) + ⌊w⌋ ≤ t * r + w ∧ t * r + w < (u : ℝ) + ⌊w⌋ + 1
    constructor <;> linarith
  · intro hle
    rw [Int.floor_eq_iff, Nat.cast_sub hle, sub_mul, Int.cast_sub, Int.cast_sub, Int.cast_one]
    change (u : ℝ) - ⌊w⌋ - 1 ≤ t * r - w ∧ t * r - w < (u : ℝ) - ⌊w⌋ - 1 + 1
    constructor <;> linarith

lemma mirror_events (x : ℝ) (hx : 1 ≤ x) (ix : Irrational x)
    (d : ℤ) (hd : 0 < d) (hd' : d ≤ 3) (sq : x ^ 2 = d)
    {M t : ℕ} {u : ℤ} (ret : 10 * (M : ℝ) * |(t : ℝ) * (1 / x) - u| < 1)
    (j : ℕ) (hj : 0 < j) (hM : j + 1 ≤ M) :
    (InBeatty x (t + j) ↔ InBeatty x j) ∧
    (j + 1 ≤ t → (InBeatty x (t - (j + 1)) ↔ InBeatty x j)) := by
  have x0 : 0 < x := by linarith
  have irr : Irrational (1 / x) := by rw [one_div]; exact ix.inv
  have small : 1 / x ≤ 1 := (div_le_iff₀ x0).mpr (by linarith)
  have sq' : (d : ℝ) * (1 / x)^2 = 1 := by rw [← sq]; field_simp
  have h := mirror_floor irr (by positivity) small d hd hd' sq' ret
  have jump (n : ℕ) :
      InBeatty x n ↔ ⌊(n : ℝ) * (1 / x)⌋ < ⌊((n + 1 : ℕ) : ℝ) * (1 / x)⌋ := by
    simpa only [Nat.cast_add, Nat.cast_one] using event_iff x0 ix n
  obtain ⟨p, q⟩ := h j hj (by omega)
  obtain ⟨p', q'⟩ := h (j + 1) (by omega) hM
  constructor
  · rw [jump, jump, Nat.add_assoc, p, p']
    omega
  · intro hle
    rw [jump, jump, show t - (j + 1) + 1 = t - j by omega, q' hle, q (by omega)]
    omega

/-- C counts [0,n). Thus the two blocks are glued at t+1 and t-1,
leaving out the two exceptional positions t-1 and t. -/
lemma reflected_prefix {M t : ℕ} {u v : ℤ}
    (hu : 10 * (M : ℝ) * |(t : ℝ) * (1 / √2) - u| < 1)
    (hv : 10 * (M : ℝ) * |(t : ℝ) * (1 / √3) - v| < 1) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    ∀ n : ℕ, 0 < n → n ≤ M →
      C (t + n) = C (t + 1) + C n ∧
      (n ≤ t → C (t - n) + C n = C (t - 1)) := by
  intro C
  let P (m : ℕ) := InBeatty (√2) m ∧ InBeatty (√3) m
  have step (i : ℕ) : C (i + 1) = C i + if P i then 1 else 0 := Nat.count_succ _ _
  have c1 : C 1 = 0 := by
    have miss : ¬ P 0 := by
      rintro ⟨⟨j, hj, he⟩, _⟩
      have h := Nat.floor_eq_zero.mp he.symm
      have h' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [roots_bounds.1]
    rw [show 1 = 0 + 1 by rfl, step, if_neg miss]
    simp [C]
  have h₂ := mirror_events _ (by linarith [roots_bounds.1]) irrational_sqrt_two 2
    (by decide) (by decide) (by norm_num) hu
  have h₃ := mirror_events _ (by linarith [roots_bounds.2.2.1]) irrThree 3
    (by decide) (by decide) (by norm_num) hv
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hM
    by_cases h : n = 0
    · subst n
      simp [c1]
    obtain ⟨a, b⟩ := h₂ n (by omega) hM
    obtain ⟨c, d⟩ := h₃ n (by omega) hM
    obtain ⟨left, right⟩ := ih (by omega) (by omega)
    constructor
    · have hp : P (t + n) ↔ P n := and_congr a c
      rw [← Nat.add_assoc, step, step n, left]
      simp only [hp, Nat.add_assoc]
    · intro ht
      have hp : P (t - (n + 1)) ↔ P n := and_congr (b ht) (d ht)
      have hs := step (t - (n + 1))
      rw [show t - (n + 1) + 1 = t - n by omega] at hs
      simp only [hp] at hs
      have := right (by omega)
      rw [step n]
      omega

/-! ## Width amplification and reflection -/

/-- Unconditional. Translate a finite block to a half-integral return.
All its discrepancies move by the same amount, of magnitude at least
one quarter. Keeping one old endpoint and one translated endpoint
therefore increases the width by at least one quarter. -/
lemma width (k : ℕ) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    let D (n : ℕ) : ℝ := C n - n * (1 / √6)
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ D i + (k : ℝ) / 4 ≤ D j := by
  intro C D
  induction k with
  | zero => exact ⟨1, 1, by decide, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨i, j, hi, hj, span⟩ := ih
    let m : ℝ := 10 * ((i + j : ℕ) : ℝ)
    have hm : 0 < m := by unfold m; positivity
    obtain ⟨t, ⟨u, hu⟩, ⟨v, hv⟩, d, hhalf⟩ := simultaneous (1 / m) (by positivity)
    rw [lt_div_iff₀ hm, mul_comm _ m] at hu hv
    have blocks := reflected_prefix (M := i + j) hu hv
    let changeD : ℝ := (C (t + 1) : ℝ) - t * (1 / √6)
    have far : 1 / 4 ≤ |changeD| := by
      simpa only [changeD, Int.cast_natCast] using half_gap hhalf (C (t + 1) : ℤ)
    have move (n : ℕ) (hn : 0 < n) (h : n ≤ i + j) : D (t + n) = D n + changeD := by
      have eq : C (t + n) = C (t + 1) + C n := (blocks n hn h).1
      unfold D changeD
      rw [eq]
      push_cast
      ring
    rcases le_total changeD 0 with neg | pos
    · rw [abs_of_nonpos neg] at far
      refine ⟨t + i, j, by omega, hj, ?_⟩
      rw [move i hi (by omega), Nat.cast_succ]
      linarith
    · rw [abs_of_nonneg pos] at far
      refine ⟨i, t + j, hi, by omega, ?_⟩
      rw [move j hj (by omega), Nat.cast_succ]
      linarith

/-- The central step costs at most one. This estimate needs no constraint
on the phases from which the two near-integer returns approach zero. -/
lemma reflected_error (t n : ℕ) (hn : 0 < n) (ht : n ≤ t) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    let D (j : ℕ) : ℝ := C j - j * (1 / √6)
    C (t - n) + C n = C (t - 1) →
    D t - 1 ≤ D (t - n) + D n ∧ D (t - n) + D n ≤ D t := by
  intro C D count
  let P (m : ℕ) := InBeatty (√2) m ∧ InBeatty (√3) m
  have step : C (t - 1 + 1) = C (t - 1) + if P (t - 1) then 1 else 0 := Nat.count_succ _ _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at step
  have inc : (if P (t - 1) then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  have low : (C (t - n) : ℝ) + C n ≤ C t := by exact_mod_cast (show C (t-n) + C n ≤ C t by omega)
  have high : (C t : ℝ) ≤ C (t - n) + C n + 1 := by
    exact_mod_cast (show C t ≤ C (t-n) + C n + 1 by omega)
  unfold D
  rw [Nat.cast_sub ht]
  constructor <;> linarith

/-- A sufficiently wide prefix forces an arbitrarily negative value
from H1 alone. If its low endpoint is not already low enough, reflect
a high endpoint. Use either the original wide pair or H1's witness pair. -/
lemma negative_excursions (upper : H1) (A : ℝ) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    let D (j : ℕ) : ℝ := C j - j * (1 / √6)
    ∃ n, D n < -A := by
  intro C D
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * A)
  obtain ⟨i, j, hi, hj, span⟩ := width k
  change D i + (k : ℝ) / 4 ≤ D j at span
  obtain ⟨M, big, t, ht, u, v, hu, hv, a, b, ha, la, hb, lb, bound⟩ := upper (i + j)
  change 2 * D t ≤ D b - D a at bound
  by_contra! h
  have reflect (w : ℕ) (hw : 0 < w) (lw : w ≤ M) : D w ≤ D t + A := by
    have wt : w ≤ t := by omega
    have count := (reflected_prefix hu hv w hw lw).2 wt
    have opp : D (t - w) + D w ≤ D t := (reflected_error t w hw wt count).2
    linarith [h (t - w)]
  linarith [h a, h i, reflect b hb lb, reflect j hj (by omega)]

/-- Similarly H2 alone forces arbitrarily positive values. The extra unit
in the required range pays for the central step. -/
lemma positive_excursions (lower : H2) (A : ℝ) :
    let C := Nat.count (fun m => InBeatty (√2) m ∧ InBeatty (√3) m)
    let D (j : ℕ) : ℝ := C j - j * (1 / √6)
    ∃ n, A < D n := by
  intro C D
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * (A + 1))
  obtain ⟨i, j, hi, hj, span⟩ := width k
  change D i + (k : ℝ) / 4 ≤ D j at span
  obtain ⟨M, big, t, ht, u, v, hu, hv, a, b, ha, la, hb, lb, bound⟩ := lower (i + j)
  change -(2 * D t) ≤ D b - D a at bound
  by_contra! h
  have reflect (w : ℕ) (hw : 0 < w) (lw : w ≤ M) : D t - 1 - A ≤ D w := by
    have wt : w ≤ t := by omega
    have count := (reflected_prefix hu hv w hw lw).2 wt
    have opp : D t - 1 ≤ D (t - w) + D w := (reflected_error t w hw wt count).1
    linarith [h (t - w)]
  linarith [h b, h j, reflect a ha la, reflect i hi (by omega)]

/-! ## Equal-rank crossing

The next window argument adapts @mjkang-estrella's R2.H2 certificate,
based on @jh005479-sudo's radius 117. Its auxiliary predicates and
primitive recursion are local to lemmas. -/

lemma variation {r : ℝ} {p q : ℤ} (hq : 0 < q) (hr : 234 * |(q:ℝ)*r-p| < 1)
    (hc : ∀ i j : ℤ, -234 ≤ i → i ≤ 234 → i*p = q*j → i = 0)
    (i j : ℕ) (hl : i ≤ j+234) (hu : j ≤ i+234) :
    q * (⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋) - (i-j:ℤ)*p < q := by
  have hdiff : |(i:ℝ) - j| ≤ 234 := by
    have h₁ : (i:ℝ) ≤ j+234 := by exact_mod_cast hl
    have h₂ : (j:ℝ) ≤ i+234 := by exact_mod_cast hu
    exact abs_le.mpr (by constructor <;> linarith)
  have he : ((i:ℝ) - j) * (q*r-p:ℝ) < 1 :=
    lt_of_le_of_lt (le_abs_self _) (by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) hr)
  have hh : (⌊(i:ℝ)*r⌋:ℝ) - ⌊(j:ℝ)*r⌋ < ((i:ℝ)-j)*r + 1 := by
    linarith [Int.floor_le ((i:ℝ)*r), Int.lt_floor_add_one ((j:ℝ)*r)]
  have hlt : q * (⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋) - (i-j:ℤ)*p < q+1 := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [mul_lt_mul_of_pos_left hh hq']
  by_contra! hge
  have eq : (i-j:ℤ)*p = q*(⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋ - 1) := by
    rw [mul_sub q _ 1, mul_one]
    omega
  have hi := hc _ _ (by omega) (by omega) eq
  have hij : i = j := by omega
  subst i
  simp at hge
  omega

lemma align {r : ℝ} {p q : ℤ} (hq : 0 < q) (hr : 234 * |(q:ℝ)*r-p| < 1)
    (hc : ∀ i j : ℤ, -234 ≤ i → i ≤ 234 → i*p = q*j → i = 0)
    (u : ℕ) : ∃ z : ℕ, (z:ℤ) < q ∧ (∀ i : ℕ, u ≤ i + 117 → i ≤ u + 117 →
          q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋) ≤ (z:ℤ) + (i-u:ℤ) * p ∧
          (z:ℤ) + (i-u:ℤ) * p < q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋ + 1)) := by
  let I := Finset.Icc (u-117) (u+117)
  have hu : u ∈ I := Finset.mem_Icc.mpr (by omega)
  let f (i : ℕ) : ℤ := q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋) - (i-u:ℤ)*p
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image I f ⟨_,hu⟩
  have hf : f u = 0 := by simp [f]
  have hn : 0 ≤ f k := hf ▸ hmax _ hu
  have hdiff : ∀ i ∈ I, f k - f i < q := by
    intro i hi
    have hki := Finset.mem_Icc.mp hk
    have hii := Finset.mem_Icc.mp hi
    have hv := variation hq hr hc k i (by omega) (by omega)
    unfold f
    linarith
  refine ⟨(f k).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hn]
    have := hdiff u hu
    omega
  · intro i h₁ h₂
    have hi : i ∈ I := Finset.mem_Icc.mpr (by omega)
    rw [Int.toNat_of_nonneg hn]
    have hlo := hmax i hi
    have hhi := hdiff i hi
    unfold f at hlo hhi ⊢
    constructor <;> linarith

lemma closeTwo : 234 * |(239:ℝ)*(1/√2)-169| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 0 < √2 := by positivity
  have hh : |(239:ℝ)*(1/√2)-169| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

lemma closeThree : 234 * |(265:ℝ)*(1/√3)-153| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < √3 := by positivity
  have hh : |(265:ℝ)*(1/√3)-153| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

lemma closeSix : 234 * |(267:ℝ)*(1/√6)-109| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hp : 0 < √6 := by positivity
  have hh : |(267:ℝ)*(1/√6)-109| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma crossing_principle :
  let posHit (x y i : ℕ) : Bool :=
    decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
  let negHit (x y i : ℕ) : Bool :=
    decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
  let clip (l h a b : ℕ) : ℕ × ℕ :=
    (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
  let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
    if posHit x y i then
      (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
    else (f,l,h)
  let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
    if negHit x y i then
      (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
    else (b,l,h)
  let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ l h => decide (h ≤ l))
      (fun _ cont i f b l h =>
        if h ≤ l then true else
        let u := forward x y i f l h
        let v := backward x y i b u.2.1 u.2.2
        cont (i+1) u.1 v.1 v.2.1 v.2.2) r
  (∀ x : Fin 50, ∀ y : Fin 41,
    sweep (x.val+70) (y.val+112) 117 0 0 0 109 158 = true) →
  let P := fun m => InBeatty (√2) m ∧ InBeatty (√3) m
  let C := Nat.count P
  let F := fun n : ℕ => ⌊(n:ℝ)*(1/√6)⌋
  ∀ n m : ℕ, 117 ≤ n → n < m → (C n:ℤ) < F n → F m < C m →
    ∃ j, n ≤ j+117 ∧ P j ∧ F j = C j ∧ F (j+1) = C j + 1 := by
  intro posHit negHit clip forward backward sweep hs P C F
  let Aligned (r : ℝ) (p q : ℤ) (u z : ℕ) : Prop :=
    ∀ i : ℕ, u ≤ i + 117 → i ≤ u + 117 →
      q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋) ≤ (z:ℤ) + (i-u:ℤ) * p ∧
      (z:ℤ) + (i-u:ℤ) * p < q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋ + 1)

  have alignTwo (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 239 ∧ Aligned (1/√2) 169 239 u z := by
    apply align (by norm_num)
    · norm_num
      simpa using closeTwo
    · intro i j h₁ h₂ he
      have h : i = 239*(99*j-70*i) := by linarith
      omega

  have alignThree (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 265 ∧ Aligned (1/√3) 153 265 u z := by
    apply align (by norm_num)
    · norm_num
      simpa using closeThree
    · intro i j h₁ h₂ he
      omega

  have alignSix (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 267 ∧ Aligned (1/√6) 109 267 u z := by
    apply align (by norm_num)
    · norm_num
      simpa using closeSix
    · intro i j h₁ h₂ he
      omega

  have hitTwo {u x j : ℕ} (hx : Aligned (1/√2) 169 239 u x)
      (h₁ : u ≤ j+117) (h₂ : j ≤ u+116) :
      InBeatty (√2) j ↔ 70 ≤ ((x:ℤ)+(j-u:ℤ)*169)%239 := by
    rw [event_iff (by positivity) irrational_sqrt_two, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; rfl]
    have h := hx j h₁ (by omega)
    have h' := hx (j+1) (by omega) (by omega)
    omega

  have hitThree {u y j : ℕ} (hy : Aligned (1/√3) 153 265 u y)
      (h₁ : u ≤ j+117) (h₂ : j ≤ u+116) :
      InBeatty (√3) j ↔ 112 ≤ ((y:ℤ)+(j-u:ℤ)*153)%265 := by
    rw [event_iff (by positivity) irrThree, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; rfl]
    have h := hy j h₁ (by omega)
    have h' := hy (j+1) (by omega) (by omega)
    omega

  have hit_right {u x y i : ℕ} (hx : Aligned (1/√2) 169 239 u x)
      (hy : Aligned (1/√3) 153 265 u y) (hi : i < 117) :
      P (u+i) ↔ posHit x y i := by
    unfold P posHit
    rw [decide_eq_true_eq]
    rw [hitTwo hx (by omega) (by omega), hitThree hy (by omega) (by omega)]
    omega

  have hit_left {u x y i : ℕ} (hu : 117 ≤ u) (hx : Aligned (1/√2) 169 239 u x)
      (hy : Aligned (1/√3) 153 265 u y) (hi : i < 117) :
      P (u-(i+1)) ↔ negHit x y i := by
    unfold P negHit
    rw [decide_eq_true_eq]
    rw [hitTwo hx (by omega) (by omega), hitThree hy (by omega) (by omega)]
    omega

  let matchAt (j : ℕ) : Prop :=
    P j ∧ F j = C j ∧ F (j+1) = (C j : ℤ) + 1

  have F_step (i : ℕ) : F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1 := by
    have hp : (0:ℝ) ≤ 1/√6 := by positivity
    have hs : (1:ℝ) < √6 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6), sqrt_nonneg (6:ℝ)]
    have hu : (1:ℝ)/√6 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold F
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    constructor
    · exact Int.floor_mono (by linarith)
    · rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith)

  have F_three (i : ℕ) : F i < F (i+3) := by
    have hs : (√6:ℝ) < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    have hu : (1:ℝ) ≤ 3 * (1/√6) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    unfold F
    rw [Nat.cast_add, Nat.cast_ofNat, add_mul, Int.lt_iff_add_one_le, ← Int.floor_add_one]
    exact Int.floor_mono (by linarith)

  have C_step (i : ℕ) : C (i+1) = C i + if P i then 1 else 0 :=
    Nat.count_succ P i

  have C_mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro i
    rw [C_step]
    omega

  /- At the first strictly positive error the comparison floor cannot
  have jumped. Looking back two more steps either gives an immediate match
  or fixes the two events on either side of the central equality. -/
  have crossing {n m : ℕ} (hn : 117 ≤ n) (hnm : n < m)
      (hneg : (C n:ℤ) < F n) (hpos : F m < C m)
      (hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j) :
      ∃ u : ℕ, n < u ∧ F u = C u ∧ F (u-1) = F u ∧ F (u+1) = F u ∧ P (u-1) ∧ P u := by
    have he : ∃ k : ℕ, n ≤ k ∧ F k < C k := ⟨m,hnm.le,hpos⟩
    let k := Nat.find he
    have hk : n ≤ k ∧ F k < C k := Nat.find_spec he
    have hlt : n < k := hk.1.lt_of_ne (by intro h; rw [← h] at hk; omega)
    have hprev : ∀ j, n ≤ j → j < k → (C j:ℤ) ≤ F j := by
      intro j hj h
      by_contra! hj'
      exact Nat.find_min he h ⟨hj,hj'⟩
    let u := k-1
    have hu : u+1 = k := by omega
    have hc := C_step u
    have hf := F_step u
    have hpre := hprev u (by omega) (by omega)
    rw [hu] at hc hf
    have hpu : P u := by
      by_contra h
      rw [if_neg h] at hc
      omega
    rw [if_pos hpu] at hc
    have heq : F u = C u := by omega
    have hnu : n < u := by
      have : n ≠ u := by intro ee; rw [← ee] at heq; omega
      omega
    have hprev1 := hprev (u-1) (by omega) (by omega)
    have h₁ := C_step (u-1)
    have h₂ := F_step (u-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h₁ h₂
    have hf₁ : F (u-1) = F u := by
      by_contra h
      apply hbad (u-1) (by omega)
      unfold matchAt
      rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
      by_cases hp : P (u-1)
      · rw [if_pos hp] at h₁
        exact ⟨hp, by omega, by omega⟩
      · rw [if_neg hp] at h₁
        omega
    refine ⟨u,hnu,heq,hf₁,by rw [hu]; omega,?_,hpu⟩
    by_contra hp
    rw [if_neg hp] at h₁
    have hnu' : n < u-1 := by
      have : n ≠ u-1 := by intro e; rw [e] at hneg; omega
      omega
    have hprev2 := hprev (u-2) (by omega) (by omega)
    have h₃ := F_three (u-2)
    rw [show u-2+3 = k by omega] at h₃
    have h₄ := C_step (u-2)
    rw [show u-2+1 = u-1 by omega] at h₄
    apply hbad (u-2) (by omega)
    unfold matchAt
    rw [show u-2+1 = u-1 by omega]
    by_cases hp' : P (u-2)
    · rw [if_pos hp'] at h₄
      exact ⟨hp', by omega, by omega⟩
    · rw [if_neg hp'] at h₄
      omega

  have central_phases {u x y z : ℕ} (hu : 117 ≤ u)
      (h₀ : F (u-1) = F u) (h₁ : F (u+1) = F u) (hp : P (u-1)) (hp' : P u)
      (hX : (x:ℤ) < 239) (hx : Aligned (1/√2) 169 239 u x)
      (hY : (y:ℤ) < 265) (hy : Aligned (1/√3) 153 265 u y)
      (hz : Aligned (1/√6) 109 267 u z) :
      70 ≤ x ∧ x < 169 ∧ 112 ≤ y ∧ y < 153 ∧ 109 ≤ z ∧ z < 158 := by
    have hl := (hit_left hu hx hy (i:=0) (by norm_num)).mp hp
    have hr := (hit_right hx hy (i:=0) (by norm_num)).mp hp'
    unfold posHit at hr
    rw [decide_eq_true_eq] at hr
    unfold negHit at hl
    rw [decide_eq_true_eq] at hl
    have hc := hz (u-1) (by omega) (by omega)
    have hd := hz (u+1) (by omega) (by omega)
    unfold F at h₀ h₁
    omega

  /- If no match is present then a hit rules out an interval of values
  of the third phase. These are exactly the intervals used by the scan. -/
  let Avoids (x y z : ℕ) (f b : ℕ → ℕ) : Prop :=
    ∀ i : ℕ, i < 117 →
      (if posHit x y i then
          f (i+1) = f i + 1 ∧ (z < 267*(f i+1)-(i+1)*109 ∨ 267*(f i+1)-i*109 ≤ z)
        else f (i+1) = f i) ∧
      (if negHit x y i then
          b (i+1) = b i + 1 ∧ (z < i*109-267*b i ∨ (i+1)*109-267*b i ≤ z)
        else b (i+1) = b i)

  have clip_ok {l h a b z : ℕ} (hl : l ≤ z) (hh : z < h) (hz : z < a ∨ b ≤ z) :
      (clip l h a b).1 ≤ z ∧ z < (clip l h a b).2 := by
    simp only [clip]
    split_ifs <;> omega

  have forward_ok {x y z i l h : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
      (hi : i < 117) (hl : l ≤ z) (hh : z < h) :
      ∃ l' h', forward x y i (f i) l h = (f (i+1),l',h') ∧ l' ≤ z ∧ z < h' := by
    have hs := (ha i hi).1
    by_cases hp : posHit x y i
    · rw [if_pos hp] at hs
      unfold forward
      rw [if_pos hp, hs.1]
      exact ⟨_,_,rfl,clip_ok hl hh hs.2⟩
    · rw [if_neg hp] at hs
      unfold forward
      rw [if_neg hp, hs]
      exact ⟨_,_,rfl,hl,hh⟩

  have backward_ok {x y z i l h : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
      (hi : i < 117) (hl : l ≤ z) (hh : z < h) :
      ∃ l' h', backward x y i (b i) l h = (b (i+1),l',h') ∧ l' ≤ z ∧ z < h' := by
    have hs := (ha i hi).2
    by_cases hp : negHit x y i
    · rw [if_pos hp] at hs
      unfold backward
      rw [if_pos hp, hs.1]
      exact ⟨_,_,rfl,clip_ok hl hh hs.2⟩
    · rw [if_neg hp] at hs
      unfold backward
      rw [if_neg hp, hs]
      exact ⟨_,_,rfl,hl,hh⟩

  have sweep_zero (x y i f b l h : ℕ) :
      sweep x y 0 i f b l h = decide (h ≤ l) := rfl
  have sweep_succ (x y r i f b l h : ℕ) :
      sweep x y (r+1) i f b l h =
        (if h ≤ l then true else
          let u := forward x y i f l h
          let v := backward x y i b u.2.1 u.2.2
          sweep x y r (i+1) u.1 v.1 v.2.1 v.2.2) := rfl

  have sweep_ok {x y z : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
      (r i l h : ℕ) (hr : i+r ≤ 117) (hl : l ≤ z) (hh : z < h) :
      sweep x y r i (f i) (b i) l h = false := by
    induction r generalizing i l h with
    | zero => rw [sweep_zero, decide_eq_false (by omega)]
    | succ r ih =>
      have hi : i < 117 := by omega
      obtain ⟨l₁,h₁,hf,hl₁,hh₁⟩ := forward_ok ha hi hl hh
      obtain ⟨l₂,h₂,hb,hl₂,hh₂⟩ := backward_ok ha hi hl₁ hh₁
      rw [sweep_succ, if_neg (by omega)]
      simp only [hf,hb]
      exact ih (i+1) l₂ h₂ (by omega) hl₂ hh₂

  have avoids_of_no_match {n u x y z : ℕ} (hn : n < u) (hu : 117 ≤ u)
      (heq : F u = C u) (hx : Aligned (1/√2) 169 239 u x)
      (hy : Aligned (1/√3) 153 265 u y) (hz : Aligned (1/√6) 109 267 u z)
      (hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j) :
      Avoids x y z (fun i => C (u+i) - C u) (fun i => C u - C (u-i)) := by
    intro i hi
    dsimp only
    have hF : ∀ j : ℕ, u ≤ j+117 → j ≤ u+117 →
        267*(F j-F u) ≤ (z:ℤ) + (j-u:ℤ)*109 ∧ (z:ℤ)+(j-u:ℤ)*109 < 267*(F j-F u+1) := hz
    constructor
    · have hc := C_step (u+i)
      have hm : C u ≤ C (u+i) := C_mono (by omega)
      rw [← Nat.add_assoc u i 1]
      by_cases hp : posHit x y i
      · have hp' := (hit_right hx hy hi).mpr hp
        rw [if_pos hp'] at hc
        rw [if_pos hp]
        refine ⟨by omega, ?_⟩
        by_contra! he
        have h₁ := hF (u+i) (by omega) (by omega)
        have h₂ := hF (u+i+1) (by omega) (by omega)
        apply hbad (u+i) (by omega)
        exact ⟨hp', by omega, by omega⟩
      · rw [if_neg ((hit_right hx hy hi).not.mpr hp)] at hc
        rw [if_neg hp]
        omega
    · have hc := C_step (u-(i+1))
      have hm : C (u-i) ≤ C u := C_mono (by omega)
      rw [show u-(i+1)+1 = u-i by omega] at hc
      by_cases hp : negHit x y i
      · have hp' := (hit_left hu hx hy hi).mpr hp
        rw [if_pos hp'] at hc
        rw [if_pos hp]
        refine ⟨by omega, ?_⟩
        by_contra! he
        have h₁ := hF (u-(i+1)) (by omega) (by omega)
        have h₂ := hF (u-i) (by omega) (by omega)
        apply hbad (u-(i+1)) (by omega)
        unfold matchAt
        rw [show u-(i+1)+1 = u-i by omega]
        exact ⟨hp', by omega, by omega⟩
      · rw [if_neg ((hit_left hu hx hy hi).not.mpr hp)] at hc
        rw [if_neg hp]
        omega

  intro n m hn hnm hneg hpos
  change ∃ j, n ≤ j + 117 ∧ matchAt j
  by_contra h
  have hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j :=
    fun j hj hj' => h ⟨j,hj,hj'⟩
  obtain ⟨u,hnu,heq,h₀,h₁,hp,hp'⟩ := crossing hn hnm hneg hpos hbad
  have hu : 117 ≤ u := by omega
  obtain ⟨x,hX,hx⟩ := alignTwo u
  obtain ⟨y,hY,hy⟩ := alignThree u
  obtain ⟨z,_,hz⟩ := alignSix u
  obtain ⟨hl,hr,hb,ht,hL,hU⟩ := central_phases hu h₀ h₁ hp hp' hX hx hY hy hz
  have ha := avoids_of_no_match hnu hu heq hx hy hz hbad
  -- Reversing all three rational words allows a check on only the
  -- first 50 of the 99 possible first phases.
  have reversed {a b c : ℕ} {f g : ℕ → ℕ}
      (ra : a < 169) (rb : b < 153) (rc : c < 158)
      (avoid : Avoids a b c f g) :
      Avoids (238-a) (264-b) (266-c) g f := by
    intro i hi
    have left : posHit (238-a) (264-b) i = true ↔ negHit a b i = true := by
      unfold posHit negHit
      simp only [decide_eq_true_eq]
      omega
    have right : negHit (238-a) (264-b) i = true ↔ posHit a b i = true := by
      unfold posHit negHit
      simp only [decide_eq_true_eq]
      omega
    obtain ⟨pos, neg⟩ := avoid i hi
    simp only [left, right]
    constructor
    · by_cases h : negHit a b i = true
      · rw [if_pos h] at neg ⊢
        omega
      · rw [if_neg h] at neg ⊢
        exact neg
    · by_cases h : posHit a b i = true
      · rw [if_pos h] at pos ⊢
        omega
      · rw [if_neg h] at pos ⊢
        exact pos
  have impossible {a b c : ℕ} {f g : ℕ → ℕ}
      (la : 70 ≤ a) (ra : a < 120) (lb : 112 ≤ b) (rb : b < 153)
      (lc : 109 ≤ c) (rc : c < 158) (fz : f 0 = 0) (gz : g 0 = 0)
      (avoid : Avoids a b c f g) : False := by
    have hf := @sweep_ok a b c f g avoid 117 0 109 158 (by omega) lc rc
    have hv := hs ⟨a-70,by omega⟩ ⟨b-112,by omega⟩
    rw [fz, gz] at hf
    simp only [Nat.sub_add_cancel la, Nat.sub_add_cancel lb] at hv
    rw [hv] at hf
    exact Bool.noConfusion hf
  let f (i : ℕ) := C (u+i) - C u
  let g (i : ℕ) := C u - C (u-i)
  have fz : f 0 = 0 := by simp [f]
  have gz : g 0 = 0 := by simp [g]
  by_cases h : x < 120
  · exact @impossible x y z f g hl h hb ht hL hU fz gz ha
  · have a := @reversed x y z f g hr ht hU ha
    exact @impossible (238-x) (264-y) (266-z) g f
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gz fz a

/-! ## Kernel verification of the finite scan

The reflection in crossing_principle reduces the first phase to 50
possibilities. The following independent certificates partition it by
residue so the kernel can check each block within a small memory limit.
The same local scan is used in every statement. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma sweep_0 (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (_eq : scan = (
        let posHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
        let negHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
        let clip (l h a b : ℕ) : ℕ × ℕ :=
          (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
        let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
          if posHit x y i then
            (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
          else (f,l,h)
        let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
          if negHit x y i then
            (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
          else (b,l,h)
        let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ _ _ l h => decide (h ≤ l))
            (fun _ cont i f b l h =>
              if h ≤ l then true else
              let u := forward x y i f l h
              let v := backward x y i b u.2.1 u.2.2
              cont (i+1) u.1 v.1 v.2.1 v.2.2) r
        sweep)) :
    ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 0 + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  subst scan
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma sweep_1 (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (_eq : scan = (
        let posHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
        let negHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
        let clip (l h a b : ℕ) : ℕ × ℕ :=
          (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
        let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
          if posHit x y i then
            (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
          else (f,l,h)
        let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
          if negHit x y i then
            (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
          else (b,l,h)
        let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ _ _ l h => decide (h ≤ l))
            (fun _ cont i f b l h =>
              if h ≤ l then true else
              let u := forward x y i f l h
              let v := backward x y i b u.2.1 u.2.2
              cont (i+1) u.1 v.1 v.2.1 v.2.2) r
        sweep)) :
    ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 1 + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  subst scan
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma sweep_2 (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (_eq : scan = (
        let posHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
        let negHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
        let clip (l h a b : ℕ) : ℕ × ℕ :=
          (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
        let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
          if posHit x y i then
            (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
          else (f,l,h)
        let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
          if negHit x y i then
            (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
          else (b,l,h)
        let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ _ _ l h => decide (h ≤ l))
            (fun _ cont i f b l h =>
              if h ≤ l then true else
              let u := forward x y i f l h
              let v := backward x y i b u.2.1 u.2.2
              cont (i+1) u.1 v.1 v.2.1 v.2.2) r
        sweep)) :
    ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 2 + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  subst scan
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma sweep_3 (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (_eq : scan = (
        let posHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
        let negHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
        let clip (l h a b : ℕ) : ℕ × ℕ :=
          (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
        let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
          if posHit x y i then
            (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
          else (f,l,h)
        let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
          if negHit x y i then
            (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
          else (b,l,h)
        let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ _ _ l h => decide (h ≤ l))
            (fun _ cont i f b l h =>
              if h ≤ l then true else
              let u := forward x y i f l h
              let v := backward x y i b u.2.1 u.2.2
              cont (i+1) u.1 v.1 v.2.1 v.2.2) r
        sweep)) :
    ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 3 + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  subst scan
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma sweep_4 (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (_eq : scan = (
        let posHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
        let negHit (x y i : ℕ) : Bool :=
          decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
        let clip (l h a b : ℕ) : ℕ × ℕ :=
          (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
        let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
          if posHit x y i then
            (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
          else (f,l,h)
        let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
          if negHit x y i then
            (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
          else (b,l,h)
        let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ _ _ l h => decide (h ≤ l))
            (fun _ cont i f b l h =>
              if h ≤ l then true else
              let u := forward x y i f l h
              let v := backward x y i b u.2.1 u.2.2
              cont (i+1) u.1 v.1 v.2.1 v.2.2) r
        sweep)) :
    ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 4 + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  subst scan
  decide +kernel

lemma merge_scan (scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (c0 : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 0 + 70) (y.val + 112) 117 0 0 0 109 158 = true)
    (c1 : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 1 + 70) (y.val + 112) 117 0 0 0 109 158 = true)
    (c2 : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 2 + 70) (y.val + 112) 117 0 0 0 109 158 = true)
    (c3 : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 3 + 70) (y.val + 112) 117 0 0 0 109 158 = true)
    (c4 : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + 4 + 70) (y.val + 112) 117 0 0 0 109 158 = true)
    : ∀ x : Fin 50, ∀ y : Fin 41,
        scan (x.val + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
  have parts (r : ℕ) (hr : r < 5) : ∀ x : Fin 10, ∀ y : Fin 41,
      scan (5 * x.val + r + 70) (y.val + 112) 117 0 0 0 109 158 = true := by
    interval_cases r <;> assumption
  intro x y
  have z := parts (x.val % 5) (by omega) ⟨x.val / 5, by omega⟩ y
  change scan (5 * (x.val / 5) + x.val % 5 + 70) (y.val + 112) 117 0 0 0 109 158 = true at z
  rwa [Nat.div_add_mod] at z

lemma finite_sweep :
  let posHit (x y i : ℕ) : Bool :=
    decide (70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265)
  let negHit (x y i : ℕ) : Bool :=
    decide (70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265)
  let clip (l h a b : ℕ) : ℕ × ℕ :=
    (if a ≤ l then max l b else l, if h ≤ b then min h a else h)
  let forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
    if posHit x y i then
      (f+1, clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
    else (f,l,h)
  let backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
    if negHit x y i then
      (b+1, clip l h (i*109-267*b) ((i+1)*109-267*b))
    else (b,l,h)
  let sweep (x y r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ l h => decide (h ≤ l))
      (fun _ cont i f b l h =>
        if h ≤ l then true else
        let u := forward x y i f l h
        let v := backward x y i b u.2.1 u.2.2
        cont (i+1) u.1 v.1 v.2.1 v.2.2) r
  ∀ x : Fin 50, ∀ y : Fin 41,
    sweep (x.val+70) (y.val+112) 117 0 0 0 109 158 = true := by
  intro posHit negHit clip forward backward sweep
  exact merge_scan sweep (sweep_0 sweep rfl) (sweep_1 sweep rfl) (sweep_2 sweep rfl)
    (sweep_3 sweep rfl) (sweep_4 sweep rfl)

/-! ## Recovering the n-th common value

Adapted from the rank inversion at the end of R2. In particular it is
C(j)+1 which is the one-based rank of a common event at position j. -/

set_option maxHeartbeats 1100000 in
lemma zero_of_signs (crossing :
    let P := fun m => InBeatty (√2) m ∧ InBeatty (√3) m
    let C := Nat.count P
    let F := fun n : ℕ => ⌊(n:ℝ)*(1/√6)⌋
    ∀ n m : ℕ, 117 ≤ n → n < m → (C n:ℤ) < F n → F m < C m →
      ∃ j, n ≤ j+117 ∧ P j ∧ F j = C j ∧ F (j+1) = C j + 1)
    (upper : H1) (lower : H2) : OMA.R_oeis_a346308_R1.H3 := by
  let hit (m : ℕ) := InBeatty (√2) m ∧ InBeatty (√3) m
  let cnt := Nat.count hit
  let γ := 1/√6
  let gap := fun n : ℕ => (cnt n:ℝ) - n*γ
  let refCount := fun n : ℕ => ⌊(n:ℝ)*γ⌋
  let Meet := fun n : ℕ => hit n ∧ refCount n = cnt n ∧ refCount (n+1) = cnt n + 1
  have irr6 : Irrational (√6) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (6 : ℕ) by decide +kernel))
  have a_eq (j : ℕ) : a (j+1) = Nat.nth hit j := by
    unfold a
    rw [Nat.add_sub_cancel]
  have signs (B : ℝ) : (∃ n, gap n < -B) ∧ ∃ n, B < gap n :=
    ⟨negative_excursions upper B, positive_excursions lower B⟩
  have gamma_pos : 0 < γ := by unfold γ; positivity
  have sq6_gt : 2 < √6 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (6:ℝ) by norm_num),
      Real.sqrt_nonneg 6]

  have neg_after (N : ℕ) :
      ∃ n > N, (cnt n:ℤ) < refCount n := by
    obtain ⟨n,hn⟩ := (signs (N+1 : ℝ)).1
    unfold gap at hn
    have hc : 0 ≤ (cnt n:ℝ) := by positivity
    have hg : γ ≤ 1 := by
      unfold γ
      rw [div_le_iff₀ (by positivity)]
      linarith [sq6_gt]
    refine ⟨n,?_,?_⟩
    · have : (N:ℝ) < n := by
        linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)]
      exact_mod_cast this
    · have : (cnt n:ℝ) < (⌊(n:ℝ)*γ⌋:ℝ) := by
        linarith [Int.lt_floor_add_one ((n:ℝ)*γ),Nat.cast_nonneg (α:=ℝ) N]
      unfold refCount
      exact_mod_cast this

  have pos_after (N : ℕ) :
      ∃ n > N, refCount n < (cnt n:ℤ) := by
    obtain ⟨n,hn⟩ := (signs (N : ℝ)).2
    unfold gap at hn
    refine ⟨n,?_,?_⟩
    · have hl : cnt n ≤ n := Nat.count_le hit
      have : (N:ℝ) < n := by
        linarith [show (cnt n:ℝ) ≤ n by exact_mod_cast hl,
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) gamma_pos.le]
      exact_mod_cast this
    · have : (⌊(n:ℝ)*γ⌋:ℝ) < cnt n := by
        linarith [Int.floor_le ((n:ℝ)*γ),Nat.cast_nonneg (α:=ℝ) N]
      unfold refCount
      exact_mod_cast this

  have meet_after (N : ℕ) : ∃ j > N, Meet j := by
    obtain ⟨n,hn,hl⟩ := neg_after (N+117)
    obtain ⟨m,hm,hu⟩ := pos_after n
    obtain ⟨j,hj,H⟩ := crossing n m (by omega) hm hl hu
    exact ⟨j,by omega,H⟩

  have match_exact {j : ℕ} (h : Meet j) : d (cnt j+1) = 0 := by
    obtain ⟨hp,hl,hu⟩ := h
    have ha : a (cnt j+1) = j := (a_eq _).trans (Nat.nth_count hp)
    let k := cnt j+1
    have hk : 0 < k := Nat.succ_pos _
    have h₁ : (j:ℝ) < k * √6 := by
      rw [← div_lt_iff₀ (by positivity : 0 < √6),div_eq_mul_one_div]
      have hy := Int.lt_floor_add_one ((j:ℝ)*γ)
      unfold refCount at hl
      rw [hl] at hy
      simpa [k,γ] using hy
    have h₂ : (k:ℝ)*√6 < j+1 := by
      have hy := Int.floor_le (((j+1:ℕ):ℝ)*γ)
      unfold refCount at hu
      rw [hu] at hy
      have hle : (k:ℝ)*√6 ≤ ((j+1:ℕ):ℝ) := by
        rw [← le_div_iff₀ (by positivity : 0 < √6),div_eq_mul_one_div]
        simpa [k,γ] using hy
      have hlt := hle.lt_of_ne ((irr6.natCast_mul hk.ne').ne_nat (j+1))
      simpa using hlt
    have h₃ : ⌊(k:ℝ) * √6⌋ = (j:ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro h₁.le h₂)
    unfold d
    rw [ha,h₃,sub_self]

  have many_matches : {n : ℕ | 0 < n ∧ d n = 0}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j,hj,h⟩ := meet_after (3*N)
    refine ⟨cnt j+1,⟨by omega,match_exact h⟩,?_⟩
    have hs : 1 < 3*γ := by
      unfold γ
      rw [← div_eq_mul_one_div,lt_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
    have ht := Int.lt_floor_add_one ((j:ℝ)*γ)
    have h' := h.2.1
    unfold refCount at h'
    rw [h'] at ht
    have u : (3:ℝ)*N < j := by exact_mod_cast hj
    have hf : (N:ℝ) < ((cnt j+1:ℕ):ℝ) := by
      push_cast at ht ⊢
      linarith [mul_lt_mul_of_pos_right u gamma_pos,
        mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast hf
  exact many_matches

theorem main : H1 → H2 → OMA.R_oeis_a346308_R1.H3 :=
  zero_of_signs (crossing_principle finite_sweep)

end OMA.R_oeis_a346308_R1_H3_R1
