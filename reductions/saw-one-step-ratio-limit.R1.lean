import OMAStatements.S_saw_one_step_ratio_limit

-- Credit: @dhirabhishek
-- Source: Madras and Peters, arXiv:2612.09165, pp. 2 and 6.
-- Quantitative two-step input: Grimmett, Harry Kesten's work in probability theory, Thm 5.1(a).
-- H2 is a proposed cancellation estimate, not a known theorem.

namespace OMA.R_saw_one_step_ratio_limit_R1
open Filter Topology OMA.S_saw_one_step_ratio_limit

-- Submultiplicativity gives a ≥ 1. Use Kesten's two-step estimate at n and n+1
-- with the same (larger) weight at the left endpoint.
def H1 : Prop :=
  ∀ d : ℕ, d = 3 ∨ d = 4 → ∀ μ : ℝ,
    Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) →
    let a := fun n : ℕ => (count d n : ℝ) / μ ^ n
    let w := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
    0 < μ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 1 ≤ a n ∧
      |a (n+2) - a n| ≤ C * w n * a n ∧
      |a (n+3) - a (n+1)| ≤ C * w n * a (n+1)

-- On each parity class require convergence of the signed weighted series
-- of adjacent differences. The negative tails give b. No absolute convergence.
def H2 : Prop :=
  ∀ d : ℕ, d = 3 ∨ d = 4 → ∀ μ : ℝ,
    Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) →
    let a := fun n : ℕ => (count d n : ℝ) / μ ^ n
    let w := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n, b (n+2) - b n = w n * (a n - a (n+1))

-- When x ≥ (1+t)y, the possible loss of relative excess is paid for by
-- the signed increment of b. Thus this potential cannot decrease.
lemma barrier {x y u v w t C b B : ℝ} (ht : 0 < t) (hC : 0 < C) (hw : 0 ≤ w)
    (hx : |u - x| ≤ C*w*x) (hy : |v - y| ≤ C*w*y)
    (hb : B - b = w*(x-y)) (h : (1+t)*y ≤ x) :
    t*(x-(1+t)*y) + C*(2+2*t)*b ≤ t*(u-(1+t)*v) + C*(2+2*t)*B := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hy).2
    (show 0 ≤ t*(1+t) by positivity)
  have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ (2+t)*C*w by positivity)
  linear_combination h1 + h2 + h3 - C*(2+2*t)*hb

lemma compare (x y w b : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (hy : ∀ᶠ n in atTop, 1 ≤ y n)
    (hxstep : ∀ᶠ n in atTop, |x (n+2) - x n| ≤ C*w n*x n)
    (hystep : ∀ᶠ n in atTop, |y (n+2) - y n| ≤ C*w n*y n)
    (hw : ∀ n : ℕ, 1 / ((n : ℝ)+1) ≤ w n)
    (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ n, b (n+2) - b n = w n * (x n - y n))
    (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n in atTop, x n < (1+2*t)*y n := by
  let K := C*(2+2*t)
  have hK : 0 < K := by unfold K; positivity
  have hsmall : ∀ᶠ n in atTop, |K*b n| < t^2/2 := by
    have hlim : Tendsto (fun n => |K*b n|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K)).mul hb).abs
    exact hlim.eventually (gt_mem_nhds (by positivity))
  have htiny : ∀ᶠ n in atTop, |b n| < t/10 := by
    have hlim : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa using hb.abs
    exact hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hy.and (hxstep.and (hystep.and (hsmall.and htiny))))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  by_contra! bad
  let P := fun j => t*(x j-(1+t)*y j) + K*b j
  have start : t^2/2 ≤ P n := by
    obtain ⟨h, _, _, s, _⟩ := hN n hn
    unfold P
    linarith only [(abs_lt.mp s).1, mul_le_mul_of_nonneg_left bad ht.le,
      mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  have gap (j : ℕ) (hj : n ≤ j) (hp : t^2/2 ≤ P j) : (1+t)*y j ≤ x j := by
    have s := (abs_lt.mp (hN j (hn.trans hj)).2.2.2.1).2
    unfold P at hp
    apply le_of_mul_le_mul_left _ ht
    linarith only [s, hp]
  have run (k : ℕ) (hk : k ≤ n) :
      t^2/2 ≤ P (n+2*k) ∧
      (k : ℝ) * (1 / (3*(n : ℝ)+1) * t) ≤ b (n+2*k) - b n := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      let j := n+2*k
      have hj : n ≤ j := by unfold j; omega
      obtain ⟨h, hx, hy', _, _⟩ := hN j (hn.trans hj)
      have g := gap j hj hp
      have hwj := hw j
      have pos : 0 ≤ w j := le_trans (by positivity) hwj
      rw [show n+2*(k+1) = j+2 by unfold j; omega]
      refine ⟨hp.trans (barrier ht hC pos hx hy' (hd j) g), ?_⟩
      have hlow : 1 / (3*(n : ℝ)+1) ≤ w j := by
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hwj
        have hj3 : j ≤ 3*n := by unfold j; omega
        exact_mod_cast Nat.add_le_add_right hj3 1
      have hgap : t ≤ x j - y j := by nlinarith
      have step := mul_le_mul hlow hgap ht.le pos
      rw [← hd j] at step
      change _ ≤ b j - b n at hs
      push_cast
      linarith only [step, hs]
  have last := (run n le_rfl).2
  have hfour : (1 : ℝ)/4 ≤ n * (1 / (3*(n : ℝ)+1)) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have left := (abs_lt.mp (hN n hn).2.2.2.2).1
  have right := (abs_lt.mp (hN (n+2*n) (by omega)).2.2.2.2).2
  linarith only [last, left, right, ht, mul_le_mul_of_nonneg_right hfour ht.le]

theorem main : H1 → H2 → type_of% @OMA.S_saw_one_step_ratio_limit.main := by
  intro h₁ h₂ d hd μ hμ
  let a := fun n : ℕ => (count d n : ℝ) / μ ^ n
  let w := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
  obtain ⟨hm, C, hc, h⟩ := h₁ d hd μ hμ
  obtain ⟨b, hb, db⟩ := h₂ d hd μ hμ
  have ha : ∀ᶠ n in atTop, 1 ≤ a n := h.mono fun _ p => p.1
  have ha' : ∀ᶠ n in atTop, 1 ≤ a (n+1) :=
    (tendsto_add_atTop_nat 1).eventually ha
  have hw : ∀ n : ℕ, 1 / ((n : ℝ)+1) ≤ w n := by
    intro n
    unfold w
    apply one_div_le_one_div_of_le (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ (n : ℝ)+1 by simp) (show (1/3 : ℝ) ≤ 1 by norm_num)
  have f := compare a (fun n => a (n+1)) w b hc ha'
    (h.mono fun _ p => p.2.1) (h.mono fun _ p => p.2.2) hw hb db
  have r := compare (fun n => a (n+1)) a w (fun n => -b n) hc ha
    (h.mono fun _ p => p.2.2) (h.mono fun _ p => p.2.1) hw
    (by simpa using hb.neg) (by
      intro n
      have hb' : b (n+2) - b n = w n * (a n - a (n+1)) := db n
      linarith only [hb'])
  have lim : Tendsto (fun n => a (n+1) / a n) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/4 := by positivity
    filter_upwards [ha, f _ he', r _ he'] with n hn hf hr
    have hpos : 0 < a n := by linarith
    have low : 1 < (1+2*(ε/4)) * (a (n+1) / a n) := by
      rw [← mul_div_assoc, lt_div_iff₀ hpos, one_mul]
      exact hf
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra! bad
      nlinarith [mul_le_mul_of_nonneg_left bad he.le]
    · have up := (div_lt_iff₀ hpos).mpr hr
      linarith
  have result : Tendsto (fun n => μ * (a (n+1) / a n)) atTop (𝓝 μ) := by
    simpa using (tendsto_const_nhds (x := μ)).mul lim
  apply result.congr'
  filter_upwards [ha] with n hn
  have cn : (count d n : ℝ) ≠ 0 := by
    intro hz
    norm_num [a, hz] at hn
  simp only [a, pow_succ]
  field_simp

end OMA.R_saw_one_step_ratio_limit_R1
