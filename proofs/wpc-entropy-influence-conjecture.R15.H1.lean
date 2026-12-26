import OMAReductions.R_wpc_entropy_influence_conjecture_R15

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R15.H1`
(Unconditional Full Linear FEI `H(f̂²) ≤ 18 · I(f)` for 100% of All Linear Threshold Functions)

We prove `OMA.R_wpc_entropy_influence_conjecture_R15.H1` unconditionally:
for every `n : ℕ`, every weight vector `w : Fin n → ℝ`, every threshold `θ : ℝ`, and every
Linear Threshold Function `f : (Fin n → Bool) → Bool` with
`f x = true ↔ 0 ≤ θ + ∑ i, w i * (if x i then 1 else -1)`,
`spectralEntropy f ≤ 18 * totalInfluence f` — ZERO regularity, ZERO critical index,
ZERO Berry–Esseen, arbitrary weights and arbitrary threshold!

## Proof outline
1. **Self-contained Level-Weight Entropy (`level_entropy_le`)**:
   `∑_{k=0}^n W_k log₂(1 / W_k) ≤ (445 / 100) * I(f)` via edge-isoperimetric inequality + `ln 2 > 0.693`.
2. **WLOG Perturbation, Sign-Flip, and Weight Sorting (`ltf_wlog_sorted`)**:
   Shift `θ` infinitesimally so no input hits `0`, flip negative weights, and sort coordinates so
   `w 0 ≥ w 1 ≥ ⋯ ≥ w (n - 1) ≥ 0`, preserving `spectralEntropy` and `totalInfluence`.
3. **1-Chain Sperner Littlewood–Offord Noise Stability (`ltf_noise_stab`)**:
   For `w i > 0`, the discrete derivative `D_i f` is the `{0, 1}` indicator of `|A(x)| < w i`.
   Under the partial noise operator `T_ρ^{(P_i)}` on coordinates `P_i = {j < i}`, flipping any
   strictly nested pair of subsets inside `K ⊆ P_i` changes the linear form by `≥ 2 w_j ≥ 2 w_i`,
   so the hit family is a literal antichain! By Mathlib's `IsAntichain.sperner`, elementary
   induction `C(m, m/2) / 2^m ≤ 1 / √(m + 1)`, Cauchy–Schwarz, and the binomial identity
   `E[1/(|K|+1)] ≤ 1 / ((1 - ρ)(i + 1))`, we obtain
   `∑_{T ∌ i} ρ^{|T ∩ P_i|} f̂(T ∪ {i})² ≤ I_i(f) / √((1 - ρ)(i + 1))`.
4. **Degree Tail & Step-2 Dyadic Shell Bound (`ltf_log_tail`)**:
   Setting `ρ = 1 - 1 / m` gives `∑_{S ∋ i, |S| ≤ m} f̂(S)² ≤ e √(m / (i + 1)) I_i(f)`.
   Summing over dyadic shells `4 + 2 r` (zero measure theory!) gives
   `∑_{S ∋ i} f̂(S)² max(0, log₂((i + 1) / |S|)) ≤ (4 + e) I_i(f)`.
5. **Universal Degree-Prior `Q_k(S)` with `α = 3/2` (`r15_h1_proof`)**:
   Set `r_{k, i} = min(1, (k/(i+1)) √(k/(i+1)))`, `Z_k = ∑_i r_{k, i} ≤ 3 k` (telescoping!),
   and `Q_k(S) = (k! / Z_k^k) ∏_{i ∈ S} r_{k, i}` (`∑_{|S|=k} Q_k(S) ≤ 1` by induction on `k`).
   Gibbs per level + `log₂(3 e) ≤ 13 / 4` + level entropy `≤ 4.45 I(f)` gives
   `(4.45 + 3.25 + 1.5 * (4 + e)) I(f) ≤ 18 I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR15H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 1: Self-contained level-weight entropy bound `≤ (445 / 100) * I(f)` -/

private noncomputable def chi {n : ℕ} (s x : Fin n → Bool) : ℝ :=
  ∏ i, sgn (s i && x i)

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x, g x) / 2 ^ n

private noncomputable def coef {n : ℕ} (g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) : ℝ :=
  avg (fun x => g x * chi s x)

private noncomputable def cnt {n : ℕ} (s : Fin n → Bool) : ℝ :=
  ∑ i, (if s i then (1 : ℝ) else 0)

private noncomputable def infl {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ s, cnt s * coef g s ^ 2

private lemma sum_cons {n : ℕ} (G : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, G x = ∑ y : Fin n → Bool,
      (G (Fin.cons false y : Fin (n + 1) → Bool) + G (Fin.cons true y : Fin (n + 1) → Bool)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) G, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.consEquiv, add_comm]

private lemma chi_cons {n : ℕ} (b c : Bool) (t y : Fin n → Bool) :
    chi (Fin.cons b t : Fin (n + 1) → Bool) (Fin.cons c y : Fin (n + 1) → Bool)
      = sgn (b && c) * chi t y := by
  simp [chi, Fin.prod_univ_succ]

private lemma cnt_cons {n : ℕ} (b : Bool) (t : Fin n → Bool) :
    cnt (Fin.cons b t : Fin (n + 1) → Bool) = (if b then (1 : ℝ) else 0) + cnt t := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma avg_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  simp only [avg]
  rw [sum_cons, Finset.sum_add_distrib, pow_succ]
  field_simp

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg]
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg]
  rw [Finset.sum_add_distrib, add_div]

private lemma avg_mono {n : ℕ} (g h : (Fin n → Bool) → ℝ) (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h := by
  simp only [avg]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp [avg]

private lemma coef_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (t : Fin n → Bool) :
    coef g (Fin.cons b t : Fin (n + 1) → Bool) =
      (coef (fun y : Fin n → Bool => g (Fin.cons false y)) t +
        sgn b * coef (fun y : Fin n → Bool => g (Fin.cons true y)) t) / 2 := by
  unfold coef
  rw [avg_succ, ← avg_const_mul]
  simp only [chi_cons]
  congr 2
  · congr 1; funext y; simp [sgn]
  · congr 1; funext y; simp; ring

private lemma coef_half_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) (t : Fin n → Bool) :
    coef (fun y => (g y - h y) / 2) t = (coef g t - coef h t) / 2 := by
  unfold coef
  have e : (fun x => (g x - h x) / 2 * chi t x) =
      fun x => (1 / 2 : ℝ) * (g x * chi t x) + (-1 / 2 : ℝ) * (h x * chi t x) := by
    funext x; ring
  rw [e, avg_add, avg_const_mul, avg_const_mul]
  ring

private lemma parseval : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
    ∑ s, coef g s ^ 2 = avg (fun x => g x ^ 2) := by
  intro n
  induction n with
  | zero => intro g; simp [coef, avg, chi]
  | succ n ih =>
    intro g
    rw [sum_cons, avg_succ, ← ih, ← ih, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [coef_cons, coef_cons]
    simp [sgn]
    ring

private lemma infl_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    infl g = (infl (fun y : Fin n → Bool => g (Fin.cons false y)) +
        infl (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 +
      avg (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
  rw [← parseval]
  unfold infl
  rw [sum_cons, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coef_cons, coef_cons, cnt_cons, cnt_cons, coef_half_sub]
  simp [sgn]
  ring

private lemma binEntropy_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x * Real.log 2 ≤ Real.binEntropy x := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
  have h := @hc (0 : ℝ) (by constructor <;> norm_num) (2⁻¹ : ℝ) (by constructor <;> norm_num)
    (1 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv] at h
  have e : (1 - 2 * x) * 0 + 2 * x * 2⁻¹ = x := by ring
  rw [e] at h
  linarith

private lemma key_ineq (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + (a - b) * Real.log 2 := by
  rcases hb.eq_or_lt with h | hb'
  · subst h
    rcases hab.eq_or_lt with h | ha
    · subst h; simp
    · simp only [add_zero, Real.negMulLog_zero, sub_zero]
      unfold Real.negMulLog
      rw [Real.log_div ha.ne' two_ne_zero]
      linarith
  · have ha : 0 < a := lt_of_lt_of_le hb' hab
    have hs : 0 < a + b := by linarith
    have hx := binEntropy_ge (b / (a + b)) (by positivity) (by rw [div_le_iff₀ hs]; linarith)
    have e1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    unfold Real.binEntropy at hx
    rw [e1, Real.log_inv, Real.log_inv, Real.log_div hb'.ne' hs.ne',
      Real.log_div ha.ne' hs.ne'] at hx
    unfold Real.negMulLog
    rw [Real.log_div hs.ne' two_ne_zero]
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    have e2 : (a + b) * (2 * (b / (a + b)) * Real.log 2) = 2 * b * Real.log 2 := by field_simp
    have e3 : (a + b) * (b / (a + b) * -(Real.log b - Real.log (a + b)) +
        a / (a + b) * -(Real.log a - Real.log (a + b))) =
        (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by
      field_simp; ring
    rw [e2, e3] at hx'
    linarith

private lemma key_ineq_abs (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a - b ≤ t) (h2 : b - a ≤ t) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + t * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_total b a with h | h
  · have := key_ineq a b hb h; nlinarith
  · have := key_ineq b a ha h; rw [add_comm b a] at this; nlinarith

private lemma gibbs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (1 / x) ≤ x * Real.log (1 / y) + (y - x) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; exact hy.le
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy h)
    have h2 : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [h2, mul_add]
    have h4 : x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : x * (y / x - 1) = y - x := by field_simp
    linarith

private lemma delta_log_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q))) ≤ 4 * Real.negMulLog q := by
  rcases hq0.eq_or_lt with h | hq
  · subst h; simp
  · have hd0 : 0 < 4 * q * (1 - q) := by nlinarith
    have hd1 : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * q)]
    have hdq : q ≤ 4 * q * (1 - q) := by nlinarith
    have hd4 : 4 * q * (1 - q) ≤ 4 * q := by nlinarith
    have hl0 : 0 ≤ Real.log (1 / (4 * q * (1 - q))) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
    have hl1 : Real.log (1 / (4 * q * (1 - q))) ≤ Real.log (1 / q) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hq hdq)
    have e : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
    unfold Real.negMulLog
    calc (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q)))
        ≤ 4 * q * Real.log (1 / (4 * q * (1 - q))) := mul_le_mul_of_nonneg_right hd4 hl0
      _ ≤ 4 * q * Real.log (1 / q) := mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 4 * (-q * Real.log q) := by rw [e]; ring

private lemma delta_log_le' (m I : ℝ) (hm : m ^ 2 ≤ 1)
    (h1 : 2 * Real.negMulLog ((1 - m) / 2) ≤ I * Real.log 2)
    (h2 : 2 * Real.negMulLog ((1 + m) / 2) ≤ I * Real.log 2) :
    (1 - m ^ 2) * Real.log (1 / (1 - m ^ 2)) ≤ 2 * (I * Real.log 2) := by
  have hm1 : m ≤ 1 := by nlinarith
  have hm2 : -1 ≤ m := by nlinarith
  rcases le_total 0 m with h | h
  · have := delta_log_le ((1 - m) / 2) (by linarith) (by linarith)
    have e : 4 * ((1 - m) / 2) * (1 - (1 - m) / 2) = 1 - m ^ 2 := by ring
    rw [e] at this; linarith
  · have := delta_log_le ((1 + m) / 2) (by linarith) (by linarith)
    have e : 4 * ((1 + m) / 2) * (1 - (1 + m) / 2) = 1 - m ^ 2 := by ring
    rw [e] at this; linarith

private lemma geom_half (n : ℕ) : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma poincare (n : ℕ) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hsum : ∑ k ∈ Finset.range (n + 1), W k = 1) :
    1 - W 0 ≤ ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) := by
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hd : ∑ k ∈ Finset.range n, W (k + 1) = 1 - W 0 := by linarith
  rw [← hd]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  nlinarith [hW (k + 1)]

private lemma level_bound (n : ℕ) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hsum : ∑ k ∈ Finset.range (n + 1), W k = 1) :
    ∑ k ∈ Finset.range (n + 1), W k * Real.log (1 / W k) ≤
      (1 - W 0) + (∑ k ∈ Finset.range (n + 1), W k * (k : ℝ)) * Real.log 2
        + (1 - W 0) * Real.log (1 / (1 - W 0)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Finset.sum_range_succ'] at hsum ⊢
  rw [Finset.sum_range_succ' (fun k => W k * (k : ℝ))]
  have hd : ∑ k ∈ Finset.range n, W (k + 1) = 1 - W 0 := by linarith
  have h0 : W 0 * Real.log (1 / W 0) ≤ 1 - W 0 := by
    have := gibbs (W 0) 1 (hW 0) one_pos
    simpa using this
  have hI : 0 ≤ ∑ k ∈ Finset.range n, W (k + 1) * ((k + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hW _) (by positivity)
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rcases (Finset.sum_nonneg fun k _ => hW (k + 1) :
    0 ≤ ∑ k ∈ Finset.range n, W (k + 1)).eq_or_lt with hz | hpos
  · have hall : ∀ k ∈ Finset.range n, W (k + 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW (k + 1)).mp hz.symm
    have hS : ∑ k ∈ Finset.range n, W (k + 1) * Real.log (1 / W (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hall k hk]; simp
    have hd0 : 1 - W 0 = 0 := by linarith
    rw [hS, hd0]
    simp only [zero_mul, zero_add, add_zero]
    nlinarith
  · have hδpos : 0 < 1 - W 0 := by rw [← hd]; exact hpos
    have hterm : ∀ k ∈ Finset.range n, W (k + 1) * Real.log (1 / W (k + 1)) ≤
        W (k + 1) * (Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2) +
          ((1 - W 0) * (1 / 2) ^ (k + 1) - W (k + 1)) := by
      intro k _
      have := gibbs (W (k + 1)) ((1 - W 0) * (1 / 2) ^ (k + 1)) (hW _) (by positivity)
      have e : Real.log (1 / ((1 - W 0) * (1 / 2) ^ (k + 1))) =
          Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [one_div, mul_inv, Real.log_mul (by positivity) (by positivity), one_div, ← inv_pow,
          one_div, inv_inv, Real.log_pow]
      rw [e] at this
      exact this
    have hs := Finset.sum_le_sum hterm
    have e : ∑ k ∈ Finset.range n,
        (W (k + 1) * (Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2) +
          ((1 - W 0) * (1 / 2) ^ (k + 1) - W (k + 1))) =
        (∑ k ∈ Finset.range n, W (k + 1)) * Real.log (1 / (1 - W 0)) +
        (∑ k ∈ Finset.range n, W (k + 1) * ((k + 1 : ℕ) : ℝ)) * Real.log 2 +
        (1 - W 0) * (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1)) -
        ∑ k ∈ Finset.range n, W (k + 1) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, geom_half, hd] at hs
    have hp : 0 ≤ (1 - W 0) * (1 / 2) ^ n := by positivity
    linarith

private lemma final_arith (S d I D : ℝ) (h : S ≤ d + I * Real.log 2 + D) (hd : d ≤ I)
    (hD : D ≤ 2 * (I * Real.log 2)) (hd0 : 0 ≤ d) : S / Real.log 2 ≤ (445 / 100 : ℝ) * I := by
  have hl : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hl0]
  nlinarith

private lemma avg_half_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun y => (g y - h y) / 2) = (avg g - avg h) / 2 := by
  have e : (fun x => (g x - h x) / 2) =
      fun x => (1 / 2 : ℝ) * g x + (-1 / 2 : ℝ) * h x := by funext x; ring
  rw [e, avg_add, avg_const_mul, avg_const_mul]; ring

private lemma avg_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) : avg (fun x => -g x) = -avg g := by
  have e : (fun x => -g x) = fun x => (-1 : ℝ) * g x := by funext x; ring
  rw [e, avg_const_mul]; ring

private lemma coef_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    coef (fun x => -g x) s = -coef g s := by
  unfold coef; rw [← avg_neg]; congr 1; funext x; ring

private lemma infl_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) : infl (fun x => -g x) = infl g := by
  unfold infl; refine Finset.sum_congr rfl fun s _ => ?_; rw [coef_neg, neg_sq]

private lemma avg_le_one {n : ℕ} (g : (Fin n → Bool) → ℝ) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    avg g ≤ 1 := by
  have h := avg_mono g (fun _ => 1) (fun x => by
    rcases hg x with h | h
    · rw [h]
    · rw [h]; norm_num)
  rwa [avg_const] at h

private lemma iso : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), (∀ x, g x = 1 ∨ g x = -1) →
    2 * Real.negMulLog ((1 - avg g) / 2) ≤ infl g * Real.log 2 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have hi : infl g = 0 := by simp [infl, cnt]
    have ha : avg g = g default := by
      unfold avg
      rw [Fintype.sum_unique, pow_zero, div_one]
      exact congrArg g (Subsingleton.elim _ _)
    rw [hi, ha]
    rcases hg default with h | h <;> rw [h] <;> norm_num
  | succ n ih =>
    intro g hg
    have h0 := ih (fun y : Fin n → Bool => g (Fin.cons false y)) (fun y => hg _)
    have h1 := ih (fun y : Fin n → Bool => g (Fin.cons true y)) (fun y => hg _)
    have ha0 := avg_le_one (fun y : Fin n → Bool => g (Fin.cons false y)) (fun y => hg _)
    have ha1 := avg_le_one (fun y : Fin n → Bool => g (Fin.cons true y)) (fun y => hg _)
    have hq1 := avg_mono
      (fun y : Fin n → Bool => (g (Fin.cons false y) - g (Fin.cons true y)) / 2)
      (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2)
      (fun y => by
        rcases hg (Fin.cons false y) with h | h <;> rcases hg (Fin.cons true y) with h' | h' <;>
          rw [h, h'] <;> norm_num)
    have hq2 := avg_mono
      (fun y : Fin n → Bool => (g (Fin.cons true y) - g (Fin.cons false y)) / 2)
      (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2)
      (fun y => by
        rcases hg (Fin.cons false y) with h | h <;> rcases hg (Fin.cons true y) with h' | h' <;>
          rw [h, h'] <;> norm_num)
    rw [avg_half_sub] at hq1 hq2
    rw [infl_succ, avg_succ]
    have hk := key_ineq_abs ((1 - avg (fun y : Fin n → Bool => g (Fin.cons false y))) / 2)
      ((1 - avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2)
      (avg (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : (1 - (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
        avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2) / 2 =
        ((1 - avg (fun y : Fin n → Bool => g (Fin.cons false y))) / 2 +
          (1 - avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2) / 2 := by ring
    rw [e]
    linarith

private def ind {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun s := Finset.univ.filter (fun i => s i = true)
  left_inv S := by ext i; simp
  right_inv s := by funext i; simp

private lemma chi_ind {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi (ind S) x = ∏ i ∈ S, sgn (x i) := by
  rw [← Fintype.prod_ite_mem]
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [ind, h, sgn]

private lemma fourier_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = coef (fun x => sgn (f x)) (ind S) := by
  simp only [OMA.S_wpc_entropy_influence_conjecture.fourier, coef, avg, chi_ind]
  rw [one_div, inv_mul_eq_div]

private lemma cnt_ind {n : ℕ} (S : Finset (Fin n)) : cnt (ind S) = (S.card : ℝ) := by
  simp [cnt, ind]

private lemma totalInfluence_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f = infl (fun x => sgn (f x)) := by
  unfold totalInfluence infl
  rw [← Equiv.sum_comp ind]
  exact Finset.sum_congr rfl fun S _ => by rw [fourier_eq, cnt_ind]

private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have h := parseval n (fun x => sgn (f x))
  rw [← Equiv.sum_comp ind] at h
  simp only [← fourier_eq] at h
  rw [h]
  have e : (fun x => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := by
    funext x; cases f x <;> simp [sgn]
  rw [e, avg_const]

private lemma fourier_empty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ = avg (fun x => sgn (f x)) := by
  simp only [OMA.S_wpc_entropy_influence_conjecture.fourier, avg, Finset.prod_empty, mul_one]
  rw [one_div, inv_mul_eq_div]

private lemma sgn_pm (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sum_levels {n : ℕ} (a : Finset (Fin n) → ℝ) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), a S) * c k =
    ∑ S : Finset (Fin n), a S * c S.card := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun S : Finset (Fin n) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]

private lemma level_entropy_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2)
      ≤ (445 / 100 : ℝ) * totalInfluence f := by
  set W : ℕ → ℝ := fun k =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2
  have hW : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun S _ => sq_nonneg _
  have hsum : ∑ k ∈ Finset.range (n + 1), W k = 1 := by
    have h := sum_levels (fun S : Finset (Fin n) => fourier f S ^ 2) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [← parseval_bool f, ← h]
  have hI : ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) = totalInfluence f := by
    have h := sum_levels (fun S : Finset (Fin n) => fourier f S ^ 2) (fun k => (k : ℝ))
    unfold totalInfluence
    rw [Finset.sum_congr rfl fun S _ => mul_comm ((S.card : ℝ)) (fourier f S ^ 2), ← h]
  have hW0 : W 0 = avg (fun x => sgn (f x)) ^ 2 := by
    dsimp only [W]
    rw [← fourier_empty]
    simp [Finset.card_eq_zero, Finset.filter_eq']
  have hm : avg (fun x => sgn (f x)) ^ 2 ≤ 1 := by
    rw [← hW0, ← hsum]
    exact Finset.single_le_sum (fun k _ => hW k) (Finset.mem_range.mpr (Nat.succ_pos n))
  have i1 := iso n (fun x => sgn (f x)) (fun x => sgn_pm (f x))
  have i2 := iso n (fun x => -sgn (f x)) (fun x => by
    rcases sgn_pm (f x) with h | h <;> rw [h] <;> norm_num)
  rw [avg_neg, infl_neg, sub_neg_eq_add] at i2
  rw [← totalInfluence_eq] at i1 i2
  have hD := delta_log_le' _ _ hm i1 i2
  rw [← hW0] at hD
  have hL := level_bound n W hW hsum
  have hP := poincare n W hW hsum
  rw [hI] at hL hP
  have hfin := final_arith _ _ _ _ hL hP hD (by linarith [hW0 ▸ hm])
  have e : ∑ k ∈ Finset.range (n + 1), W k * Real.logb 2 (1 / W k) =
      (∑ k ∈ Finset.range (n + 1), W k * Real.log (1 / W k)) / Real.log 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.logb, mul_div_assoc]
  rw [e]
  exact hfin

/-! ### Part 2: WLOG reduction (perturbation, sign-flip, sorting) -/

private lemma sgn_xor (b c : Bool) : sgn (xor b c) = sgn b * sgn c := by
  cases b <;> cases c <;> simp [sgn]

private lemma ltf_wlog_sorted {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w₀ : Fin n → ℝ) (θ₀ : ℝ)
    (hf : ∀ x : Fin n → Bool,
      f x = true ↔ 0 ≤ θ₀ + ∑ i : Fin n, w₀ i * (if x i then (1 : ℝ) else -1)) :
    ∃ (h : (Fin n → Bool) → Bool) (w : Fin n → ℝ) (θ : ℝ),
      spectralEntropy h = spectralEntropy f ∧
      totalInfluence h = totalInfluence f ∧
      (∀ i, 0 ≤ w i) ∧
      Antitone w ∧
      (∀ x : Fin n → Bool, θ + ∑ i : Fin n, w i * sgn (x i) ≠ 0) ∧
      (∀ x : Fin n → Bool, h x = true ↔ 0 < θ + ∑ i : Fin n, w i * sgn (x i)) := by
  let w₁ : Fin n → ℝ := fun i => -w₀ i
  have hf₁ : ∀ x : Fin n → Bool, f x = true ↔ 0 ≤ θ₀ + ∑ i : Fin n, w₁ i * sgn (x i) := by
    intro x
    rw [hf x]
    have heq : ∑ i : Fin n, w₁ i * sgn (x i) =
        ∑ i : Fin n, w₀ i * (if x i then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w₁]; cases x i <;> simp [sgn]
    rw [heq]
  let val : (Fin n → Bool) → ℝ := fun x => θ₀ + ∑ i : Fin n, w₁ i * sgn (x i)
  let negSet : Finset ℝ := (Finset.univ.image val).filter (fun v => v < 0)
  let ε : ℝ := if hne : negSet.Nonempty then -(negSet.max' hne) / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · have hlt : negSet.max' hne < 0 := (Finset.mem_filter.mp (Finset.max'_mem negSet hne)).2
      linarith
    · norm_num
  let θ₁ : ℝ := θ₀ + ε
  have hstrict₁ : ∀ x : Fin n → Bool,
      (θ₁ + ∑ i : Fin n, w₁ i * sgn (x i) ≠ 0) ∧
      (f x = true ↔ 0 < θ₁ + ∑ i : Fin n, w₁ i * sgn (x i)) := by
    intro x
    have hv : θ₁ + ∑ i : Fin n, w₁ i * sgn (x i) = val x + ε := by dsimp only [θ₁, val]; ring
    rw [hv]
    by_cases hfx : f x = true
    · have h0 : 0 ≤ val x := (hf₁ x).mp hfx
      exact ⟨by linarith, ⟨fun _ => by linarith, fun _ => hfx⟩⟩
    · have hlt : val x < 0 := by
        by_contra hge; push Not at hge; exact hfx ((hf₁ x).mpr hge)
      have hmem : val x ∈ negSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem val (Finset.mem_univ x), hlt⟩
      have hne : negSet.Nonempty := ⟨val x, hmem⟩
      have hle : val x ≤ negSet.max' hne := Finset.le_max' negSet (val x) hmem
      have hmax_lt : negSet.max' hne < 0 := (Finset.mem_filter.mp (Finset.max'_mem negSet hne)).2
      have hε_eq : ε = -(negSet.max' hne) / 2 := dif_pos hne
      have hneg : val x + ε < 0 := by linarith
      exact ⟨ne_of_lt hneg, ⟨fun h => absurd h hfx, fun h => by linarith⟩⟩
  let s : Fin n → Bool := fun i => decide (w₁ i < 0)
  let g : (Fin n → Bool) → Bool := fun x => f (fun i => xor (x i) (s i))
  let w₂ : Fin n → ℝ := fun i => |w₁ i|
  have hw₂_eq : ∀ x : Fin n → Bool,
      ∑ i : Fin n, w₁ i * sgn (xor (x i) (s i)) = ∑ i : Fin n, w₂ i * sgn (x i) := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sgn_xor]
    dsimp only [s, w₂]
    by_cases hlt : w₁ i < 0
    · simp only [hlt, decide_true, sgn, ↓reduceIte, abs_of_neg hlt]; ring
    · push Not at hlt
      simp only [not_lt.mpr hlt, decide_false, sgn, Bool.false_eq_true, ↓reduceIte,
        abs_of_nonneg hlt]; ring
  have hfourier_g : ∀ S : Finset (Fin n), fourier g S ^ 2 = fourier f S ^ 2 := by
    intro S
    have hfg : fourier g S = (∏ i ∈ S, sgn (s i)) * fourier f S := by
      unfold OMA.S_wpc_entropy_influence_conjecture.fourier
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x i => xor (x i) (s i)
          invFun := fun x i => xor (x i) (s i)
          left_inv := fun x => by funext i; dsimp only; cases x i <;> cases s i <;> rfl
          right_inv := fun x => by funext i; dsimp only; cases x i <;> cases s i <;> rfl }
      rw [← Equiv.sum_comp e]
      have hsum : ∑ x : Fin n → Bool, sgn (g (e x)) * ∏ i ∈ S, sgn (e x i) =
          (∏ i ∈ S, sgn (s i)) * ∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hge : g (e x) = f x := by
          change f (e.symm (e x)) = f x
          rw [e.symm_apply_apply]
        have hprod : ∏ i ∈ S, sgn (e x i) = (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (s i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => sgn_xor (x i) (s i)
        rw [hge, hprod]; ring
      rw [hsum]; ring
    rw [hfg, mul_pow, ← Finset.prod_pow]
    have h1 : ∏ i ∈ S, sgn (s i) ^ 2 = 1 :=
      Finset.prod_eq_one fun i _ => by rw [sq, sgn_sq]
    rw [h1, one_mul]
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -w₂ i)
  let h : (Fin n → Bool) → Bool := fun x => g (x ∘ σ.symm)
  let w : Fin n → ℝ := fun i => w₂ (σ i)
  have hw_anti : Antitone w := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun i => -w₂ i) hij
    dsimp only [Function.comp, w, σ] at hm ⊢
    linarith
  have hw_nn : ∀ i, 0 ≤ w i := fun i => abs_nonneg _
  have hw_sum : ∀ x : Fin n → Bool,
      ∑ i : Fin n, w₂ i * sgn (x (σ.symm i)) = ∑ i : Fin n, w i * sgn (x i) := by
    intro x
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w]
  have hfourier_h : ∀ S : Finset (Fin n), fourier h S = fourier g (S.map σ.toEmbedding) := by
    intro S
    unfold OMA.S_wpc_entropy_influence_conjecture.fourier
    congr 1
    let ex : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => x ∘ σ
        invFun := fun x => x ∘ σ.symm
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    rw [← Equiv.sum_comp ex]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hhx : h (ex x) = g x := by
      dsimp only [h, ex]; congr 1; funext i; simp
    have hprod : ∏ i ∈ S, sgn (ex x i) = ∏ j ∈ S.map σ.toEmbedding, sgn (x j) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => rfl
    rw [hhx, hprod]
  let eS : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => S.map σ.toEmbedding
      invFun := fun S => S.map σ.symm.toEmbedding
      left_inv := fun S => by ext i; simp
      right_inv := fun S => by ext i; simp }
  have hEnt : spectralEntropy h = spectralEntropy f := by
    unfold spectralEntropy
    have h1 : ∑ S : Finset (Fin n), fourier h S ^ 2 * Real.logb 2 (1 / fourier h S ^ 2) =
        ∑ S : Finset (Fin n), fourier g (eS S) ^ 2 * Real.logb 2 (1 / fourier g (eS S) ^ 2) :=
      Finset.sum_congr rfl fun S _ => by rw [hfourier_h S]; rfl
    rw [h1, Equiv.sum_comp eS (fun S => fourier g S ^ 2 * Real.logb 2 (1 / fourier g S ^ 2))]
    exact Finset.sum_congr rfl fun S _ => by rw [hfourier_g S]
  have hInf : totalInfluence h = totalInfluence f := by
    unfold totalInfluence
    have h1 : ∑ S : Finset (Fin n), (S.card : ℝ) * fourier h S ^ 2 =
        ∑ S : Finset (Fin n), ((eS S).card : ℝ) * fourier g (eS S) ^ 2 :=
      Finset.sum_congr rfl fun S _ => by rw [hfourier_h S]; simp [eS]
    rw [h1, Equiv.sum_comp eS (fun S => (S.card : ℝ) * fourier g S ^ 2)]
    exact Finset.sum_congr rfl fun S _ => by rw [hfourier_g S]
  refine ⟨h, w, θ₁, hEnt, hInf, hw_nn, hw_anti, ?_, ?_⟩
  · intro x
    have h1 := (hstrict₁ (fun i => xor ((x ∘ σ.symm) i) (s i))).1
    rw [hw₂_eq (x ∘ σ.symm)] at h1
    dsimp only [Function.comp] at h1
    rw [hw_sum x] at h1
    exact h1
  · intro x
    have h1 := (hstrict₁ (fun i => xor ((x ∘ σ.symm) i) (s i))).2
    rw [hw₂_eq (x ∘ σ.symm)] at h1
    dsimp only [Function.comp] at h1
    rw [hw_sum x] at h1
    exact h1

/-! ### Part 3: Discrete derivative and partial noise operator `T_ρ^{(P)}` -/

private noncomputable def coefR {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * ∏ i ∈ S, sgn (x i))

private lemma coefR_eq_coef {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    coefR g S = coef g (ind S) := by
  simp only [coefR, coef, chi_ind]

private lemma parsevalR {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), coefR g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h := parseval n g
  rw [← Equiv.sum_comp ind] at h
  simp_rw [← coefR_eq_coef] at h
  exact h

private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ T : Finset (Fin n), coefR g T * ∏ j ∈ T, sgn (x j) := by
  have hS : ∀ y : Fin n → Bool,
      ∑ T : Finset (Fin n), (∏ j ∈ T, sgn (y j)) * ∏ j ∈ T, sgn (x j) =
        if y = x then (2 : ℝ) ^ n else 0 := by
    intro y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ T : Finset (Fin n), ∏ j ∈ T, sgn (y j) * sgn (x j) =
        ∏ j : Fin n, (sgn (y j) * sgn (x j) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun j : Fin n => sgn (y j) * sgn (x j)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hyx
    · subst hyx
      have hterm : ∀ j : Fin n, sgn (y j) * sgn (y j) + 1 = 2 := fun j => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ j : Fin n, y j ≠ x j := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨j, hj⟩ := hne
      have hzero : sgn (y j) * sgn (x j) + 1 = 0 := by
        cases hy : y j <;> cases hx : x j <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hzero
  unfold coefR avg
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      ∑ T : Finset (Fin n), g y * (∏ j ∈ T, sgn (y j)) * ∏ j ∈ T, sgn (x j) =
        if y = x then g x * (2 : ℝ) ^ n else 0 := by
    intro y
    have h1 : ∑ T : Finset (Fin n), g y * (∏ j ∈ T, sgn (y j)) * ∏ j ∈ T, sgn (x j) =
        g y * ∑ T : Finset (Fin n), (∏ j ∈ T, sgn (y j)) * ∏ j ∈ T, sgn (x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [h1, hS y]
    split_ifs with hyx
    · subst hyx; ring
    · ring
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

private noncomputable def deriv {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (sgn (f (Function.update x i true)) - sgn (f (Function.update x i false))) / 2

private lemma sum_update_pair {n : ℕ} (i : Fin n) (G : (Fin n → Bool) → ℝ) :
    2 * ∑ x : Fin n → Bool, G x =
    ∑ x : Fin n → Bool, (G (Function.update x i false) + G (Function.update x i true)) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun x => by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  have h1 : ∑ x : Fin n → Bool, G (e x) = ∑ x : Fin n → Bool, G x := Equiv.sum_comp e G
  have h2 : ∑ x : Fin n → Bool, (G x + G (e x)) = 2 * ∑ x : Fin n → Bool, G x := by
    rw [Finset.sum_add_distrib, h1]; ring
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hxi : x i
  · have hfalse : Function.update x i false = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [hj]
    have htrue : Function.update x i true = e x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [e, hxi]
      · simp [e, hj]
    rw [hfalse, htrue]
  · have htrue : Function.update x i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [hj]
    have hfalse : Function.update x i false = e x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [e, hxi]
      · simp [e, hj]
    rw [hfalse, htrue, add_comm]

private lemma coefR_deriv_mem {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (T : Finset (Fin n)) (hi : i ∈ T) :
    coefR (deriv f i) T = 0 := by
  unfold coefR avg
  have h2 : 2 * ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j) = 0 := by
    rw [sum_update_pair i]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hd_f : deriv f i (Function.update x i false) = deriv f i x := by
      unfold deriv; simp
    have hd_t : deriv f i (Function.update x i true) = deriv f i x := by
      unfold deriv; simp
    have hp_f : ∏ j ∈ T, sgn (Function.update x i false j) =
        ∏ j ∈ T.erase i, sgn (x j) := by
      rw [← Finset.mul_prod_erase T _ hi]
      simp only [Function.update_self, sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have hp_t : ∏ j ∈ T, sgn (Function.update x i true j) =
        -(∏ j ∈ T.erase i, sgn (x j)) := by
      rw [← Finset.mul_prod_erase T _ hi]
      simp only [Function.update_self, sgn, ↓reduceIte, neg_mul, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hd_f, hd_t, hp_f, hp_t]; ring
  have h0 : ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j) = 0 := by linarith
  rw [h0, zero_div]

private lemma coefR_deriv_not_mem {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (T : Finset (Fin n)) (hi : i ∉ T) :
    coefR (deriv f i) T = -fourier f (insert i T) := by
  unfold coefR avg OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [one_div_mul_eq_div]
  have hsum : 2 * ∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ insert i T, sgn (x j) =
      -(2 * ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j)) := by
    rw [sum_update_pair i]
    have hneg : -(2 * ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j)) =
        ∑ x : Fin n → Bool, (-2 * deriv f i x * ∏ j ∈ T, sgn (x j)) := by
      calc -(2 * ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j))
          = (-2 : ℝ) * ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j) := by ring
        _ = ∑ x : Fin n → Bool, (-2 : ℝ) * (deriv f i x * ∏ j ∈ T, sgn (x j)) :=
            Finset.mul_sum _ _ _
        _ = ∑ x : Fin n → Bool, (-2 * deriv f i x * ∏ j ∈ T, sgn (x j)) :=
            Finset.sum_congr rfl fun x _ => by ring
    rw [hneg]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp_f : ∏ j ∈ insert i T, sgn (Function.update x i false j) = ∏ j ∈ T, sgn (x j) := by
      rw [Finset.prod_insert hi]
      simp only [Function.update_self, sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
    have hp_t : ∏ j ∈ insert i T, sgn (Function.update x i true j) = -(∏ j ∈ T, sgn (x j)) := by
      rw [Finset.prod_insert hi]
      simp only [Function.update_self, sgn, ↓reduceIte, neg_mul, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
    rw [hp_f, hp_t]
    unfold deriv
    ring
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsum' : ∑ x : Fin n → Bool, deriv f i x * ∏ j ∈ T, sgn (x j) =
      -(∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ insert i T, sgn (x j)) := by linarith
  rw [hsum', neg_div]

private lemma deriv_ltf_indicator {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) (hwi : 0 < w i) (x : Fin n → Bool) :
    deriv f i x =
      if |θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (x j)| < w i then 1 else 0 := by
  set A := θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (x j)
  have hLf : θ + ∑ j : Fin n, w j * sgn (Function.update x i false j) = A + w i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, w j * sgn (Function.update x i false j) =
        ∑ j ∈ Finset.univ.erase i, w j * sgn (x j) :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; simp [A, sgn]; ring
  have hLt : θ + ∑ j : Fin n, w j * sgn (Function.update x i true j) = A - w i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, w j * sgn (Function.update x i true j) =
        ∑ j ∈ Finset.univ.erase i, w j * sgn (x j) :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; simp [A, sgn]; ring
  have hnf : A + w i ≠ 0 := hLf ▸ hneq (Function.update x i false)
  have hnt : A - w i ≠ 0 := hLt ▸ hneq (Function.update x i true)
  unfold deriv
  by_cases habs : |A| < w i
  · rw [if_pos habs]
    have ⟨h1, h2⟩ := abs_lt.mp habs
    have hff : f (Function.update x i false) = true := (hiff _).mpr (by linarith)
    have hft : f (Function.update x i true) = false :=
      Bool.eq_false_iff.mpr fun h => by have := (hiff _).mp h; linarith
    rw [hff, hft]; simp [sgn]
  · rw [if_neg habs]
    have hge : w i ≤ |A| := not_lt.mp habs
    rcases le_or_gt 0 A with hA | hA
    · rw [abs_of_nonneg hA] at hge
      have hgt : w i < A := lt_of_le_of_ne hge (fun h => hnt (by linarith))
      have hff : f (Function.update x i false) = true := (hiff _).mpr (by linarith)
      have hft : f (Function.update x i true) = true := (hiff _).mpr (by linarith)
      rw [hff, hft]; norm_num
    · rw [abs_of_neg hA] at hge
      have hlt : A < -w i := lt_of_le_of_ne (by linarith) (fun h => hnf (by linarith))
      have hff : f (Function.update x i false) = false :=
        Bool.eq_false_iff.mpr fun h => by have := (hiff _).mp h; linarith
      have hft : f (Function.update x i true) = false :=
        Bool.eq_false_iff.mpr fun h => by have := (hiff _).mp h; linarith
      rw [hff, hft]; norm_num

private lemma fourier_zero_of_weight_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) (hwi : w i = 0) (S : Finset (Fin n)) (hi : i ∈ S) :
    fourier f S = 0 := by
  have hindep : ∀ x : Fin n → Bool,
      f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    have hsum : θ + ∑ j : Fin n, w j * sgn (Function.update x i true j) =
        θ + ∑ j : Fin n, w j * sgn (Function.update x i false j) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hwi]
      · simp [hj]
    apply Bool.eq_iff_iff.mpr
    rw [hiff, hiff, hsum]
  have hd0 : ∀ x, deriv f i x = 0 := fun x => by unfold deriv; rw [hindep x]; ring
  have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
  have h1 := coefR_deriv_not_mem f i (S.erase i) (Finset.notMem_erase i S)
  rw [← hS] at h1
  have h2 : coefR (deriv f i) (S.erase i) = 0 := by
    unfold coefR avg
    simp [hd0]
  linarith

private def flip {n : ℕ} (x : Fin n → Bool) (A : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ A then !x j else x j

private noncomputable def noiseOp {n : ℕ} (P : Finset (Fin n)) (ρ : ℝ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
    ((∑ A ∈ K.powerset, g (flip x A)) / (2 : ℝ) ^ K.card)

private lemma prod_powerset_add {α : Type*} [DecidableEq α] (S : Finset α) (a b : α → ℝ) :
    ∑ K ∈ S.powerset, (∏ j ∈ S \ K, a j) * (∏ j ∈ K, b j) = ∏ j ∈ S, (a j + b j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ K ∈ s.powerset, (∏ j ∈ insert x s \ K, a j) * ∏ j ∈ K, b j =
          a x * ∑ K ∈ s.powerset, (∏ j ∈ s \ K, a j) * ∏ j ∈ K, b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK => ?_
        have hxK : x ∉ K := fun h => hx (Finset.mem_powerset.mp hK h)
        have hdiff : insert x s \ K = insert x (s \ K) := Finset.insert_sdiff_of_notMem s hxK
        have hxs : x ∉ s \ K := fun h => hx (Finset.mem_sdiff.mp h).1
        rw [hdiff, Finset.prod_insert hxs]; ring
      have h2 : ∑ K ∈ s.powerset.image (insert x), (∏ j ∈ insert x s \ K, a j) * ∏ j ∈ K, b j =
          b x * ∑ K ∈ s.powerset, (∏ j ∈ s \ K, a j) * ∏ j ∈ K, b j := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun K hK => ?_
          have hxK : x ∉ K := fun h => hx (Finset.mem_powerset.mp hK h)
          have hdiff : insert x s \ insert x K = s \ K := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hj, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hj, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hj, hnot⟩
              refine ⟨Or.inr hj, ?_⟩
              rintro (rfl | h)
              · exact hx hj
              · exact hnot h
          rw [hdiff, Finset.prod_insert hxK]; ring
        · intro K1 hK1 K2 hK2 heq
          have hx1 : x ∉ K1 := fun h => hx (Finset.mem_powerset.mp hK1 h)
          have hx2 : x ∉ K2 := fun h => hx (Finset.mem_powerset.mp hK2 h)
          have h := congrArg (fun T => T.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro K hK1 hK2
      obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK2
      exact hx (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self x K'))

private lemma noiseOp_char {n : ℕ} (P T : Finset (Fin n)) (ρ : ℝ) (x : Fin n → Bool) :
    noiseOp P ρ (fun y => ∏ j ∈ T, sgn (y j)) x = ρ ^ (P ∩ T).card * ∏ j ∈ T, sgn (x j) := by
  unfold noiseOp
  have hinner : ∀ K ∈ P.powerset,
      (∑ A ∈ K.powerset, ∏ j ∈ T, sgn (flip x A j)) / (2 : ℝ) ^ K.card =
        if Disjoint K T then ∏ j ∈ T, sgn (x j) else 0 := by
    intro K _
    have hflip : ∀ A ∈ K.powerset,
        ∏ j ∈ T, sgn (flip x A j) =
          (∏ j ∈ T, sgn (x j)) * ∏ j ∈ A, (if j ∈ T then (-1 : ℝ) else 1) := by
      intro A _
      have h1 : ∏ j ∈ A, (if j ∈ T then (-1 : ℝ) else 1) =
          ∏ j ∈ T, (if j ∈ A then (-1 : ℝ) else 1) := by
        rw [← Finset.prod_filter, ← Finset.prod_filter]
        congr 1; ext j; simp [and_comm]
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A
      · simp only [flip, hj, ↓reduceIte]; cases x j <;> simp [sgn]
      · simp only [flip, hj, ↓reduceIte, mul_one]
    have hsumA : ∑ A ∈ K.powerset, ∏ j ∈ T, sgn (flip x A j) =
        (∏ j ∈ T, sgn (x j)) * ∑ A ∈ K.powerset, ∏ j ∈ A, (if j ∈ T then (-1 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hflip
    have hprodA : ∑ A ∈ K.powerset, ∏ j ∈ A, (if j ∈ T then (-1 : ℝ) else 1) =
        ∏ j ∈ K, (1 + if j ∈ T then (-1 : ℝ) else 1) := by
      simpa [Finset.prod_const_one, one_mul] using
        prod_powerset_add K (fun _ => (1 : ℝ)) (fun j => if j ∈ T then (-1 : ℝ) else 1)
    rw [hsumA, hprodA]
    by_cases hdisj : Disjoint K T
    · rw [if_pos hdisj]
      have h2 : ∏ j ∈ K, (1 + if j ∈ T then (-1 : ℝ) else 1) = (2 : ℝ) ^ K.card := by
        have ht : ∀ j ∈ K, 1 + (if j ∈ T then (-1 : ℝ) else 1) = 2 := fun j hj => by
          have hnot : j ∉ T := Finset.disjoint_left.mp hdisj hj
          simp [hnot]; norm_num
        rw [Finset.prod_congr rfl ht, Finset.prod_const]
      rw [h2]
      have h2k : (2 : ℝ) ^ K.card ≠ 0 := by positivity
      field_simp [h2k]
    · rw [if_neg hdisj]
      have hex : ∃ j ∈ K, j ∈ T := by
        by_contra hall
        push Not at hall
        exact hdisj (Finset.disjoint_left.mpr hall)
      obtain ⟨j, hjK, hjT⟩ := hex
      have h0 : ∏ i ∈ K, (1 + if i ∈ T then (-1 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero hjK (by simp [hjT])
      rw [h0, mul_zero, zero_div]
  have h1 : ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
        ((∑ A ∈ K.powerset, ∏ j ∈ T, sgn (flip x A j)) / (2 : ℝ) ^ K.card) =
      ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
        (if Disjoint K T then ∏ j ∈ T, sgn (x j) else 0) :=
    Finset.sum_congr rfl fun K hK => by rw [hinner K hK]
  rw [h1]
  have hfilt : ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
        (if Disjoint K T then ∏ j ∈ T, sgn (x j) else 0) =
      (∑ K ∈ (P \ T).powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card) *
        ∏ j ∈ T, sgn (x j) := by
    rw [Finset.sum_mul]
    have hsplit : ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
          (if Disjoint K T then ∏ j ∈ T, sgn (x j) else 0) =
        ∑ K ∈ P.powerset.filter (fun K => Disjoint K T),
          ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card * ∏ j ∈ T, sgn (x j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun K _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    ext K
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hfilt]
  congr 1
  have hcardP : P.card = (P ∩ T).card + (P \ T).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have hsum_sdiff : ∑ K ∈ (P \ T).powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card =
      ρ ^ (P ∩ T).card *
        ∑ K ∈ (P \ T).powerset, ρ ^ ((P \ T).card - K.card) * (1 - ρ) ^ K.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hKle : K.card ≤ (P \ T).card := Finset.card_le_card (Finset.mem_powerset.mp hK)
    have hexp : P.card - K.card = (P ∩ T).card + ((P \ T).card - K.card) := by omega
    rw [hexp, pow_add]; ring
  rw [hsum_sdiff]
  have hones : ∑ K ∈ (P \ T).powerset, ρ ^ ((P \ T).card - K.card) * (1 - ρ) ^ K.card = 1 := by
    have h := prod_powerset_add (P \ T) (fun _ => ρ) (fun _ => 1 - ρ)
    have h2 : ∑ K ∈ (P \ T).powerset, (∏ _j ∈ (P \ T) \ K, ρ) * ∏ _j ∈ K, (1 - ρ) =
        ∑ K ∈ (P \ T).powerset, ρ ^ ((P \ T).card - K.card) * (1 - ρ) ^ K.card := by
      refine Finset.sum_congr rfl fun K hK => ?_
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hK)]
    rw [← h2, h]
    exact Finset.prod_eq_one fun _ _ => by ring
  rw [hones, mul_one]

private lemma avg_mul_noiseOp {n : ℕ} (P : Finset (Fin n)) (ρ : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g x * noiseOp P ρ g x) =
      ∑ T : Finset (Fin n), ρ ^ (P ∩ T).card * coefR g T ^ 2 := by
  have hlin : ∀ x : Fin n → Bool,
      noiseOp P ρ g x =
        ∑ T : Finset (Fin n), coefR g T * (ρ ^ (P ∩ T).card * ∏ j ∈ T, sgn (x j)) := by
    intro x
    unfold noiseOp
    have hg : ∀ K ∈ P.powerset, ∀ A ∈ K.powerset,
        g (flip x A) = ∑ T : Finset (Fin n), coefR g T * ∏ j ∈ T, sgn (flip x A j) :=
      fun _ _ _ _ => fourier_inversion g (flip x _)
    have hstep : ∀ K ∈ P.powerset,
        (∑ A ∈ K.powerset, g (flip x A)) / (2 : ℝ) ^ K.card =
        ∑ T : Finset (Fin n), coefR g T *
          ((∑ A ∈ K.powerset, ∏ j ∈ T, sgn (flip x A j)) / (2 : ℝ) ^ K.card) := by
      intro K hK
      rw [Finset.sum_congr rfl (hg K hK), Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    calc ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
            ((∑ A ∈ K.powerset, g (flip x A)) / (2 : ℝ) ^ K.card)
        = ∑ K ∈ P.powerset, ∑ T : Finset (Fin n),
            coefR g T * (ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card *
              ((∑ A ∈ K.powerset, ∏ j ∈ T, sgn (flip x A j)) / (2 : ℝ) ^ K.card)) := by
          refine Finset.sum_congr rfl fun K hK => ?_
          rw [hstep K hK, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin n), coefR g T *
            noiseOp P ρ (fun y => ∏ j ∈ T, sgn (y j)) x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]; rfl
      _ = ∑ T : Finset (Fin n), coefR g T * (ρ ^ (P ∩ T).card * ∏ j ∈ T, sgn (x j)) :=
          Finset.sum_congr rfl fun T _ => by rw [noiseOp_char]
  unfold avg
  have hsum : ∑ x : Fin n → Bool, g x * noiseOp P ρ g x =
      ∑ T : Finset (Fin n), (coefR g T * ρ ^ (P ∩ T).card) *
        ∑ x : Fin n → Bool, g x * ∏ j ∈ T, sgn (x j) := by
    calc ∑ x : Fin n → Bool, g x * noiseOp P ρ g x
        = ∑ x : Fin n → Bool, ∑ T : Finset (Fin n),
            (coefR g T * ρ ^ (P ∩ T).card) * (g x * ∏ j ∈ T, sgn (x j)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hlin x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin n), (coefR g T * ρ ^ (P ∩ T).card) *
            ∑ x : Fin n → Bool, g x * ∏ j ∈ T, sgn (x j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold coefR avg
  ring

/-! ### Part 4: 1-Chain Sperner Littlewood–Offord noise stability -/

private lemma succ_mul_choose_eq : ∀ n r : ℕ,
    (n + 1) * Nat.choose n r = Nat.choose (n + 1) (r + 1) * (r + 1) := by
  intro n
  induction n with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 1 + 1)]
  | succ n ih =>
    intro r
    cases r with
    | zero => simp [Nat.choose_one_right]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      rw [Nat.choose_succ_succ (n + 1) (r + 1), Nat.choose_succ_succ n r]
      have h3 : Nat.choose (n + 1) (r + 1) = Nat.choose n r + Nat.choose n (r + 1) :=
        Nat.choose_succ_succ n r
      nlinarith

private lemma choose_even_sq_le (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep1 : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
        (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have hnat : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
        succ_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        have heq : 2 * k + 1 - k = k + 1 := by omega
        rw [heq] at h; exact h
      rw [hsym] at hnat
      have hr : ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) =
          (Nat.choose (2 * k + 1) k : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith
    have hstep2 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      have hnat : (2 * k + 2) * Nat.choose (2 * k + 1) k =
          Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
        succ_mul_choose_eq (2 * k + 1) k
      have hnat' : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
          (2 * Nat.choose (2 * k + 1) k) * (k + 1) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this]; linarith
      have heq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hnat'
      exact_mod_cast heq
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
      rw [hstep2]
      have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this, pow_add]; ring
      rw [hpow]
      have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      have h1 : (Nat.choose (2 * k + 1) k : ℝ) =
          (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hk1]; linarith
      rw [h1]; field_simp [h2k, hk1, hk2]; ring
    rw [hrec, mul_pow]
    have hsq_nn : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left ih hsq_nn
    have hsimp : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) =
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by
      have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h2k1]
    have hfinal : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma choose_middle_div_pow_le_inv_sqrt (m : ℕ) :
    (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hsq : ((Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      rw [h2k, hdiv]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_even_sq_le k
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      have hstep2 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
        have hnat : (2 * k + 2) * Nat.choose (2 * k + 1) k =
            Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
          succ_mul_choose_eq (2 * k + 1) k
        have hnat' : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
            (2 * Nat.choose (2 * k + 1) k) * (k + 1) := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this]; linarith
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hnat'
      have heq : (Nat.choose (2 * k + 1) k : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [hstep2]
        have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
          have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hpow]
        have h2p : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
        field_simp [h2p]
      rw [heq]
      have hle := choose_even_sq_le (k + 1)
      have hmono : 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact le_trans hle hmono
  have hnn : 0 ≤ (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m := by positivity
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  exact hsqrt

private lemma sperner_ltf_slice {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hw_anti : Antitone w)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) (hwi : 0 < w i) (x : Fin n → Bool)
    (K : Finset (Fin n)) (hK : ∀ j ∈ K, j < i) :
    (∑ A ∈ K.powerset, deriv f i (flip x A)) / (2 : ℝ) ^ K.card ≤
      1 / Real.sqrt ((K.card : ℝ) + 1) := by
  let B : Finset (Fin n) → Finset {j : Fin n // j ∈ K} := fun A =>
    Finset.univ.filter (fun j : {j : Fin n // j ∈ K} => flip x A j.val = false)
  let hits : Finset (Finset (Fin n)) :=
    K.powerset.filter (fun A => deriv f i (flip x A) = 1)
  let 𝒜 : Finset (Finset {j : Fin n // j ∈ K}) := hits.image B
  have hB_inj : Set.InjOn B (hits : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hK₁ : A₁ ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hK₂ : A₂ ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    ext j
    by_cases hjK : j ∈ K
    · have hmem : (⟨j, hjK⟩ : {j : Fin n // j ∈ K}) ∈ B A₁ ↔ ⟨j, hjK⟩ ∈ B A₂ := by rw [heq]
      have hmem' : (flip x A₁ j = false) ↔ (flip x A₂ j = false) := by simpa [B] using hmem
      by_cases h1 : j ∈ A₁ <;> by_cases h2 : j ∈ A₂ <;> cases hxj : x j <;> simp_all [flip]
    · exact ⟨fun h => absurd (hK₁ h) hjK, fun h => absurd (hK₂ h) hjK⟩
  have hsum_hits : ∑ A ∈ K.powerset, deriv f i (flip x A) = (𝒜.card : ℝ) := by
    have hcard : 𝒜.card = hits.card := Finset.card_image_of_injOn hB_inj
    rw [hcard]
    have hterm : ∀ A ∈ K.powerset, deriv f i (flip x A) = if A ∈ hits then (1 : ℝ) else 0 := by
      intro A hA
      have hd := deriv_ltf_indicator f w θ hneq hiff i hwi (flip x A)
      by_cases habs : |θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A j)| < w i
      · rw [if_pos habs] at hd
        have hmem : A ∈ hits := Finset.mem_filter.mpr ⟨hA, hd⟩
        rw [if_pos hmem, hd]
      · rw [if_neg habs] at hd
        have hnot : A ∉ hits := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        rw [if_neg hnot, hd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt_eq : K.powerset.filter (fun A => A ∈ hits) = hits := by
      ext A
      simp only [Finset.mem_filter, hits, and_iff_right_iff_imp]
      exact fun h => h.1
    rw [hfilt_eq]
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset {j : Fin n // j ∈ K})) := by
    intro b₁ hb₁ b₂ hb₂ hne hsub
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hK₁ : A₁ ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hK₂ : A₂ ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    have hd₁ : deriv f i (flip x A₁) = 1 := (Finset.mem_filter.mp hA₁).2
    have hd₂ : deriv f i (flip x A₂) = 1 := (Finset.mem_filter.mp hA₂).2
    have habs₁ : |θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₁ j)| < w i := by
      have h := deriv_ltf_indicator f w θ hneq hiff i hwi (flip x A₁)
      rw [hd₁] at h
      by_contra hnot
      rw [if_neg hnot] at h; norm_num at h
    have habs₂ : |θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₂ j)| < w i := by
      have h := deriv_ltf_indicator f w θ hneq hiff i hwi (flip x A₂)
      rw [hd₂] at h
      by_contra hnot
      rw [if_neg hnot] at h; norm_num at h
    have hssub : B A₁ ⊂ B A₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨j₀, hj₀2, hj₀1⟩ := Finset.exists_of_ssubset hssub
    have hdiff_term : ∀ j ∈ Finset.univ.erase i,
        0 ≤ w j * sgn (flip x A₂ j) - w j * sgn (flip x A₁ j) := by
      intro j _
      by_cases hjK : j ∈ K
      · have hwj : w i ≤ w j := hw_anti (le_of_lt (hK j hjK))
        by_cases h1 : (⟨j, hjK⟩ : {j : Fin n // j ∈ K}) ∈ B A₁
        · have h2 : (⟨j, hjK⟩ : {j : Fin n // j ∈ K}) ∈ B A₂ := hsub h1
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1, h2]; norm_num
        · by_cases h2 : (⟨j, hjK⟩ : {j : Fin n // j ∈ K}) ∈ B A₂
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have ht1 : flip x A₁ j = true := Bool.eq_true_of_not_eq_false h1
            rw [ht1, h2]; simp [sgn]; linarith
          · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have ht1 : flip x A₁ j = true := Bool.eq_true_of_not_eq_false h1
            have ht2 : flip x A₂ j = true := Bool.eq_true_of_not_eq_false h2
            rw [ht1, ht2]; norm_num
      · have hnot1 : j ∉ A₁ := fun h => hjK (hK₁ h)
        have hnot2 : j ∉ A₂ := fun h => hjK (hK₂ h)
        simp [flip, hnot1, hnot2]
    have hj₀_mem : j₀.val ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨ne_of_lt (hK j₀.val j₀.property), Finset.mem_univ _⟩
    have hj₀_val : w j₀.val * sgn (flip x A₂ j₀.val) - w j₀.val * sgn (flip x A₁ j₀.val) =
        2 * w j₀.val := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀1 hj₀2
      have ht1 : flip x A₁ j₀.val = true := Bool.eq_true_of_not_eq_false hj₀1
      rw [ht1, hj₀2]; simp [sgn]; ring
    have hj₀_ge : 2 * w i ≤ w j₀.val * sgn (flip x A₂ j₀.val) - w j₀.val * sgn (flip x A₁ j₀.val) := by
      rw [hj₀_val]
      have hwj₀ : w i ≤ w j₀.val := hw_anti (le_of_lt (hK j₀.val j₀.property))
      linarith
    have hsum_ge : 2 * w i ≤
        (θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₂ j)) -
        (θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₁ j)) := by
      have hsub_eq : (θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₂ j)) -
          (θ + ∑ j ∈ Finset.univ.erase i, w j * sgn (flip x A₁ j)) =
          ∑ j ∈ Finset.univ.erase i, (w j * sgn (flip x A₂ j) - w j * sgn (flip x A₁ j)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub_eq]
      exact le_trans hj₀_ge (Finset.single_le_sum hdiff_term hj₀_mem)
    have ⟨_, _⟩ := abs_lt.mp habs₁
    have ⟨_, _⟩ := abs_lt.mp habs₂
    linarith
  have hsperner := hanti.sperner
  have hcard_sub : Fintype.card {j : Fin n // j ∈ K} = K.card := Fintype.card_coe K
  rw [hcard_sub] at hsperner
  rw [hsum_hits]
  have hle : (𝒜.card : ℝ) / (2 : ℝ) ^ K.card ≤ (K.card.choose (K.card / 2) : ℝ) / (2 : ℝ) ^ K.card :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsperner) (by positivity)
  exact le_trans hle (choose_middle_div_pow_le_inv_sqrt K.card)

private lemma binomial_inv_succ_le {n : ℕ} (P : Finset (Fin n)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ K ∈ P.powerset, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card / ((K.card : ℝ) + 1) ≤
      1 / ((1 - ρ) * ((P.card : ℝ) + 1)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hP1 : 0 < (P.card : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (mul_pos h1ρ hP1)]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (P.card + 1))
    (g := fun K : Finset (Fin n) => K.card)
    (fun K hK => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hK))))]
  have hgrp : ∀ r ∈ Finset.range (P.card + 1),
      ∑ K ∈ P.powerset.filter (fun K => K.card = r),
        ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card / ((K.card : ℝ) + 1) =
      (P.card.choose r : ℝ) * ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1) := by
    intro r _
    have hfilt : P.powerset.filter (fun K => K.card = r) = P.powersetCard r := by
      ext K; simp [Finset.mem_powersetCard]
    rw [hfilt]
    calc ∑ K ∈ P.powersetCard r, ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card / ((K.card : ℝ) + 1)
        = ∑ _K ∈ P.powersetCard r, (ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1)) :=
          Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_powersetCard.mp hK).2]
      _ = ((P.powersetCard r).card : ℝ) * (ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (P.card.choose r : ℝ) * ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1) := by
          rw [Finset.card_powersetCard]; ring
  rw [Finset.sum_congr rfl hgrp, Finset.sum_mul]
  have hterm : ∀ r ∈ Finset.range (P.card + 1),
      (P.card.choose r : ℝ) * ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1) *
        ((1 - ρ) * ((P.card : ℝ) + 1)) =
      ((P.card + 1).choose (r + 1) : ℝ) * (1 - ρ) ^ (r + 1) * ρ ^ (P.card + 1 - (r + 1)) := by
    intro r _
    have hnat := succ_mul_choose_eq P.card r
    have hcast : ((P.card : ℝ) + 1) * (P.card.choose r : ℝ) =
        ((P.card + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) := by
      exact_mod_cast hnat
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hsub : P.card + 1 - (r + 1) = P.card - r := Nat.succ_sub_succ P.card r
    rw [hsub, pow_succ]
    calc (P.card.choose r : ℝ) * ρ ^ (P.card - r) * (1 - ρ) ^ r / ((r : ℝ) + 1) *
            ((1 - ρ) * ((P.card : ℝ) + 1))
        = (((P.card : ℝ) + 1) * (P.card.choose r : ℝ)) / ((r : ℝ) + 1) *
            ((1 - ρ) ^ r * (1 - ρ) * ρ ^ (P.card - r)) := by ring
      _ = ((P.card + 1).choose (r + 1) : ℝ) * ((1 - ρ) ^ r * (1 - ρ)) * ρ ^ (P.card - r) := by
          rw [hcast, mul_div_cancel_right₀ _ hr1]; ring
  rw [Finset.sum_congr rfl hterm]
  have hbinom := add_pow (1 - ρ) ρ (P.card + 1)
  have hadd1 : (1 - ρ + ρ) ^ (P.card + 1) = 1 := by ring_nf
  rw [hadd1, Finset.sum_range_succ'] at hbinom
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one] at hbinom
  have hreorder : ∑ r ∈ Finset.range (P.card + 1),
        ((P.card + 1).choose (r + 1) : ℝ) * (1 - ρ) ^ (r + 1) * ρ ^ (P.card + 1 - (r + 1)) =
      ∑ r ∈ Finset.range (P.card + 1),
        (1 - ρ) ^ (r + 1) * ρ ^ (P.card + 1 - (r + 1)) * ((P.card + 1).choose (r + 1) : ℝ) :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hreorder]
  have hρpow : 0 ≤ ρ ^ (P.card + 1) := pow_nonneg hρ0 _
  linarith

private lemma ltf_noise_stab {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
      ρ ^ ((Finset.univ.filter (fun j : Fin n => j < i)) ∩ T).card * fourier f (insert i T) ^ 2 ≤
    (1 / Real.sqrt ((1 - ρ) * ((i.val : ℝ) + 1))) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 := by
  set P := Finset.univ.filter (fun j : Fin n => j < i)
  have hP_card : P.card = i.val := by
    have hbij : P.card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm
        exact ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rcases (hw_nn i).eq_or_lt with hwi0 | hwi_pos
  · have hLHS0 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
        ρ ^ (P ∩ T).card * fourier f (insert i T) ^ 2 = 0 :=
      Finset.sum_eq_zero fun T _ => by
        rw [fourier_zero_of_weight_zero f w θ hiff i hwi0.symm (insert i T) (Finset.mem_insert_self i T)]
        simp
    have hRHS_nn : 0 ≤ (1 / Real.sqrt ((1 - ρ) * ((i.val : ℝ) + 1))) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · have hLHS_eq : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
        ρ ^ (P ∩ T).card * fourier f (insert i T) ^ 2 =
        avg (fun x => deriv f i x * noiseOp P ρ (deriv f i) x) := by
      rw [avg_mul_noiseOp P ρ (deriv f i)]
      have hsplit : ∑ T : Finset (Fin n), ρ ^ (P ∩ T).card * coefR (deriv f i) T ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
            ρ ^ (P ∩ T).card * coefR (deriv f i) T ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT => ?_
        have hiT : i ∈ T := by
          by_contra hnot; exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        rw [coefR_deriv_mem f i T hiT]; simp
      rw [hsplit]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [coefR_deriv_not_mem f i T (Finset.mem_filter.mp hT).2, neg_sq]
    have hI_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 =
        avg (deriv f i) := by
      have hpar := parsevalR (deriv f i)
      have hsq : (fun x => deriv f i x ^ 2) = deriv f i := by
        funext x
        rw [deriv_ltf_indicator f w θ hneq hiff i hwi_pos x]
        split_ifs <;> norm_num
      rw [hsq] at hpar
      rw [← hpar]
      have hsplit : ∑ T : Finset (Fin n), coefR (deriv f i) T ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
            fourier f (insert i T) ^ 2 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin n) => i ∉ T) Finset.univ)]
        · refine Finset.sum_congr rfl fun T hT => ?_
          rw [coefR_deriv_not_mem f i T (Finset.mem_filter.mp hT).2, neg_sq]
        · intro T _ hT
          have hiT : i ∈ T := by
            by_contra hnot; exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          rw [coefR_deriv_mem f i T hiT]; simp
      rw [hsplit]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩
      · intro S1 hS1 S2 hS2 heq
        have h1 := Finset.insert_erase (Finset.mem_filter.mp hS1).2
        have h2 := Finset.insert_erase (Finset.mem_filter.mp hS2).2
        rw [← h1, ← h2, heq]
      · intro T hT
        have hiT : i ∉ T := (Finset.mem_filter.mp hT).2
        exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
      · intro S hS
        rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
    have hpt : ∀ x : Fin n → Bool,
        noiseOp P ρ (deriv f i) x ≤ 1 / Real.sqrt ((1 - ρ) * ((i.val : ℝ) + 1)) := by
      intro x
      let p : Finset (Fin n) → ℝ := fun K => ρ ^ (P.card - K.card) * (1 - ρ) ^ K.card
      have hp_nn : ∀ K, 0 ≤ p K := fun K => mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)
      have hp_sum : ∑ K ∈ P.powerset, p K = 1 := by
        have h := prod_powerset_add P (fun _ => ρ) (fun _ => 1 - ρ)
        have h2 : ∑ K ∈ P.powerset, (∏ _j ∈ P \ K, ρ) * ∏ _j ∈ K, (1 - ρ) =
            ∑ K ∈ P.powerset, p K := by
          refine Finset.sum_congr rfl fun K hK => ?_
          rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hK)]
        rw [← h2, h]
        exact Finset.prod_eq_one fun _ _ => by ring
      have h1 : noiseOp P ρ (deriv f i) x ≤
          ∑ K ∈ P.powerset, p K * (1 / Real.sqrt ((K.card : ℝ) + 1)) := by
        unfold noiseOp
        refine Finset.sum_le_sum fun K hK => ?_
        have hKlt : ∀ j ∈ K, j < i := fun j hj =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hK hj)).2
        exact mul_le_mul_of_nonneg_left
          (sperner_ltf_slice f w θ hw_anti hneq hiff i hwi_pos x K hKlt) (hp_nn K)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P.powerset
        (fun K => Real.sqrt (p K))
        (fun K => Real.sqrt (p K) / Real.sqrt ((K.card : ℝ) + 1))
      have hcs_lhs : ∑ K ∈ P.powerset, Real.sqrt (p K) * (Real.sqrt (p K) / Real.sqrt ((K.card : ℝ) + 1)) =
          ∑ K ∈ P.powerset, p K * (1 / Real.sqrt ((K.card : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [← mul_div_assoc, Real.mul_self_sqrt (hp_nn K), mul_one_div]
      have hcs_r1 : ∑ K ∈ P.powerset, Real.sqrt (p K) ^ 2 = 1 := by
        rw [← hp_sum]
        exact Finset.sum_congr rfl fun K _ => Real.sq_sqrt (hp_nn K)
      have hcs_r2 : ∑ K ∈ P.powerset, (Real.sqrt (p K) / Real.sqrt ((K.card : ℝ) + 1)) ^ 2 =
          ∑ K ∈ P.powerset, p K / ((K.card : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [div_pow, Real.sq_sqrt (hp_nn K), Real.sq_sqrt (by positivity)]
      rw [hcs_lhs, hcs_r1, hcs_r2, one_mul] at hcs
      have hbin := binomial_inv_succ_le P hρ0 hρ1
      have hsq_le : (∑ K ∈ P.powerset, p K * (1 / Real.sqrt ((K.card : ℝ) + 1))) ^ 2 ≤
          1 / ((1 - ρ) * ((i.val : ℝ) + 1)) := by
        have hle := le_trans hcs hbin
        rwa [hP_card] at hle
      have hsum_nn : 0 ≤ ∑ K ∈ P.powerset, p K * (1 / Real.sqrt ((K.card : ℝ) + 1)) :=
        Finset.sum_nonneg fun K _ => mul_nonneg (hp_nn K) (by positivity)
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hsum_nn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
      exact le_trans h1 hsqrt
    have hd_nn : ∀ x, 0 ≤ deriv f i x := fun x => by
      rw [deriv_ltf_indicator f w θ hneq hiff i hwi_pos x]; split_ifs <;> norm_num
    rw [hLHS_eq, hI_eq, ← avg_const_mul]
    refine avg_mono _ _ fun x => ?_
    have hmul := mul_le_mul_of_nonneg_left (hpt x) (hd_nn x)
    linarith

/-! ### Part 5: Degree tail and zero-integral step-2 dyadic shell bound -/

private lemma one_sub_inv_pow_ge_inv_exp (m d : ℕ) (hm : 1 ≤ m) (hd : d ≤ m - 1) :
    Real.exp (-1) ≤ (1 - 1 / (m : ℝ)) ^ d := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hd0 : d = 0 := by omega
    subst hd0
    rw [pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hbase_le1 : 1 - 1 / (m : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    have hpow_mono : (1 - 1 / (m : ℝ)) ^ (m - 1) ≤ (1 - 1 / (m : ℝ)) ^ d :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hd
    have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      exact_mod_cast this
    have hinv : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hm0, hm1]
      ring
    have hexp1 : (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ Real.exp 1 := by
      have h1 : 1 + 1 / ((m - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m - 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((m - 1 : ℕ) : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity) h1 (m - 1)
      rw [← Real.exp_nat_mul] at h2
      have h3 : ((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) = 1 := by
        field_simp [hm1_pos.ne']
      rwa [h3] at h2
    have hge : Real.exp (-1) ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      have hpos_pow : 0 < (1 - 1 / (m : ℝ)) ^ (m - 1) := pow_pos hbase_pos _
      rw [mul_comm, ← div_le_iff₀ hpos_pow, one_div, ← inv_pow, hinv]
      exact hexp1
    exact le_trans hge hpow_mono

private lemma ltf_degree_tail {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) {m : ℕ} (hm : 1 ≤ m) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ m), fourier f S ^ 2 ≤
      Real.exp 1 * Real.sqrt ((m : ℝ) / ((i.val : ℝ) + 1)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 := by
  let ρ : ℝ := 1 - 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast hm
    linarith
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hstab := ltf_noise_stab f w θ hw_nn hw_anti hneq hiff i hρ0 hρ1
  set P := Finset.univ.filter (fun j : Fin n => j < i)
  have h1 : Real.exp (-1) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ m), fourier f S ^ 2 ≤
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
        ρ ^ (P ∩ T).card * fourier f (insert i T) ^ 2 := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ m),
          Real.exp (-1) * fourier f S ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T ∧ T.card ≤ m - 1),
          Real.exp (-1) * fourier f (insert i T) ^ 2 := by
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hiS, hcard⟩ := (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S, ?_⟩
        rw [Finset.card_erase_of_mem hiS]; omega
      · intro S1 hS1 S2 hS2 heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS1).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hS2).2.1, heq]
      · intro T hT
        obtain ⟨hiT, hcard⟩ := (Finset.mem_filter.mp hT).2
        refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T, ?_⟩,
          Finset.erase_insert hiT⟩
        rw [Finset.card_insert_of_notMem hiT]; omega
      · intro S hS
        rw [Finset.insert_erase (Finset.mem_filter.mp hS).2.1]
    rw [hbij]
    calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T ∧ T.card ≤ m - 1),
            Real.exp (-1) * fourier f (insert i T) ^ 2
        ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T ∧ T.card ≤ m - 1),
            ρ ^ (P ∩ T).card * fourier f (insert i T) ^ 2 := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hcard : (P ∩ T).card ≤ m - 1 :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (Finset.mem_filter.mp hT).2.2
          exact mul_le_mul_of_nonneg_right (one_sub_inv_pow_ge_inv_exp m _ hm hcard) (sq_nonneg _)
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
            ρ ^ (P ∩ T).card * fourier f (insert i T) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ =>
            mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
          exact fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩
  have hle := le_trans h1 hstab
  have hsqrt_eq : 1 / Real.sqrt ((1 - ρ) * ((i.val : ℝ) + 1)) =
      Real.sqrt ((m : ℝ) / ((i.val : ℝ) + 1)) := by
    have h1ρ : (1 - ρ) * ((i.val : ℝ) + 1) = ((i.val : ℝ) + 1) / (m : ℝ) := by
      dsimp only [ρ]; ring
    rw [h1ρ, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsi : Real.sqrt ((i.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsm, hsi]
  rw [hsqrt_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
  have hcancel : Real.exp 1 * (Real.exp (-1) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ m), fourier f S ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ m), fourier f S ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hcancel] at hmul
  linarith

private lemma real_le_dyadic_step2 (x : ℝ) (M : ℕ) (hM : x < 4 + 2 * (M : ℝ)) :
    x ≤ 4 + 2 * ∑ r ∈ Finset.range M, if (4 + 2 * (r : ℝ) ≤ x) then (1 : ℝ) else 0 := by
  by_cases hx4 : x ≤ 4
  · have hnn : 0 ≤ ∑ r ∈ Finset.range M, if (4 + 2 * (r : ℝ) ≤ x) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  · push Not at hx4
    set k := Nat.floor ((x - 4) / 2)
    have hk_le : (k : ℝ) ≤ (x - 4) / 2 := Nat.floor_le (by linarith)
    have hk_gt : (x - 4) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt : k < M := by
      by_contra hge; push Not at hge
      have hge_r : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      linarith
    have hsub : Finset.range (k + 1) ⊆ Finset.range M := Finset.range_mono (Nat.succ_le_of_lt hk_lt)
    have hge_sum : ((k + 1 : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.range M, if (4 + 2 * (r : ℝ) ≤ x) then (1 : ℝ) else 0 := by
      calc ((k + 1 : ℕ) : ℝ)
          = ∑ _r ∈ Finset.range (k + 1), (1 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ = ∑ r ∈ Finset.range (k + 1), if (4 + 2 * (r : ℝ) ≤ x) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrle : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [if_pos (by linarith)]
        _ ≤ ∑ r ∈ Finset.range M, if (4 + 2 * (r : ℝ) ≤ x) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
    push_cast at hge_sum
    linarith

private lemma ltf_log_tail {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j))
    (i : Fin n) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
      fourier f S ^ 2 * max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) ≤
    (4 + Real.exp 1) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 := by
  set F := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)
  set N : ℕ := i.val + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbound_x : ∀ S ∈ F,
      max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ))) < 4 + 2 * (N : ℝ) := by
    intro S hS
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hS).2⟩
    have hSge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
    have hdiv_le : (N : ℝ) / (S.card : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le hSge1
    have hdiv_pos : 0 < (N : ℝ) / (S.card : ℝ) := by positivity
    have hlog_le : Real.logb 2 ((N : ℝ) / (S.card : ℝ)) ≤ (N : ℝ) := by
      have h1 : Real.logb 2 ((N : ℝ) / (S.card : ℝ)) ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hdiv_pos hdiv_le
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        have hnat : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact_mod_cast hnat
      have h3 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ N) :=
        Real.logb_le_logb_of_le one_lt_two hN_pos h2
      have h4 : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      linarith
    exact max_lt (by positivity) (by linarith)
  have hpt : ∀ S ∈ F,
      fourier f S ^ 2 * max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ))) ≤
      4 * fourier f S ^ 2 +
        2 * ∑ r ∈ Finset.range N,
          if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then
            fourier f S ^ 2 else 0 := by
    intro S hS
    have hd := real_le_dyadic_step2 _ N (hbound_x S hS)
    have hmul := mul_le_mul_of_nonneg_left hd (sq_nonneg (fourier f S))
    have heq : fourier f S ^ 2 *
        (4 + 2 * ∑ r ∈ Finset.range N,
          if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then (1 : ℝ) else 0) =
        4 * fourier f S ^ 2 +
        2 * ∑ r ∈ Finset.range N,
          if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then
            fourier f S ^ 2 else 0 := by
      have hsum : fourier f S ^ 2 * ∑ r ∈ Finset.range N,
            (if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then (1 : ℝ) else 0) =
          ∑ r ∈ Finset.range N,
            if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then
              fourier f S ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      linarith
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum
  have hshell : ∀ r ∈ Finset.range N,
      ∑ S ∈ F, (if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then
          fourier f S ^ 2 else 0) ≤
      (Real.exp 1 / (4 * (2 : ℝ) ^ r)) * ∑ S ∈ F, fourier f S ^ 2 := by
    intro r _
    set mr : ℕ := N / (16 * 4 ^ r)
    have hsub : ∀ S ∈ F,
        4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ))) → S.card ≤ mr := by
      intro S hS hle
      have hpos_rhs : 0 < 4 + 2 * (r : ℝ) := by positivity
      have hlog_ge : 4 + 2 * (r : ℝ) ≤ Real.logb 2 ((N : ℝ) / (S.card : ℝ)) := by
        rcases le_max_iff.mp hle with h0 | h1
        · linarith
        · exact h1
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hS).2⟩
      have hSpos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
      have hpow_eq : (4 + 2 * (r : ℝ)) = Real.logb 2 ((16 * 4 ^ r : ℕ) : ℝ) := by
        have h1 : ((16 * 4 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (4 + 2 * r) := by
          push_cast
          rw [pow_add, pow_mul]; norm_num
        rw [h1, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        push_cast; ring
      rw [hpow_eq] at hlog_ge
      have hdiv_ge : ((16 * 4 ^ r : ℕ) : ℝ) ≤ (N : ℝ) / (S.card : ℝ) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right hlog2] at hlog_ge
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ge
      have hmul_le : ((S.card * (16 * 4 ^ r) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h1 := (le_div_iff₀ hSpos_r).mp hdiv_ge
        push_cast at h1 ⊢
        linarith
      have hnat_le : S.card * (16 * 4 ^ r) ≤ N := by exact_mod_cast hmul_le
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hnat_le
    have hfilt_le : ∑ S ∈ F,
          (if (4 + 2 * (r : ℝ) ≤ max 0 (Real.logb 2 ((N : ℝ) / (S.card : ℝ)))) then
            fourier f S ^ 2 else 0) ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ mr),
          fourier f S ^ 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hS
      have hSF := (Finset.mem_filter.mp hS).1
      have hcond := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hSF).2, hsub S hSF hcond⟩
    rcases Nat.eq_zero_or_pos mr with hmr0 | hmr_pos
    · have hempty : Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ mr) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hiS, hle⟩
        have hpos := Finset.card_pos.mpr ⟨i, hiS⟩
        omega
      rw [hempty, Finset.sum_empty] at hfilt_le
      have hnn : 0 ≤ (Real.exp 1 / (4 * (2 : ℝ) ^ r)) * ∑ S ∈ F, fourier f S ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    · have htail := ltf_degree_tail f w θ hw_nn hw_anti hneq hiff i hmr_pos
      have hmr_le : (mr : ℝ) ≤ (N : ℝ) / ((16 * 4 ^ r : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : mr * (16 * 4 ^ r) ≤ N := Nat.div_mul_le_self N (16 * 4 ^ r)
        exact_mod_cast hnat
      have hfrac_le : (mr : ℝ) / (N : ℝ) ≤ 1 / (4 * (2 : ℝ) ^ r) ^ 2 := by
        have h1 : (mr : ℝ) / (N : ℝ) ≤ 1 / ((16 * 4 ^ r : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hN_pos (by positivity)]
          have h2 := (le_div_iff₀ (by positivity)).mp hmr_le
          linarith
        have h2 : ((16 * 4 ^ r : ℕ) : ℝ) = (4 * (2 : ℝ) ^ r) ^ 2 := by
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        rwa [h2] at h1
      have hsqrt_le : Real.sqrt ((mr : ℝ) / ((i.val : ℝ) + 1)) ≤ 1 / (4 * (2 : ℝ) ^ r) := by
        have hN_cast : ((i.val : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
        rw [hN_cast]
        have hsq := Real.sqrt_le_sqrt hfrac_le
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at hsq
        exact hsq
      have hI_nn : 0 ≤ ∑ S ∈ F, fourier f S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul : Real.exp 1 * Real.sqrt ((mr : ℝ) / ((i.val : ℝ) + 1)) * ∑ S ∈ F, fourier f S ^ 2 ≤
          (Real.exp 1 / (4 * (2 : ℝ) ^ r)) * ∑ S ∈ F, fourier f S ^ 2 := by
        have h1 : Real.exp 1 * Real.sqrt ((mr : ℝ) / ((i.val : ℝ) + 1)) ≤
            Real.exp 1 / (4 * (2 : ℝ) ^ r) := by
          calc Real.exp 1 * Real.sqrt ((mr : ℝ) / ((i.val : ℝ) + 1))
              ≤ Real.exp 1 * (1 / (4 * (2 : ℝ) ^ r)) :=
                mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos 1).le
            _ = Real.exp 1 / (4 * (2 : ℝ) ^ r) := by ring
        exact mul_le_mul_of_nonneg_right h1 hI_nn
      exact le_trans hfilt_le (le_trans htail hmul)
  have hsum_shells := Finset.sum_le_sum hshell
  have hgeom : ∑ r ∈ Finset.range N, (Real.exp 1 / (4 * (2 : ℝ) ^ r)) =
      (Real.exp 1 / 2) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_div, inv_pow, pow_succ]
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h2r]; ring
  rw [← Finset.sum_mul, hgeom, geom_half] at hsum_shells
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hI_nn : 0 ≤ ∑ S ∈ F, fourier f S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfinal_shell : 2 * ((Real.exp 1 / 2) * (1 - (1 / 2 : ℝ) ^ N) * ∑ S ∈ F, fourier f S ^ 2) ≤
      Real.exp 1 * ∑ S ∈ F, fourier f S ^ 2 := by
    have hEI_nn : 0 ≤ Real.exp 1 * ∑ S ∈ F, fourier f S ^ 2 := mul_nonneg (Real.exp_pos 1).le hI_nn
    nlinarith
  have hN_cast : ((i.val : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
  simp_rw [hN_cast]
  linarith

/-! ### Part 6: Universal degree-prior `Q_k(S)` (`α = 3/2`), Gibbs, and final theorem -/

private noncomputable def rWeight (k : ℕ) (i : ℕ) : ℝ :=
  min 1 (((k : ℝ) / ((i : ℝ) + 1)) * Real.sqrt ((k : ℝ) / ((i : ℝ) + 1)))

private lemma rWeight_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 0 < rWeight k i := by
  unfold rWeight
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hfrac : 0 < (k : ℝ) / ((i : ℝ) + 1) := div_pos hk_pos hi_pos
  exact lt_min one_pos (mul_pos hfrac (Real.sqrt_pos.mpr hfrac))

private lemma inv_m_sqrt_le_telesc {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsm1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
  have hsm_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
    have h1 : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) =
        Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m : ℝ) - 1) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]; ring
  have hrhs_eq : 2 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
      2 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by linarith
    field_simp [hsm.ne', hsm1.ne', hsum_pos.ne']
    linarith [hdiff_id]
  rw [hrhs_eq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) ≤
      2 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have h1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsm_le hsm.le
      rwa [Real.mul_self_sqrt hm_pos.le] at this
    have h2 : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
    linarith
  linarith

private lemma Z_le_three_mul {n k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin n, rWeight k i.val ≤ 3 * (k : ℝ) := by
  have hsum_range : ∑ i : Fin n, rWeight k i.val = ∑ i ∈ Finset.range n, rWeight k i := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.isLt
    · intro i1 _ i2 _ h; exact Fin.ext h
    · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_range]
  have hsplit : Finset.range n = (Finset.range n).filter (fun i => i < k) ∪
      (Finset.range n).filter (fun i => k ≤ i) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hdisj : Disjoint ((Finset.range n).filter (fun i => i < k))
      ((Finset.range n).filter (fun i => k ≤ i)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ i ∈ (Finset.range n).filter (fun i => i < k), rWeight k i ≤ (k : ℝ) := by
    calc ∑ i ∈ (Finset.range n).filter (fun i => i < k), rWeight k i
        ≤ ∑ _i ∈ (Finset.range n).filter (fun i => i < k), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = (((Finset.range n).filter (fun i => i < k)).card : ℝ) := by simp
      _ ≤ (k : ℝ) := by
          have hsub : (Finset.range n).filter (fun i => i < k) ⊆ Finset.range k := fun i hi =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_range] at hcard
          exact_mod_cast hcard
  have htail : ∑ i ∈ (Finset.range n).filter (fun i => k ≤ i), rWeight k i ≤ 2 * (k : ℝ) := by
    by_cases hkn : n ≤ k
    · have hempty : (Finset.range n).filter (fun i => k ≤ i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]; positivity
    · push Not at hkn
      have hfilt : (Finset.range n).filter (fun i => k ≤ i) = Finset.Ico k n := by
        ext i; simp [Finset.mem_Ico, and_comm]
      rw [hfilt]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hterm : ∀ i ∈ Finset.Ico k n,
          rWeight k i ≤ (2 * (k : ℝ) * Real.sqrt (k : ℝ)) *
            (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) := by
        intro i hi
        have hik : k ≤ i := (Finset.mem_Ico.mp hi).1
        have hm2 : 2 ≤ i + 1 := by omega
        have h1 : rWeight k i ≤ ((k : ℝ) / ((i : ℝ) + 1)) * Real.sqrt ((k : ℝ) / ((i : ℝ) + 1)) :=
          min_le_right _ _
        have h2 : ((k : ℝ) / ((i : ℝ) + 1)) * Real.sqrt ((k : ℝ) / ((i : ℝ) + 1)) =
            ((k : ℝ) * Real.sqrt (k : ℝ)) * (1 / (((i + 1 : ℕ) : ℝ) * Real.sqrt ((i + 1 : ℕ) : ℝ))) := by
          rw [Real.sqrt_div hk_pos.le]
          push_cast
          have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
          have hsi : Real.sqrt ((i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hi1, hsi]
        have htel := inv_m_sqrt_le_telesc hm2
        have hcast : ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) := by push_cast; ring
        have hcast2 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        rw [hcast, hcast2] at htel
        have h3 := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ (k : ℝ) * Real.sqrt (k : ℝ))
        rw [h2, hcast2] at h1
        linarith
      have hsum_tel : ∑ i ∈ Finset.Ico k n,
          (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) =
          1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt (n : ℝ) := by
        have hlen : n = k + (n - k) := by omega
        have hbij : ∑ i ∈ Finset.Ico k n,
            (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) =
          ∑ j ∈ Finset.range (n - k),
            (1 / Real.sqrt (((k + j : ℕ) : ℝ)) - 1 / Real.sqrt (((k + j + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega)
          · intro i1 hi1 i2 hi2 h
            have := Finset.mem_Ico.mp hi1; have := Finset.mem_Ico.mp hi2; omega
          · intro j hj
            refine ⟨k + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
              by omega⟩
          · intro i hi
            have hik : k + (i - k) = i := by have := Finset.mem_Ico.mp hi; omega
            rw [hik]; push_cast; ring
        rw [hbij]
        have hgen : ∀ d : ℕ, ∑ j ∈ Finset.range d,
            (1 / Real.sqrt (((k + j : ℕ) : ℝ)) - 1 / Real.sqrt (((k + j + 1 : ℕ) : ℝ))) =
            1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt (((k + d : ℕ) : ℝ)) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Finset.sum_range_succ, ih]
            have : k + (d + 1) = k + d + 1 := by omega
            rw [this]; ring
        rw [hgen (n - k), ← hlen]
      have hs := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, hsum_tel] at hs
      have hnn : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hcancel : (2 * (k : ℝ) * Real.sqrt (k : ℝ)) * (1 / Real.sqrt (k : ℝ)) = 2 * (k : ℝ) := by
        field_simp [hsk_pos.ne']
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ)) hnn]
  linarith

private lemma maclaurin_le {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∀ k : ℕ,
      (k.factorial : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), ∏ i ∈ S, r i ≤
      (∑ i : Fin n, r i) ^ k := by
  intro k
  induction k with
  | zero => simp [Finset.card_eq_zero, Finset.filter_eq']
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1), ∏ i ∈ S, r i ≤
        (∑ i : Fin n, r i) *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k), ∏ j ∈ T, r j := by
      have hdouble : ((k + 1 : ℕ) : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1), ∏ i ∈ S, r i =
          ∑ i : Fin n, r i *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k ∧ i ∉ T),
              ∏ j ∈ T, r j := by
        have hlhs : ((k + 1 : ℕ) : ℝ) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1), ∏ i ∈ S, r i =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1),
              ∑ i : Fin n, if i ∈ S then ∏ j ∈ S, r j else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have h1 : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
          rw [h1, (Finset.mem_filter.mp hS).2]
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S hS
          have h1 := (Finset.mem_filter.mp hS).1
          have hiS := (Finset.mem_filter.mp hS).2
          have hcard := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.notMem_erase i S⟩
          rw [Finset.card_erase_of_mem hiS, hcard]; omega
        · intro S1 hS1 S2 hS2 heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS1).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS2).2, heq]
        · intro T hT
          obtain ⟨hcard, hiT⟩ := (Finset.mem_filter.mp hT).2
          refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
          rw [Finset.card_insert_of_notMem hiT, hcard]
        · intro S hS
          exact (Finset.mul_prod_erase S r (Finset.mem_filter.mp hS).2).symm
      rw [hdouble, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hr i)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ => Finset.prod_nonneg fun j _ => hr j)
      exact fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩
    have hZ_nn : 0 ≤ ∑ i : Fin n, r i := Finset.sum_nonneg fun i _ => hr i
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1), ∏ i ∈ S, r i
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1), ∏ i ∈ S, r i) := by
          ring
      _ ≤ (k.factorial : ℝ) * ((∑ i : Fin n, r i) *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k), ∏ j ∈ T, r j) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ i : Fin n, r i) * ((k.factorial : ℝ) *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k), ∏ j ∈ T, r j) := by
          ring
      _ ≤ (∑ i : Fin n, r i) * (∑ i : Fin n, r i) ^ k := mul_le_mul_of_nonneg_left ih hZ_nn

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, Nat.cast_one, one_pow, Nat.factorial_one, div_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    · have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hrec : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          (1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [hfac, pow_succ]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        have h1 : (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k = ((k + 1 : ℕ) : ℝ) ^ k := by
          rw [← mul_pow]; congr 1; push_cast; field_simp [hk_r.ne']
        calc ((k + 1 : ℕ) : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
            = ((k + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by field_simp [hk1, hkf]
          _ = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k / (k.factorial : ℝ) := by rw [h1]
          _ = (1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
      have he1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
        have h2 := pow_le_pow_left₀ (by positivity) h1 k
        rw [← Real.exp_nat_mul] at h2
        have h3 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_r.ne']
        rwa [h3] at h2
      rw [hrec]
      have hmul := mul_le_mul he1 ih (by positivity) (Real.exp_pos 1).le
      rw [← Real.exp_add] at hmul
      have hadd : (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [hadd] at hmul

private lemma logb_three_exp_le : Real.logb 2 (3 * Real.exp 1) ≤ 13 / 4 := by
  have h1 : 3 * Real.exp 1 < 816 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : (3 * Real.exp 1) ^ 4 ≤ (2 : ℝ) ^ 13 := by
    have h2 : (3 * Real.exp 1) ^ 4 ≤ (816 / 100 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1.le 4
    have h3 : (816 / 100 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 13 := by norm_num
    linarith
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (3 * Real.exp 1) ^ 4) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog
  push_cast at hlog
  linarith

private lemma sorted_ltf_fei {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → ℝ) (θ : ℝ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_anti : Antitone w)
    (hneq : ∀ x : Fin n → Bool, θ + ∑ j : Fin n, w j * sgn (x j) ≠ 0)
    (hiff : ∀ x : Fin n → Bool, f x = true ↔ 0 < θ + ∑ j : Fin n, w j * sgn (x j)) :
    spectralEntropy f ≤ 18 * totalInfluence f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hpar := parseval_bool f
    have hempty : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [hempty, Finset.sum_singleton] at hpar
    unfold spectralEntropy totalInfluence
    rw [hempty, Finset.sum_singleton, Finset.sum_singleton, hpar]
    norm_num
  · set W : ℕ → ℝ := fun k =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2
    set H : ℕ → ℝ := fun k =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
    have hH_sum : spectralEntropy f = ∑ k ∈ Finset.range (n + 1), H k := by
      have h := sum_levels
        (fun S : Finset (Fin n) => fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2))
        (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      unfold spectralEntropy
      exact h.symm
    have hlevel : ∀ k ∈ Finset.range (n + 1),
        H k ≤ W k * Real.logb 2 (1 / W k) +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2 *
              ((k : ℝ) * (13 / 4 : ℝ) +
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)))) := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
          ext S; simp [Finset.card_eq_zero]
        dsimp only [H, W]
        rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
        simp
      · set F := Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)
        have hW_nn : 0 ≤ W k := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases hW_nn.eq_or_lt with hW0 | hW_pos
        · have hall : ∀ S ∈ F, fourier f S = 0 := fun S hS =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (fourier f T)).mp hW0.symm S hS)
          have hHk0 : H k = 0 := Finset.sum_eq_zero fun S hS => by rw [hall S hS]; simp
          have hS0 : ∑ S ∈ F, fourier f S ^ 2 *
              ((k : ℝ) * (13 / 4 : ℝ) +
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)))) = 0 :=
            Finset.sum_eq_zero fun S hS => by rw [hall S hS]; simp
          rw [hHk0, ← hW0, hS0]; simp
        · set Z := ∑ i : Fin n, rWeight k i.val
          have hZ_pos : 0 < Z := by
            have h0 : 0 < rWeight k (⟨0, hn_pos⟩ : Fin n).val := rWeight_pos hk_pos 0
            have hle : rWeight k (⟨0, hn_pos⟩ : Fin n).val ≤ Z :=
              Finset.single_le_sum (fun (i : Fin n) _ => (rWeight_pos hk_pos i.val).le) (Finset.mem_univ _)
            linarith
          let Q : Finset (Fin n) → ℝ := fun S =>
            ((k.factorial : ℝ) / Z ^ k) * ∏ i ∈ S, rWeight k i.val
          have hQ_pos : ∀ S ∈ F, 0 < Q S := fun S _ =>
            mul_pos (div_pos (by positivity) (pow_pos hZ_pos k))
              (Finset.prod_pos fun i _ => rWeight_pos hk_pos i.val)
          have hQ_sum_le : ∑ S ∈ F, Q S ≤ 1 := by
            dsimp only [Q]
            rw [← Finset.mul_sum]
            have hmac := maclaurin_le (fun i : Fin n => rWeight k i.val)
              (fun i => (rWeight_pos hk_pos i.val).le) k
            rw [div_mul_eq_mul_div, div_le_one (pow_pos hZ_pos k)]
            exact hmac
          have hgibbs_sum : ∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ≤
              W k * Real.log (1 / W k) + ∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / Q S) := by
            have hterm : ∀ S ∈ F,
                fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ≤
                fourier f S ^ 2 * (Real.log (1 / W k) + Real.log (1 / Q S)) +
                  (W k * Q S - fourier f S ^ 2) := by
              intro S hS
              have hg := gibbs (fourier f S ^ 2) (W k * Q S) (sq_nonneg _)
                (mul_pos hW_pos (hQ_pos S hS))
              have hlog : Real.log (1 / (W k * Q S)) = Real.log (1 / W k) + Real.log (1 / Q S) := by
                have h1 : 1 / (W k * Q S) = (1 / W k) * (1 / Q S) := by ring
                rw [h1, Real.log_mul (one_div_pos.mpr hW_pos).ne' (one_div_pos.mpr (hQ_pos S hS)).ne']
              rw [← hlog]; exact hg
            have hs := Finset.sum_le_sum hterm
            have hrhs : ∑ S ∈ F, (fourier f S ^ 2 * (Real.log (1 / W k) + Real.log (1 / Q S)) +
                  (W k * Q S - fourier f S ^ 2)) =
                W k * Real.log (1 / W k) + ∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / Q S) +
                  W k * (∑ S ∈ F, Q S - 1) := by
              have h1 : ∑ S ∈ F, (fourier f S ^ 2 * (Real.log (1 / W k) + Real.log (1 / Q S)) +
                    (W k * Q S - fourier f S ^ 2)) =
                  (∑ S ∈ F, fourier f S ^ 2) * Real.log (1 / W k) +
                  (∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / Q S)) +
                  W k * (∑ S ∈ F, Q S) - ∑ S ∈ F, fourier f S ^ 2 := by
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
                  ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun S _ => by ring
              rw [h1]; ring
            rw [hrhs] at hs
            have hrem : W k * (∑ S ∈ F, Q S - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hW_pos.le (by linarith)
            linarith
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hgibbs_b2 : H k ≤ W k * Real.logb 2 (1 / W k) +
              ∑ S ∈ F, fourier f S ^ 2 * Real.logb 2 (1 / Q S) := by
            have hdiv := div_le_div_of_nonneg_right hgibbs_sum hlog2_pos.le
            have hl : H k = (∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) / Real.log 2 := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun S _ => by rw [Real.logb, mul_div_assoc]
            have hr : (W k * Real.log (1 / W k) + ∑ S ∈ F, fourier f S ^ 2 * Real.log (1 / Q S)) /
                  Real.log 2 =
                W k * Real.logb 2 (1 / W k) + ∑ S ∈ F, fourier f S ^ 2 * Real.logb 2 (1 / Q S) := by
              rw [add_div, Finset.sum_div, Real.logb, mul_div_assoc]
              congr 1
              exact Finset.sum_congr rfl fun S _ => by rw [Real.logb, mul_div_assoc]
            rw [hl, ← hr]; exact hdiv
          have hQ_bound : ∀ S ∈ F,
              Real.logb 2 (1 / Q S) ≤ (k : ℝ) * (13 / 4 : ℝ) +
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ))) := by
            intro S hS
            have hZ3 : Z ≤ 3 * (k : ℝ) := Z_le_three_mul hk_pos
            have hZk : Z ^ k / (k.factorial : ℝ) ≤ (3 * Real.exp 1) ^ k := by
              have h1 : Z ^ k ≤ (3 * (k : ℝ)) ^ k := pow_le_pow_left₀ hZ_pos.le hZ3 k
              have h2 : Z ^ k / (k.factorial : ℝ) ≤ (3 * (k : ℝ)) ^ k / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right h1 (by positivity)
              have h3 : (3 * (k : ℝ)) ^ k / (k.factorial : ℝ) =
                  (3 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
              have h4 := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp k) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
              have h5 : (3 : ℝ) ^ k * Real.exp (k : ℝ) = (3 * Real.exp 1) ^ k := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_one]
              linarith
            have hinvQ : 1 / Q S = (Z ^ k / (k.factorial : ℝ)) * ∏ i ∈ S, (1 / rWeight k i.val) := by
              dsimp only [Q]
              rw [one_div, mul_inv, inv_div, ← Finset.prod_inv_distrib]
              congr 1
              exact Finset.prod_congr rfl fun i _ => (one_div _).symm
            rw [hinvQ, Real.logb_mul (by positivity)
              (Finset.prod_pos fun i _ => one_div_pos.mpr (rWeight_pos hk_pos i.val)).ne']
            have hpart1 : Real.logb 2 (Z ^ k / (k.factorial : ℝ)) ≤ (k : ℝ) * (13 / 4 : ℝ) := by
              have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hZk
              rw [Real.logb_pow] at h1
              have h2 := mul_le_mul_of_nonneg_left logb_three_exp_le (Nat.cast_nonneg k)
              linarith
            have hpart2 : Real.logb 2 (∏ i ∈ S, (1 / rWeight k i.val)) =
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ))) := by
              have hlog_prod : Real.log (∏ i ∈ S, (1 / rWeight k i.val)) =
                  ∑ i ∈ S, Real.log (1 / rWeight k i.val) :=
                Real.log_prod fun i _ => (one_div_pos.mpr (rWeight_pos hk_pos i.val)).ne'
              rw [Real.logb, hlog_prod, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
              have hi_r : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
              have hr_val : Real.log (1 / rWeight k i.val) / Real.log 2 =
                  Real.logb 2 (1 / rWeight k i.val) := rfl
              rw [hr_val]
              unfold rWeight
              by_cases hle : (k : ℝ) ≤ (i.val : ℝ) + 1
              · have hfrac_le1 : (k : ℝ) / ((i.val : ℝ) + 1) ≤ 1 := (div_le_one hi_r).mpr hle
                have hsqrt_le1 : Real.sqrt ((k : ℝ) / ((i.val : ℝ) + 1)) ≤ 1 := by
                  have h := Real.sqrt_le_sqrt hfrac_le1; rwa [Real.sqrt_one] at h
                have hprod_le1 : (k : ℝ) / ((i.val : ℝ) + 1) * Real.sqrt ((k : ℝ) / ((i.val : ℝ) + 1)) ≤ 1 :=
                  mul_le_one₀ hfrac_le1 (Real.sqrt_nonneg _) hsqrt_le1
                rw [min_eq_right hprod_le1]
                have hge1 : 1 ≤ ((i.val : ℝ) + 1) / (k : ℝ) := (one_le_div hk_r).mpr hle
                have hlog_nn : 0 ≤ Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)) :=
                  Real.logb_nonneg one_lt_two hge1
                rw [max_eq_right hlog_nn]
                set u := ((i.val : ℝ) + 1) / (k : ℝ)
                have hu_pos : 0 < u := div_pos hi_r hk_r
                have hinv_eq : 1 / ((k : ℝ) / ((i.val : ℝ) + 1) * Real.sqrt ((k : ℝ) / ((i.val : ℝ) + 1))) =
                    u * Real.sqrt u := by
                  dsimp only [u]
                  rw [Real.sqrt_div hk_r.le, Real.sqrt_div hi_r.le]
                  have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_r).ne'
                  have hsi : Real.sqrt ((i.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hi_r).ne'
                  field_simp [hk_r.ne', hi_r.ne', hsk, hsi]
                rw [hinv_eq, Real.logb_mul hu_pos.ne' (Real.sqrt_pos.mpr hu_pos).ne']
                have hlog_sq : Real.logb 2 (Real.sqrt u) = (1 / 2 : ℝ) * Real.logb 2 u := by
                  have h2 : 2 * Real.logb 2 (Real.sqrt u) = Real.logb 2 u := by
                    have h := Real.logb_pow (b := 2) (x := Real.sqrt u) (k := 2)
                    rw [Real.sq_sqrt hu_pos.le] at h
                    push_cast at h; exact h.symm
                  linarith
                rw [hlog_sq]; ring
              · push Not at hle
                have hfrac_gt1 : 1 < (k : ℝ) / ((i.val : ℝ) + 1) := (one_lt_div hi_r).mpr hle
                have hsqrt_gt1 : 1 < Real.sqrt ((k : ℝ) / ((i.val : ℝ) + 1)) := by
                  have h := Real.sqrt_lt_sqrt zero_le_one hfrac_gt1; rwa [Real.sqrt_one] at h
                have hprod_ge1 : 1 ≤ (k : ℝ) / ((i.val : ℝ) + 1) * Real.sqrt ((k : ℝ) / ((i.val : ℝ) + 1)) := by
                  nlinarith
                rw [min_eq_left hprod_ge1, div_one, Real.logb_one]
                have hlt1 : ((i.val : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hk_r).mpr hle.le
                have hlog_np : Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)) ≤ 0 :=
                  Real.logb_nonpos one_lt_two (by positivity) hlt1
                rw [max_eq_left hlog_np, mul_zero]
            linarith
          have hsum_Q := Finset.sum_le_sum fun S hS =>
            mul_le_mul_of_nonneg_left (hQ_bound S hS) (sq_nonneg (fourier f S))
          linarith
    have htot := Finset.sum_le_sum hlevel
    rw [← hH_sum, Finset.sum_add_distrib] at htot
    have hlev_ent := level_entropy_le f
    have hcollapse :
        ∑ k ∈ Finset.range (n + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2 *
              ((k : ℝ) * (13 / 4 : ℝ) +
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)))) =
        (13 / 4 : ℝ) * totalInfluence f +
          (3 / 2 : ℝ) * ∑ i : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
              fourier f S ^ 2 * max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) := by
      have h1 : ∀ k ∈ Finset.range (n + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            fourier f S ^ 2 *
              ((k : ℝ) * (13 / 4 : ℝ) +
                (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (k : ℝ)))) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            (fourier f S ^ 2 * ((S.card : ℝ) * (13 / 4 : ℝ) +
              (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))))) :=
        fun k _ => Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl h1]
      have hfib := sum_levels
        (fun S : Finset (Fin n) => fourier f S ^ 2 * ((S.card : ℝ) * (13 / 4 : ℝ) +
          (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ)))))
        (fun _ => (1 : ℝ))
      simp only [mul_one] at hfib
      rw [hfib]
      have hsplit : ∑ S : Finset (Fin n),
            fourier f S ^ 2 * ((S.card : ℝ) * (13 / 4 : ℝ) +
              (3 / 2 : ℝ) * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ)))) =
          (13 / 4 : ℝ) * totalInfluence f +
          (3 / 2 : ℝ) * ∑ S : Finset (Fin n),
            ∑ i : Fin n, if i ∈ S then
              fourier f S ^ 2 * max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) else 0 := by
        unfold totalInfluence
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hite : ∑ i : Fin n, (if i ∈ S then
              fourier f S ^ 2 * max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) else 0) =
            fourier f S ^ 2 * ∑ i ∈ S, max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have h1 : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
          rw [h1]
        rw [hite]; ring
      rw [hsplit]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    have htail_sum :
        ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          fourier f S ^ 2 * max 0 (Real.logb 2 (((i.val : ℝ) + 1) / (S.card : ℝ))) ≤
        (4 + Real.exp 1) * totalInfluence f := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        ltf_log_tail f w θ hw_nn hw_anti hneq hiff i
      rw [← Finset.mul_sum] at h1
      have hI_sum : ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
            fourier f S ^ 2 = totalInfluence f := by
        have hite : ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
              fourier f S ^ 2 =
            ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        rw [hite, Finset.sum_comm]
        unfold totalInfluence
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have h2 : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [h2]
      rwa [hI_sum] at h1
    have hI_nn : 0 ≤ totalInfluence f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hexp_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    rw [hcollapse] at htot
    nlinarith

theorem r15_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R15.H1 := by
  rintro n f ⟨w₀, θ₀, hf⟩
  obtain ⟨h, w, θ, hEnt, hInf, hw_nn, hw_anti, hneq, hiff⟩ := ltf_wlog_sorted f w₀ θ₀ hf
  rw [← hEnt, ← hInf]
  exact sorted_ltf_fei h w θ hw_nn hw_anti hneq hiff

end OMA.FEIR15H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R15.H1 :=
  OMA.FEIR15H1.r15_h1_proof
