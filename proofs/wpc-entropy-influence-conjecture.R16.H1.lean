import OMAReductions.R_wpc_entropy_influence_conjecture_R16

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R16.H1`
(Sharp `O(log W)` FEI for All Width-`W` Regular and Non-Abelian Permutation ROBPs)

We prove `OMA.R_wpc_entropy_influence_conjecture_R16.H1` unconditionally:
1. For every `n`, every `W ≥ 2`, and every width-`W` permutation ROBP `f : (Fin n → Bool) → Bool`
   (arbitrary non-abelian permutations `Equiv.Perm (Fin W)` at every layer, zero `n`-dependence),
   `spectralEntropy f ≤ (2 * Real.logb 2 ((W : ℝ) - 1) + 10) * totalInfluence f`.
2. For every `n`, every `W ≥ 2`, and every width-`W` regular ROBP `f : (Fin n → Bool) → Bool`
   (exact in-degree `2` at every layer and every state),
   `spectralEntropy f ≤ (4 * Real.logb 2 (W : ℝ) + 10) * totalInfluence f`.

## Proof outline
1. **Self-contained Level-Weight Entropy (`level_entropy_le_five_I`)**:
   `∑_{k=0}^n W_k log₂(1 / W_k) ≤ 5 * totalInfluence f` via the edge-isoperimetric inequality.
2. **Per-Level `L₁`-to-Entropy Jensen Bound (`spectralEntropy_le_of_L1_bound`)**:
   Applying Gibbs between `p_S = f̂(S)² / W_k` and `q_S = |f̂(S)| / L_{1, k}(f)` gives
   `H_k ≤ 2 W_k log₂(L_{1, k}(f)) + 2 W_k log₂(1 / W_k)`. Whenever `L_{1, k}(f) ≤ C^k` for all
   `1 ≤ k ≤ n` (with `C ≥ 1`), summing over levels yields
   `spectralEntropy f ≤ (2 log₂ C + 10) * totalInfluence f`.
3. **Algebraic Coarea Rank-Potential Drop Lemma (`coarea_drop`)**:
   With `rankPot p = (1/4) ∑_{a, b} |p a - p b|`, sorting the values of `p` decomposes any
   2-regular layer averaging `Q u = (p (f0 u) + p (f1 u)) / 2` into binary threshold steps where
   an even number `c` of mixed pairs gives `c / 2 ≤ c² / 4 = 2 (rankPot R - rankPot Q_r)`.
   Summing over sorted gaps with triangle inequality yields
   `(1/2) ∑_u |p (f0 u) - p (f1 u)| ≤ 2 (rankPot p - rankPot Q)`.
4. **Unified Double Induction (`reg_L1_bound`)**:
   Induction on `k` (outer) and length `m` (inner, peeling `Fin.last m`) gives for every 2-regular
   layered program and every `q : Fin W → ℝ`:
   `∑_{|S| = k} ‖evalVec m step S q‖₁ ≤ 2 (W - 1)^{k - 1} (rankPot q - rankPot (evalVec m step ∅ q))`.
   - For Regular ROBPs (`q = sgn ∘ acc`, `rankPot q ≤ W² / 4`): `L_{1, k}(f) ≤ (W²/2)(W-1)^{k-1} ≤ (W²)^k`.
   - For Permutation ROBPs (reversing & inverting layers to `q = e_{s0}`, `rankPot q = (W-1)/2`):
     `L_{1, k}(f) ≤ (W - 1)^k`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR16H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 1: Self-contained level-weight entropy bound `≤ 5 * I(f)` -/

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
    (hD : D ≤ 2 * (I * Real.log 2)) (hd0 : 0 ≤ d) : S / Real.log 2 ≤ 5 * I := by
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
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

private lemma level_entropy_le_five_I {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2)
      ≤ 5 * totalInfluence f := by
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

/-! ### Part 2: Per-level `L₁`-to-entropy Jensen bound -/

private lemma generic_L1_entropy_le {α : Type*} (F : Finset α) (a : α → ℝ) {B : ℝ}
    (hL1 : ∑ S ∈ F, |a S| ≤ B) :
    ∑ S ∈ F, a S ^ 2 * Real.logb 2 (1 / a S ^ 2) ≤
    2 * (∑ S ∈ F, a S ^ 2) * Real.logb 2 B +
    2 * (∑ S ∈ F, a S ^ 2) * Real.logb 2 (1 / ∑ S ∈ F, a S ^ 2) := by
  set W := ∑ S ∈ F, a S ^ 2
  set L := ∑ S ∈ F, |a S|
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have hall : ∀ S ∈ F, a S = 0 := by
      intro S hS
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (a T)).mp hW0.symm S hS
      exact sq_eq_zero_iff.mp hsq
    have hLHS : ∑ S ∈ F, a S ^ 2 * Real.logb 2 (1 / a S ^ 2) = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hall S hS]; simp
    rw [hLHS, ← hW0]
    simp
  · have hL_pos : 0 < L := by
      have hex : ∃ S ∈ F, a S ≠ 0 := by
        by_contra hall
        push Not at hall
        have hWz : W = 0 := Finset.sum_eq_zero fun S hS => by rw [hall S hS]; simp
        linarith
      obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hex
      have hpos : 0 < |a S₀| := abs_pos.mpr hS₀_ne
      have hle : |a S₀| ≤ L := Finset.single_le_sum (fun S _ => abs_nonneg (a S)) hS₀_mem
      linarith
    have hterm : ∀ S ∈ F,
        (1 / 2 : ℝ) * (a S ^ 2 * Real.log (1 / a S ^ 2)) ≤
        a S ^ 2 * (Real.log L + Real.log (1 / W)) + (|a S| * (W / L) - a S ^ 2) := by
      intro S _
      set t := |a S|
      have ht_sq : a S ^ 2 = t ^ 2 := (sq_abs _).symm
      rw [ht_sq]
      by_cases ht0 : t = 0
      · simp [ht0]
      · have ht_pos : 0 < t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0)
        have hWL_pos : 0 < W / L := div_pos hW_pos hL_pos
        have hg := gibbs (t ^ 2) (t * (W / L)) (sq_nonneg t) (mul_pos ht_pos hWL_pos)
        have hlog1 : Real.log (1 / (t * (W / L))) =
            (1 / 2 : ℝ) * Real.log (1 / t ^ 2) + Real.log L + Real.log (1 / W) := by
          have h1 : 1 / (t * (W / L)) = (1 / t) * L * (1 / W) := by
            field_simp [ht_pos.ne', hW_pos.ne', hL_pos.ne']
          have h2 : Real.log (1 / t ^ 2) = 2 * Real.log (1 / t) := by
            have hd : 1 / t ^ 2 = (1 / t) ^ 2 := by rw [div_pow, one_pow]
            rw [hd, Real.log_pow]; push_cast; ring
          have h1t : (1 / t) ≠ 0 := (one_div_pos.mpr ht_pos).ne'
          have h1W : (1 / W) ≠ 0 := (one_div_pos.mpr hW_pos).ne'
          rw [h1, Real.log_mul (mul_ne_zero h1t hL_pos.ne') h1W,
            Real.log_mul h1t hL_pos.ne', h2]
          ring
        rw [hlog1] at hg
        linarith
    have hsum := Finset.sum_le_sum hterm
    have hLHS : ∑ S ∈ F, (1 / 2 : ℝ) * (a S ^ 2 * Real.log (1 / a S ^ 2)) =
        (1 / 2 : ℝ) * ∑ S ∈ F, a S ^ 2 * Real.log (1 / a S ^ 2) :=
      (Finset.mul_sum F (fun S => a S ^ 2 * Real.log (1 / a S ^ 2)) (1 / 2 : ℝ)).symm
    have hRHS : ∑ S ∈ F, (a S ^ 2 * (Real.log L + Real.log (1 / W)) +
          (|a S| * (W / L) - a S ^ 2)) =
        W * (Real.log L + Real.log (1 / W)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have hcancel : L * (W / L) - W = 0 := by field_simp [hL_pos.ne']; ring
      linarith
    rw [hLHS, hRHS] at hsum
    have hlogLB : Real.log L ≤ Real.log B := Real.log_le_log hL_pos hL1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_log : ∑ S ∈ F, a S ^ 2 * Real.log (1 / a S ^ 2) ≤
        2 * W * Real.log B + 2 * W * Real.log (1 / W) := by
      nlinarith
    have hconv : ∑ S ∈ F, a S ^ 2 * Real.logb 2 (1 / a S ^ 2) =
        (∑ S ∈ F, a S ^ 2 * Real.log (1 / a S ^ 2)) / Real.log 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by rw [Real.logb, mul_div_assoc]
    rw [hconv, Real.logb, Real.logb]
    have hdiv : (∑ S ∈ F, a S ^ 2 * Real.log (1 / a S ^ 2)) / Real.log 2 ≤
        (2 * W * Real.log B + 2 * W * Real.log (1 / W)) / Real.log 2 :=
      div_le_div_of_nonneg_right hsum_log hlog2_pos.le
    calc (∑ S ∈ F, a S ^ 2 * Real.log (1 / a S ^ 2)) / Real.log 2
        ≤ (2 * W * Real.log B + 2 * W * Real.log (1 / W)) / Real.log 2 := hdiv
      _ = 2 * W * (Real.log B / Real.log 2) + 2 * W * (Real.log (1 / W) / Real.log 2) := by ring

private lemma level_L1_entropy_le {n : ℕ} (f : (Fin n → Bool) → Bool) {k : ℕ} {B : ℝ}
    (hL1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourier f S| ≤ B) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
    2 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 B +
    2 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2) :=
  generic_L1_entropy_le _ (fourier f) hL1

private lemma spectralEntropy_le_of_L1_bound {n : ℕ} (f : (Fin n → Bool) → Bool) {C : ℝ}
    (hL1 : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourier f S| ≤ C ^ k) :
    spectralEntropy f ≤ (2 * Real.logb 2 C + 10) * totalInfluence f := by
  set W : ℕ → ℝ := fun k =>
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
  have hI_sum : ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) = totalInfluence f := by
    have h := sum_levels (fun S : Finset (Fin n) => fourier f S ^ 2) (fun k => (k : ℝ))
    unfold totalInfluence
    rw [Finset.sum_congr rfl fun S _ => mul_comm ((S.card : ℝ)) (fourier f S ^ 2), ← h]
  have hW_nn : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW0_eq : W 0 = fourier f ∅ ^ 2 := by
    dsimp only [W]; simp [Finset.card_eq_zero, Finset.filter_eq']
  have hH0_eq : H 0 = W 0 * Real.logb 2 (1 / W 0) := by
    dsimp only [H, W]; simp [Finset.card_eq_zero, Finset.filter_eq']
  have hW0_le1 : W 0 ≤ 1 := by
    rw [hW0_eq, ← parseval_bool f]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)
  have hH0_nn : 0 ≤ W 0 * Real.logb 2 (1 / W 0) := by
    rcases (hW_nn 0).eq_or_lt with hz | hpos
    · rw [← hz]; simp
    · have hge1 : 1 ≤ 1 / W 0 := (one_le_div hpos).mpr hW0_le1
      have hl : 0 ≤ Real.logb 2 (1 / W 0) := Real.logb_nonneg one_lt_two hge1
      exact mul_nonneg hpos.le hl
  have hterm : ∀ k ∈ Finset.range (n + 1),
      H k ≤ 2 * Real.logb 2 C * (W k * (k : ℝ)) + 2 * (W k * Real.logb 2 (1 / W k)) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [hH0_eq]
      linarith
    · have hle := level_L1_entropy_le f (hL1 k hk_pos hk_le)
      have hlogpow : Real.logb 2 (C ^ k) = (k : ℝ) * Real.logb 2 C := by
        rw [Real.logb, Real.log_pow, Real.logb, mul_div_assoc]
      rw [hlogpow] at hle
      linarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hI_sum] at htot
  have hlev := level_entropy_le_five_I f
  rw [hH_sum]
  linarith

/-! ### Part 3: Rank potential and the algebraic coarea drop lemma -/

private noncomputable def rankPot {W : ℕ} (p : Fin W → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, |p a - p b|

private lemma rankPot_nonneg {W : ℕ} (p : Fin W → ℝ) : 0 ≤ rankPot p := by
  unfold rankPot
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma rankPot_le_l1 {W : ℕ} (hW : 1 ≤ W) (p : Fin W → ℝ) :
    rankPot p ≤ ((W : ℝ) - 1) / 2 * ∑ u : Fin W, |p u| := by
  unfold rankPot
  have hsum : ∑ a : Fin W, ∑ b : Fin W, |p a - p b| ≤
      2 * ((W : ℝ) - 1) * ∑ u : Fin W, |p u| := by
    have hdiag : ∀ a : Fin W, ∑ b : Fin W, |p a - p b| =
        ∑ b ∈ Finset.univ.erase a, |p a - p b| := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp
    simp_rw [hdiag]
    have htri : ∑ a : Fin W, ∑ b ∈ Finset.univ.erase a, |p a - p b| ≤
        ∑ a : Fin W, ∑ b ∈ Finset.univ.erase a, (|p a| + |p b|) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => abs_sub (p a) (p b)
    have hcard : ∀ a : Fin W, ((Finset.univ.erase a).card : ℝ) = (W : ℝ) - 1 := by
      intro a
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub hW, Nat.cast_one]
    have heval : ∑ a : Fin W, ∑ b ∈ Finset.univ.erase a, (|p a| + |p b|) =
        2 * ((W : ℝ) - 1) * ∑ u : Fin W, |p u| := by
      have h1 : ∀ a : Fin W, ∑ b ∈ Finset.univ.erase a, (|p a| + |p b|) =
          ((W : ℝ) - 1) * |p a| + (∑ b : Fin W, |p b| - |p a|) := by
        intro a
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard a]
        have he := Finset.add_sum_erase Finset.univ (fun b : Fin W => |p b|) (Finset.mem_univ a)
        linarith
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  linarith

private lemma card_filter_not_mem_add {W : ℕ} (S : Finset (Fin W)) :
    (Finset.univ.filter (fun u : Fin W => u ∉ S)).card + S.card = W := by
  have hdisj : Disjoint (Finset.univ.filter (fun u : Fin W => u ∉ S)) S :=
    Finset.disjoint_left.mpr fun u hu hS => (Finset.mem_filter.mp hu).2 hS
  have hunion : Finset.univ.filter (fun u : Fin W => u ∉ S) ∪ S = Finset.univ := by
    ext u; by_cases hu : u ∈ S <;> simp [hu]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma rankPot_pm_one {W : ℕ} (p : Fin W → ℝ) (hp : ∀ u, p u = 1 ∨ p u = -1) :
    rankPot p ≤ (W : ℝ) ^ 2 / 4 := by
  set S := Finset.univ.filter (fun u : Fin W => p u = 1)
  have hinner : ∀ a : Fin W, ∑ b : Fin W, |p a - p b| =
      if a ∈ S then 2 * ((W : ℝ) - (S.card : ℝ)) else 2 * (S.card : ℝ) := by
    intro a
    by_cases ha : a ∈ S
    · have hpa : p a = 1 := (Finset.mem_filter.mp ha).2
      rw [if_pos ha]
      have hterm : ∀ b : Fin W, |p a - p b| = if b ∈ S then 0 else 2 := by
        intro b
        by_cases hb : b ∈ S
        · rw [if_pos hb, hpa, (Finset.mem_filter.mp hb).2]; norm_num
        · rw [if_neg hb]
          have hpb : p b = -1 := (hp b).resolve_left fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hpa, hpb]; norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcomp_r : ((Finset.univ.filter (fun b : Fin W => b ∉ S)).card : ℝ) + (S.card : ℝ) = (W : ℝ) := by
        exact_mod_cast card_filter_not_mem_add S
      linarith
    · have hpa : p a = -1 := (hp a).resolve_left fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [if_neg ha]
      have hterm : ∀ b : Fin W, |p a - p b| = if b ∈ S then 2 else 0 := by
        intro b
        by_cases hb : b ∈ S
        · rw [if_pos hb, hpa, (Finset.mem_filter.mp hb).2]; norm_num
        · rw [if_neg hb]
          have hpb : p b = -1 := (hp b).resolve_left fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hpa, hpb]; norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have h1 : Finset.univ.filter (fun b : Fin W => b ∈ S) = S := by ext b; simp
      rw [h1]; ring
  unfold rankPot
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : Finset.univ.filter (fun a : Fin W => a ∈ S) = S := by ext a; simp
  have hcomp_r : ((Finset.univ.filter (fun a : Fin W => a ∉ S)).card : ℝ) + (S.card : ℝ) = (W : ℝ) := by
    exact_mod_cast card_filter_not_mem_add S
  rw [h1]
  nlinarith [sq_nonneg ((W : ℝ) - 2 * (S.card : ℝ))]

private lemma rankPot_indicator {W : ℕ} (s0 : Fin W) :
    rankPot (fun u : Fin W => if u = s0 then (1 : ℝ) else 0) = ((W : ℝ) - 1) / 2 := by
  have hW : 1 ≤ W := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) s0.isLt)
  unfold rankPot
  have hinner : ∀ a : Fin W,
      ∑ b : Fin W, |(if a = s0 then (1 : ℝ) else 0) - (if b = s0 then (1 : ℝ) else 0)| =
        if a = s0 then (W : ℝ) - 1 else 1 := by
    intro a
    by_cases ha : a = s0
    · subst ha
      simp only [↓reduceIte]
      have h1 : ∀ b : Fin W, |(1 : ℝ) - if b = a then 1 else 0| = if b = a then 0 else 1 := by
        intro b; by_cases hb : b = a <;> simp [hb]
      simp_rw [h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      have h2 : ∑ b ∈ Finset.univ.erase a, (if b = a then (0 : ℝ) else 1) =
          ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
        Finset.sum_congr rfl fun b hb => by rw [if_neg (Finset.ne_of_mem_erase hb)]
      rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hW, Nat.cast_one]
    · simp only [ha, ↓reduceIte]
      have h1 : ∀ b : Fin W, |(0 : ℝ) - if b = s0 then 1 else 0| = if b = s0 then 1 else 0 := by
        intro b; by_cases hb : b = s0 <;> simp [hb]
      simp_rw [h1]
      simp
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
  simp only [↓reduceIte]
  have h2 : ∑ a ∈ Finset.univ.erase s0, (if a = s0 then (W : ℝ) - 1 else 1) =
      ∑ _a ∈ Finset.univ.erase s0, (1 : ℝ) :=
    Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha)]
  rw [h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hW, Nat.cast_one]
  ring

private lemma regular_sum_eq {W : ℕ} (f0 f1 : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v)).card = 2)
    (g : Fin W → ℝ) :
    ∑ u : Fin W, (g (f0 u) + g (f1 u)) = 2 * ∑ v : Fin W, g v := by
  have hprod : ∑ u : Fin W, (g (f0 u) + g (f1 u)) =
      ∑ p : Fin W × Bool, g (if p.2 then f1 p.1 else f0 p.1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool]
    simp [add_comm]
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin W)))
    (g := fun p : Fin W × Bool => if p.2 then f1 p.1 else f0 p.1)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∑ p ∈ Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v),
      g (if p.2 then f1 p.1 else f0 p.1) =
      ∑ _p ∈ Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v),
      g v :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, hreg v, nsmul_eq_mul]
  norm_num

private lemma coarea_binary_step {W : ℕ} (f0 f1 : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v)).card = 2)
    (r : Fin W → Bool) :
    (1 / 2 : ℝ) * ∑ u : Fin W,
        |(if r (f0 u) then (1 : ℝ) else 0) - (if r (f1 u) then (1 : ℝ) else 0)| ≤
      2 * (rankPot (fun v => if r v then (1 : ℝ) else 0) -
        rankPot (fun u => ((if r (f0 u) then (1 : ℝ) else 0) +
          (if r (f1 u) then (1 : ℝ) else 0)) / 2)) := by
  let R : Fin W → ℝ := fun v => if r v then 1 else 0
  let Q : Fin W → ℝ := fun u => (R (f0 u) + R (f1 u)) / 2
  set S0 := Finset.univ.filter (fun u : Fin W => r (f0 u) = false ∧ r (f1 u) = false)
  set S1 := Finset.univ.filter (fun u : Fin W => r (f0 u) = true ∧ r (f1 u) = true)
  set Sm := Finset.univ.filter (fun u : Fin W => r (f0 u) ≠ r (f1 u))
  set Sr := Finset.univ.filter (fun v : Fin W => r v = true)
  have hpart : S0.card + S1.card + Sm.card = W := by
    have hdisj1 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
      simp [h1.1] at h2
    have hdisj2 : Disjoint (S0 ∪ S1) Sm := by
      rw [Finset.disjoint_left]
      intro u hu hm
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, Sm] at hu hm
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hm (h1.trans h2.symm)
    have hunion : (S0 ∪ S1) ∪ Sm = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0, S1, Sm]
      cases r (f0 u) <;> cases r (f1 u) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_univ, Fintype.card_fin]
  have hQ_val : ∀ u : Fin W,
      (u ∈ S0 → Q u = 0) ∧ (u ∈ S1 → Q u = 1) ∧ (u ∈ Sm → Q u = 1 / 2) := by
    intro u
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at h
      simp [Q, R, h.1, h.2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1] at h
      simp [Q, R, h.1, h.2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sm] at h
      cases h0 : r (f0 u) <;> cases h1 : r (f1 u) <;> simp_all [Q, R]
  have hsum_R : ∑ v : Fin W, R v = (Sr.card : ℝ) := by
    dsimp only [R, Sr]
    rw [Finset.sum_boole]
  have hsum_Q : ∑ u : Fin W, (R (f0 u) + R (f1 u)) = 2 * (S1.card : ℝ) + (Sm.card : ℝ) := by
    have hterm : ∀ u : Fin W, R (f0 u) + R (f1 u) =
        (if u ∈ S1 then (2 : ℝ) else 0) + (if u ∈ Sm then (1 : ℝ) else 0) := by
      intro u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, Sm]
      cases h0 : r (f0 u) <;> cases h1 : r (f1 u) <;> simp [R, h0, h1]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h1 : Finset.univ.filter (fun u : Fin W => u ∈ S1) = S1 := by ext u; simp
    have h2 : Finset.univ.filter (fun u : Fin W => u ∈ Sm) = Sm := by ext u; simp
    rw [h1, h2]; ring
  have hbal_r : 2 * (Sr.card : ℝ) = 2 * (S1.card : ℝ) + (Sm.card : ℝ) := by
    have h := regular_sum_eq f0 f1 hreg R
    rw [hsum_R, hsum_Q] at h
    linarith
  have hbal_nat : 2 * Sr.card = 2 * S1.card + Sm.card := by exact_mod_cast hbal_r
  have hSm_even : Sm.card = 0 ∨ 2 ≤ Sm.card := by omega
  have hLHS : (1 / 2 : ℝ) * ∑ u : Fin W, |R (f0 u) - R (f1 u)| = (Sm.card : ℝ) / 2 := by
    have hterm : ∀ u : Fin W, |R (f0 u) - R (f1 u)| = if u ∈ Sm then (1 : ℝ) else 0 := by
      intro u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sm]
      cases h0 : r (f0 u) <;> cases h1 : r (f1 u) <;> simp [R, h0, h1]
    simp_rw [hterm]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have h2 : Finset.univ.filter (fun u : Fin W => u ∈ Sm) = Sm := by ext u; simp
    rw [h2]; ring
  have hPsiR : rankPot R = (Sr.card : ℝ) * ((W : ℝ) - (Sr.card : ℝ)) / 2 := by
    unfold rankPot
    have hinner : ∀ a : Fin W, ∑ b : Fin W, |R a - R b| =
        if a ∈ Sr then (W : ℝ) - (Sr.card : ℝ) else (Sr.card : ℝ) := by
      intro a
      by_cases ha : a ∈ Sr
      · rw [if_pos ha]
        have hra : r a = true := (Finset.mem_filter.mp ha).2
        have ht : ∀ b : Fin W, |R a - R b| = if b ∈ Sr then (0 : ℝ) else 1 := by
          intro b
          by_cases hb : b ∈ Sr
          · rw [if_pos hb]; simp [R, hra, (Finset.mem_filter.mp hb).2]
          · rw [if_neg hb]
            have hrb : r b = false := Bool.eq_false_iff.mpr fun h =>
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [R, hra, hrb]
        simp_rw [ht]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcomp_r : ((Finset.univ.filter (fun b : Fin W => b ∉ Sr)).card : ℝ) + (Sr.card : ℝ) = (W : ℝ) := by
          exact_mod_cast card_filter_not_mem_add Sr
        linarith
      · rw [if_neg ha]
        have hra : r a = false := Bool.eq_false_iff.mpr fun h =>
          ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have ht : ∀ b : Fin W, |R a - R b| = if b ∈ Sr then (1 : ℝ) else 0 := by
          intro b
          by_cases hb : b ∈ Sr
          · rw [if_pos hb]; simp [R, hra, (Finset.mem_filter.mp hb).2]
          · rw [if_neg hb]
            have hrb : r b = false := Bool.eq_false_iff.mpr fun h =>
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [R, hra, hrb]
        simp_rw [ht]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : Finset.univ.filter (fun b : Fin W => b ∈ Sr) = Sr := by ext b; simp
        rw [h1]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : Finset.univ.filter (fun a : Fin W => a ∈ Sr) = Sr := by ext a; simp
    have hcomp_r : ((Finset.univ.filter (fun a : Fin W => a ∉ Sr)).card : ℝ) + (Sr.card : ℝ) = (W : ℝ) := by
      exact_mod_cast card_filter_not_mem_add Sr
    rw [h1]; nlinarith
  have hPsiQ : rankPot Q =
      (2 * (S0.card : ℝ) * (S1.card : ℝ) + (S0.card : ℝ) * (Sm.card : ℝ) +
        (S1.card : ℝ) * (Sm.card : ℝ)) / 4 := by
    have hsum_part : ∀ (F : Fin W → ℝ),
        ∑ u : Fin W, F u = ∑ u ∈ S0, F u + ∑ u ∈ S1, F u + ∑ u ∈ Sm, F u := by
      intro F
      have hdisj1 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
        simp [h1.1] at h2
      have hdisj2 : Disjoint (S0 ∪ S1) Sm := by
        rw [Finset.disjoint_left]
        intro u hu hm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, Sm] at hu hm
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hm (h1.trans h2.symm)
      have hunion : (S0 ∪ S1) ∪ Sm = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0, S1, Sm]
        cases r (f0 u) <;> cases r (f1 u) <;> simp
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    unfold rankPot
    rw [hsum_part]
    have hS0 : ∑ a ∈ S0, ∑ b : Fin W, |Q a - Q b| =
        (S0.card : ℝ) * ((S1.card : ℝ) + (Sm.card : ℝ) / 2) := by
      calc ∑ a ∈ S0, ∑ b : Fin W, |Q a - Q b|
          = ∑ _a ∈ S0, ((S1.card : ℝ) + (Sm.card : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsum_part, (hQ_val a).1 ha]
            have t0 : ∑ b ∈ S0, |(0 : ℝ) - Q b| = 0 :=
              Finset.sum_eq_zero fun b hb => by rw [(hQ_val b).1 hb]; norm_num
            have t1 : ∑ b ∈ S1, |(0 : ℝ) - Q b| = (S1.card : ℝ) := by
              calc ∑ b ∈ S1, |(0 : ℝ) - Q b| = ∑ _b ∈ S1, (1 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).2.1 hb]; norm_num
                _ = (S1.card : ℝ) := by simp
            have tm : ∑ b ∈ Sm, |(0 : ℝ) - Q b| = (Sm.card : ℝ) / 2 := by
              calc ∑ b ∈ Sm, |(0 : ℝ) - Q b| = ∑ _b ∈ Sm, (1 / 2 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).2.2 hb]; norm_num
                _ = (Sm.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            rw [t0, t1, tm]; ring
        _ = (S0.card : ℝ) * ((S1.card : ℝ) + (Sm.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hS1 : ∑ a ∈ S1, ∑ b : Fin W, |Q a - Q b| =
        (S1.card : ℝ) * ((S0.card : ℝ) + (Sm.card : ℝ) / 2) := by
      calc ∑ a ∈ S1, ∑ b : Fin W, |Q a - Q b|
          = ∑ _a ∈ S1, ((S0.card : ℝ) + (Sm.card : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsum_part, (hQ_val a).2.1 ha]
            have t0 : ∑ b ∈ S0, |(1 : ℝ) - Q b| = (S0.card : ℝ) := by
              calc ∑ b ∈ S0, |(1 : ℝ) - Q b| = ∑ _b ∈ S0, (1 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).1 hb]; norm_num
                _ = (S0.card : ℝ) := by simp
            have t1 : ∑ b ∈ S1, |(1 : ℝ) - Q b| = 0 :=
              Finset.sum_eq_zero fun b hb => by rw [(hQ_val b).2.1 hb]; norm_num
            have tm : ∑ b ∈ Sm, |(1 : ℝ) - Q b| = (Sm.card : ℝ) / 2 := by
              calc ∑ b ∈ Sm, |(1 : ℝ) - Q b| = ∑ _b ∈ Sm, (1 / 2 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).2.2 hb]; norm_num
                _ = (Sm.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            rw [t0, t1, tm]; ring
        _ = (S1.card : ℝ) * ((S0.card : ℝ) + (Sm.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hSm : ∑ a ∈ Sm, ∑ b : Fin W, |Q a - Q b| =
        (Sm.card : ℝ) * ((S0.card : ℝ) / 2 + (S1.card : ℝ) / 2) := by
      calc ∑ a ∈ Sm, ∑ b : Fin W, |Q a - Q b|
          = ∑ _a ∈ Sm, ((S0.card : ℝ) / 2 + (S1.card : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hsum_part, (hQ_val a).2.2 ha]
            have t0 : ∑ b ∈ S0, |(1 / 2 : ℝ) - Q b| = (S0.card : ℝ) / 2 := by
              calc ∑ b ∈ S0, |(1 / 2 : ℝ) - Q b| = ∑ _b ∈ S0, (1 / 2 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).1 hb]; norm_num
                _ = (S0.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            have t1 : ∑ b ∈ S1, |(1 / 2 : ℝ) - Q b| = (S1.card : ℝ) / 2 := by
              calc ∑ b ∈ S1, |(1 / 2 : ℝ) - Q b| = ∑ _b ∈ S1, (1 / 2 : ℝ) :=
                    Finset.sum_congr rfl fun b hb => by rw [(hQ_val b).2.1 hb]; norm_num
                _ = (S1.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            have tm : ∑ b ∈ Sm, |(1 / 2 : ℝ) - Q b| = 0 :=
              Finset.sum_eq_zero fun b hb => by rw [(hQ_val b).2.2 hb]; norm_num
            rw [t0, t1, tm]; ring
        _ = (Sm.card : ℝ) * ((S0.card : ℝ) / 2 + (S1.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hS0, hS1, hSm]; ring
  have hpart_r : (S0.card : ℝ) + (S1.card : ℝ) + (Sm.card : ℝ) = (W : ℝ) := by
    exact_mod_cast hpart
  have hdiff : rankPot R - rankPot Q = (Sm.card : ℝ) ^ 2 / 8 := by
    rw [hPsiR, hPsiQ]
    have hSr : (Sr.card : ℝ) = (S1.card : ℝ) + (Sm.card : ℝ) / 2 := by linarith
    rw [hSr, ← hpart_r]
    ring
  rw [hLHS, hdiff]
  rcases hSm_even with h0 | h2
  · rw [h0]; simp
  · have h2r : (2 : ℝ) ≤ (Sm.card : ℝ) := by exact_mod_cast h2
    nlinarith

private lemma monotone_step_decomp {W : ℕ} (hW : 1 ≤ W) (t : Fin W → ℝ) (ht : Monotone t)
    (k : Fin W) :
    t k = t ⟨0, hW⟩ +
      ∑ r : Fin (W - 1),
        (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
          (if t ⟨r.val, by omega⟩ < t k then (1 : ℝ) else 0) := by
  have hterm : ∀ r : Fin (W - 1),
      (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
        (if t ⟨r.val, by omega⟩ < t k then (1 : ℝ) else 0) =
      min (t k) (t ⟨r.val + 1, by omega⟩) - min (t k) (t ⟨r.val, by omega⟩) := by
    intro r
    by_cases hlt : t ⟨r.val, by omega⟩ < t k
    · rw [if_pos hlt, mul_one]
      have hkr : r.val < k.val := by
        by_contra hle
        push Not at hle
        have hmono : t k ≤ t ⟨r.val, by omega⟩ := ht (Fin.mk_le_mk.mpr hle)
        linarith
      have hge : t ⟨r.val + 1, by omega⟩ ≤ t k := ht (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkr))
      rw [min_eq_right hge, min_eq_right hlt.le]
    · rw [if_neg hlt, mul_zero]
      push Not at hlt
      have hle1 : t k ≤ t ⟨r.val + 1, by omega⟩ :=
        le_trans hlt (ht (Fin.mk_le_mk.mpr (Nat.le_succ _)))
      rw [min_eq_left hle1, min_eq_left hlt, sub_self]
  simp_rw [hterm]
  let g : ℕ → ℝ := fun r => if hr : r < W then min (t k) (t ⟨r, hr⟩) else t k
  have htelesc : ∀ m : ℕ, ∑ r ∈ Finset.range m, (g (r + 1) - g r) = g m - g 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_eq : ∑ r : Fin (W - 1),
      (min (t k) (t ⟨r.val + 1, by omega⟩) - min (t k) (t ⟨r.val, by omega⟩)) =
      ∑ r ∈ Finset.range (W - 1), (g (r + 1) - g r) := by
    refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr r.isLt
    · intro r1 _ r2 _ h; exact Fin.ext h
    · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      have hr1 : r.val + 1 < W := by omega
      have hr0 : r.val < W := by omega
      simp only [g, dif_pos hr1, dif_pos hr0]
  rw [hsum_eq, htelesc (W - 1)]
  have hg0 : g 0 = t ⟨0, hW⟩ := by
    have hW0 : 0 < W := hW
    simp only [g, dif_pos hW0]
    exact min_eq_right (ht (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hgW : g (W - 1) = t k := by
    have hlt : W - 1 < W := by omega
    simp only [g, dif_pos hlt]
    exact min_eq_left (ht (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt)))
  rw [hg0, hgW]; ring

private lemma monotone_abs_diff_decomp {W : ℕ} (hW : 1 ≤ W) (t : Fin W → ℝ) (ht : Monotone t)
    (k₁ k₂ : Fin W) :
    |t k₁ - t k₂| =
      ∑ r : Fin (W - 1),
        (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
          |(if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0) -
            (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0)| := by
  have h1 := monotone_step_decomp hW t ht k₁
  have h2 := monotone_step_decomp hW t ht k₂
  rcases le_total (t k₂) (t k₁) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : t k₁ - t k₂ =
        ∑ r : Fin (W - 1),
          (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
            ((if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0) -
              (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0)) := by
      have hsub :
          (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0)) -
          (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0)) =
          ∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
            ((if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0) -
              (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      linarith
    rw [hdiff]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hnn : 0 ≤ (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0) -
        (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0) := by
      by_cases ha : t ⟨r.val, by omega⟩ < t k₁ <;> by_cases hb : t ⟨r.val, by omega⟩ < t k₂
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (lt_of_lt_of_le hb hle) ha
      · simp [ha, hb]
    exact (abs_of_nonneg hnn).symm
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : t k₂ - t k₁ =
        ∑ r : Fin (W - 1),
          (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
            ((if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0) -
              (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0)) := by
      have hsub :
          (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0)) -
          (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0)) =
          ∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
            ((if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0) -
              (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      linarith
    rw [hdiff]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [abs_sub_comm]
    have hnn : 0 ≤ (if t ⟨r.val, by omega⟩ < t k₂ then (1 : ℝ) else 0) -
        (if t ⟨r.val, by omega⟩ < t k₁ then (1 : ℝ) else 0) := by
      by_cases ha : t ⟨r.val, by omega⟩ < t k₂ <;> by_cases hb : t ⟨r.val, by omega⟩ < t k₁
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (lt_of_lt_of_le hb hle) ha
      · simp [ha, hb]
    exact (abs_of_nonneg hnn).symm

private lemma coarea_drop {W : ℕ} (f0 f1 : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v)).card = 2)
    (p : Fin W → ℝ) :
    (1 / 2 : ℝ) * ∑ u : Fin W, |p (f0 u) - p (f1 u)| ≤
      2 * (rankPot p - rankPot (fun u => (p (f0 u) + p (f1 u)) / 2)) := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [rankPot]
  · let σ : Equiv.Perm (Fin W) := Tuple.sort p
    let t : Fin W → ℝ := p ∘ σ
    have ht : Monotone t := Tuple.monotone_sort p
    let Δ : Fin (W - 1) → ℝ := fun r => t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩
    have hΔ_nn : ∀ r : Fin (W - 1), 0 ≤ Δ r := fun r =>
      sub_nonneg.mpr (ht (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    let R : Fin (W - 1) → Fin W → ℝ := fun r v =>
      if decide (t ⟨r.val, by omega⟩ < p v) then 1 else 0
    let Qr : Fin (W - 1) → Fin W → ℝ := fun r u => (R r (f0 u) + R r (f1 u)) / 2
    let Q : Fin W → ℝ := fun u => (p (f0 u) + p (f1 u)) / 2
    have hp_val : ∀ v : Fin W, p v = t (σ.symm v) := fun v => by simp [t]
    have hLHS : (1 / 2 : ℝ) * ∑ u : Fin W, |p (f0 u) - p (f1 u)| =
        ∑ r : Fin (W - 1), Δ r * ((1 / 2 : ℝ) * ∑ u : Fin W, |R r (f0 u) - R r (f1 u)|) := by
      have habs : ∀ u : Fin W, |p (f0 u) - p (f1 u)| =
          ∑ r : Fin (W - 1), Δ r * |R r (f0 u) - R r (f1 u)| := by
        intro u
        have h := monotone_abs_diff_decomp hW t ht (σ.symm (f0 u)) (σ.symm (f1 u))
        simpa only [← hp_val, Δ, R, decide_eq_true_eq] using h
      simp_rw [habs]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]; ring
    have hPsiP : rankPot p = ∑ r : Fin (W - 1), Δ r * rankPot (R r) := by
      unfold rankPot
      have habs : ∀ a b : Fin W, |p a - p b| =
          ∑ r : Fin (W - 1), Δ r * |R r a - R r b| := by
        intro a b
        have h := monotone_abs_diff_decomp hW t ht (σ.symm a) (σ.symm b)
        simpa only [← hp_val, Δ, R, decide_eq_true_eq] using h
      simp_rw [habs]
      calc (1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, ∑ r : Fin (W - 1), Δ r * |R r a - R r b|
          = (1 / 4 : ℝ) * ∑ a : Fin W, ∑ r : Fin (W - 1), ∑ b : Fin W, Δ r * |R r a - R r b| := by
            congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = (1 / 4 : ℝ) * ∑ r : Fin (W - 1), ∑ a : Fin W, ∑ b : Fin W, Δ r * |R r a - R r b| := by
            congr 1; exact Finset.sum_comm
        _ = ∑ r : Fin (W - 1), Δ r * ((1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, |R r a - R r b|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [← Finset.mul_sum]; ring
    have hPsiQ : rankPot Q ≤ ∑ r : Fin (W - 1), Δ r * rankPot (Qr r) := by
      have hQ_decomp : ∀ u : Fin W, Q u = t ⟨0, hW⟩ + ∑ r : Fin (W - 1), Δ r * Qr r u := by
        intro u
        have h0 := monotone_step_decomp hW t ht (σ.symm (f0 u))
        have h1 := monotone_step_decomp hW t ht (σ.symm (f1 u))
        simp only [← hp_val] at h0 h1
        have hsum : (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < p (f0 u) then (1 : ℝ) else 0)) +
            (∑ r : Fin (W - 1), (t ⟨r.val + 1, by omega⟩ - t ⟨r.val, by omega⟩) *
              (if t ⟨r.val, by omega⟩ < p (f1 u) then (1 : ℝ) else 0)) =
            2 * ∑ r : Fin (W - 1), Δ r * Qr r u := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [Δ, Qr, R]
          simp only [decide_eq_true_eq]
          ring
        have hQ_eq : Q u = (p (f0 u) + p (f1 u)) / 2 := rfl
        linarith
      have htri : ∀ a b : Fin W, |Q a - Q b| ≤ ∑ r : Fin (W - 1), Δ r * |Qr r a - Qr r b| := by
        intro a b
        have hsub : Q a - Q b = ∑ r : Fin (W - 1), Δ r * (Qr r a - Qr r b) := by
          rw [hQ_decomp a, hQ_decomp b]
          have h1 : (t ⟨0, hW⟩ + ∑ r : Fin (W - 1), Δ r * Qr r a) -
              (t ⟨0, hW⟩ + ∑ r : Fin (W - 1), Δ r * Qr r b) =
              ∑ r : Fin (W - 1), (Δ r * Qr r a - Δ r * Qr r b) := by
            rw [Finset.sum_sub_distrib]; ring
          rw [h1]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hsub]
        calc |∑ r : Fin (W - 1), Δ r * (Qr r a - Qr r b)|
            ≤ ∑ r : Fin (W - 1), |Δ r * (Qr r a - Qr r b)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin (W - 1), Δ r * |Qr r a - Qr r b| :=
              Finset.sum_congr rfl fun r _ => by rw [abs_mul, abs_of_nonneg (hΔ_nn r)]
      unfold rankPot
      have hsum_le : ∑ a : Fin W, ∑ b : Fin W, |Q a - Q b| ≤
          ∑ a : Fin W, ∑ b : Fin W, ∑ r : Fin (W - 1), Δ r * |Qr r a - Qr r b| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => htri a b
      have hswap : (1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, ∑ r : Fin (W - 1), Δ r * |Qr r a - Qr r b| =
          ∑ r : Fin (W - 1), Δ r * ((1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, |Qr r a - Qr r b|) := by
        calc (1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, ∑ r : Fin (W - 1), Δ r * |Qr r a - Qr r b|
            = (1 / 4 : ℝ) * ∑ a : Fin W, ∑ r : Fin (W - 1), ∑ b : Fin W, Δ r * |Qr r a - Qr r b| := by
              congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = (1 / 4 : ℝ) * ∑ r : Fin (W - 1), ∑ a : Fin W, ∑ b : Fin W, Δ r * |Qr r a - Qr r b| := by
              congr 1; exact Finset.sum_comm
          _ = ∑ r : Fin (W - 1), Δ r * ((1 / 4 : ℝ) * ∑ a : Fin W, ∑ b : Fin W, |Qr r a - Qr r b|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [← Finset.mul_sum]; ring
      linarith
    have hstep : ∀ r : Fin (W - 1),
        Δ r * ((1 / 2 : ℝ) * ∑ u : Fin W, |R r (f0 u) - R r (f1 u)|) ≤
        Δ r * (2 * (rankPot (R r) - rankPot (Qr r))) := by
      intro r
      exact mul_le_mul_of_nonneg_left
        (coarea_binary_step f0 f1 hreg (fun v => decide (t ⟨r.val, by omega⟩ < p v))) (hΔ_nn r)
    have htot := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hstep r
    have hRHS_eq : ∑ r : Fin (W - 1), Δ r * (2 * (rankPot (R r) - rankPot (Qr r))) =
        2 * (∑ r : Fin (W - 1), Δ r * rankPot (R r) - ∑ r : Fin (W - 1), Δ r * rankPot (Qr r)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [← hLHS, hRHS_eq, ← hPsiP] at htot
    linarith

/-! ### Part 4: Fourier operator & unified double induction for Regular & Permutation ROBPs -/

private noncomputable def opA {W : ℕ} (f0 f1 : Fin W → Fin W) (p : Fin W → ℝ) (u : Fin W) : ℝ :=
  (p (f0 u) + p (f1 u)) / 2

private noncomputable def opB {W : ℕ} (f0 f1 : Fin W → Fin W) (p : Fin W → ℝ) (u : Fin W) : ℝ :=
  (p (f0 u) - p (f1 u)) / 2

private lemma opA_l1_le {W : ℕ} (f0 f1 : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter (fun p : Fin W × Bool => (if p.2 then f1 p.1 else f0 p.1) = v)).card = 2)
    (p : Fin W → ℝ) :
    ∑ u : Fin W, |opA f0 f1 p u| ≤ ∑ v : Fin W, |p v| := by
  have h1 : ∀ u : Fin W, |opA f0 f1 p u| ≤ (|p (f0 u)| + |p (f1 u)|) / 2 := by
    intro u
    unfold opA
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have h2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h1 u
  rw [← Finset.sum_div, regular_sum_eq f0 f1 hreg (fun v => |p v|)] at h2
  linarith

private noncomputable def evalVec {W : ℕ} (m : ℕ) (step : Fin m → Bool → Fin W → Fin W)
    (S : Finset (Fin m)) (q : Fin W → ℝ) (u : Fin W) : ℝ :=
  (∑ x : Fin m → Bool,
    q (Fin.foldl m (fun s t => step t (x t) s) u) * ∏ t ∈ S, sgn (x t)) / (2 : ℝ) ^ m

private lemma evalVec_zero {W : ℕ} (step : Fin 0 → Bool → Fin W → Fin W)
    (S : Finset (Fin 0)) (q : Fin W → ℝ) :
    evalVec 0 step S q = q := by
  funext u
  unfold evalVec
  have hS : S = ∅ := by ext i; exact Fin.elim0 i
  rw [hS, Fintype.sum_unique]
  simp [Fin.foldl_zero]

private lemma sum_snoc {m : ℕ} (G : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, G x =
    ∑ y : Fin m → Bool,
      (G (Fin.snoc (α := fun _ => Bool) y false) + G (Fin.snoc (α := fun _ => Bool) y true)) := by
  let e : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
      invFun := fun x => (Fin.init x, x (Fin.last m))
      left_inv := fun ⟨y, b⟩ => by
        ext i
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp
      right_inv := fun x => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Fin.init, Fin.snoc_castSucc] }
  rw [← Equiv.sum_comp e G, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  simp [e, add_comm]

private lemma foldl_snoc {W m : ℕ} (step : Fin (m + 1) → Bool → Fin W → Fin W)
    (y : Fin m → Bool) (b : Bool) (u : Fin W) :
    Fin.foldl (m + 1) (fun s t => step t (Fin.snoc (α := fun _ => Bool) y b t) s) u =
    step (Fin.last m) b (Fin.foldl m (fun s t => step t.castSucc (y t) s) u) := by
  rw [Fin.foldl_succ_last]
  simp only [Fin.snoc_last]
  congr 1
  have hfn : (fun s (t : Fin m) => step t.castSucc (Fin.snoc (α := fun _ => Bool) y b t.castSucc) s) =
      (fun s (t : Fin m) => step t.castSucc (y t) s) := by
    funext s t; simp [Fin.snoc_castSucc]
  rw [hfn]

private lemma prod_snoc_not_mem {m : ℕ} (S : Finset (Fin (m + 1))) (hlast : Fin.last m ∉ S)
    (y : Fin m → Bool) (b : Bool) :
    ∏ t ∈ S, sgn (Fin.snoc (α := fun _ => Bool) y b t) =
    ∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t) := by
  symm
  refine Finset.prod_bij (fun t _ => t.castSucc) ?_ ?_ ?_ ?_
  · intro t ht; exact (Finset.mem_filter.mp ht).2
  · intro t1 _ t2 _ h; exact Fin.castSucc_inj.mp h
  · intro t ht
    refine Fin.lastCases ?_ ?_ t ht
    · intro h; exact absurd h hlast
    · intro j hj; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  · intro t _; simp [Fin.snoc_castSucc]

private lemma prod_snoc_mem {m : ℕ} (S : Finset (Fin (m + 1))) (hlast : Fin.last m ∈ S)
    (y : Fin m → Bool) (b : Bool) :
    ∏ t ∈ S, sgn (Fin.snoc (α := fun _ => Bool) y b t) =
    sgn b * ∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t) := by
  rw [← Finset.mul_prod_erase S _ hlast, Fin.snoc_last]
  congr 1
  have hnot : Fin.last m ∉ S.erase (Fin.last m) := Finset.notMem_erase _ _
  rw [prod_snoc_not_mem (S.erase (Fin.last m)) hnot y b]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨Fin.castSucc_ne_last t, h⟩⟩

private lemma evalVec_succ_not_mem {W m : ℕ} (step : Fin (m + 1) → Bool → Fin W → Fin W)
    (S : Finset (Fin (m + 1))) (hlast : Fin.last m ∉ S) (q : Fin W → ℝ) :
    evalVec (m + 1) step S q =
    evalVec m (fun t => step t.castSucc)
      (Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S))
      (opA (step (Fin.last m) false) (step (Fin.last m) true) q) := by
  funext u
  unfold evalVec opA
  rw [sum_snoc, pow_succ]
  simp_rw [foldl_snoc, prod_snoc_not_mem S hlast]
  have hfac : ∑ y : Fin m → Bool,
      (q (step (Fin.last m) false (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t)) +
       q (step (Fin.last m) true (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t))) =
      2 * ∑ y : Fin m → Bool,
        ((q (step (Fin.last m) false (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) +
          q (step (Fin.last m) true (Fin.foldl m (fun s t => step t.castSucc (y t) s) u))) / 2) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hfac]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

private lemma evalVec_succ_mem {W m : ℕ} (step : Fin (m + 1) → Bool → Fin W → Fin W)
    (S : Finset (Fin (m + 1))) (hlast : Fin.last m ∈ S) (q : Fin W → ℝ) :
    evalVec (m + 1) step S q =
    evalVec m (fun t => step t.castSucc)
      (Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S))
      (opB (step (Fin.last m) false) (step (Fin.last m) true) q) := by
  funext u
  unfold evalVec opB
  rw [sum_snoc, pow_succ]
  simp_rw [foldl_snoc, prod_snoc_mem S hlast]
  have hfac : ∑ y : Fin m → Bool,
      (q (step (Fin.last m) false (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) *
          (sgn false * ∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t)) +
       q (step (Fin.last m) true (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) *
          (sgn true * ∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t))) =
      2 * ∑ y : Fin m → Bool,
        ((q (step (Fin.last m) false (Fin.foldl m (fun s t => step t.castSucc (y t) s) u)) -
          q (step (Fin.last m) true (Fin.foldl m (fun s t => step t.castSucc (y t) s) u))) / 2) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S), sgn (y t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [sgn]; ring
  rw [hfac]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

private lemma evalVec_empty_l1_le {W : ℕ} :
    ∀ (m : ℕ) (step : Fin m → Bool → Fin W → Fin W),
      (∀ (t : Fin m) (v : Fin W),
        (Finset.univ.filter (fun p : Fin W × Bool => step t p.2 p.1 = v)).card = 2) →
      ∀ (q : Fin W → ℝ),
        ∑ u : Fin W, |evalVec m step ∅ q u| ≤ ∑ v : Fin W, |q v| := by
  intro m
  induction m with
  | zero =>
    intro step _ q
    rw [evalVec_zero]
  | succ m ih =>
    intro step hreg q
    have hnot : Fin.last m ∉ (∅ : Finset (Fin (m + 1))) := Finset.notMem_empty _
    rw [evalVec_succ_not_mem step ∅ hnot q]
    have hfilt : Finset.univ.filter (fun t : Fin m => t.castSucc ∈ (∅ : Finset (Fin (m + 1)))) = ∅ := by
      ext t; simp
    rw [hfilt]
    have hreg' : ∀ (t : Fin m) (v : Fin W),
        (Finset.univ.filter (fun p : Fin W × Bool => step t.castSucc p.2 p.1 = v)).card = 2 :=
      fun t v => hreg t.castSucc v
    have h1 := ih (fun t => step t.castSucc) hreg'
      (opA (step (Fin.last m) false) (step (Fin.last m) true) q)
    have h2 := opA_l1_le (step (Fin.last m) false) (step (Fin.last m) true) (by
      intro v
      convert hreg (Fin.last m) v using 2
      ext ⟨u, b⟩; cases b <;> simp) q
    exact le_trans h1 h2

private lemma sum_card_succ_split {m k : ℕ} (hk : 1 ≤ k) (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k), F S =
    (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k),
      F (S'.map Fin.castSuccEmb)) +
    (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k - 1),
      F (insert (Fin.last m) (S'.map Fin.castSuccEmb))) := by
  have hsplit : Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k) =
      (Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k ∧ Fin.last m ∉ S)) ∪
      (Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k ∧ Fin.last m ∈ S)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k ∧ Fin.last m ∉ S))
      (Finset.univ.filter (fun S : Finset (Fin (m + 1)) => S.card = k ∧ Fin.last m ∈ S)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · symm
    refine Finset.sum_bij (fun S' _ => S'.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
      refine ⟨by rw [Finset.card_map, hS'], ?_⟩
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro t _; exact Fin.castSucc_ne_last t
    · intro S1 _ S2 _ h
      exact (Finset.map_injective Fin.castSuccEmb) h
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let S' := Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S)
      have hmap : S'.map Fin.castSuccEmb = S := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [S', hS.2, Fin.castSucc_ne_last]
        · intro j; simp [S']
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map] at hc
      exact hc.trans hS.1
    · intro _ _; rfl
  · symm
    refine Finset.sum_bij (fun S' _ => insert (Fin.last m) (S'.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS' ⊢
      have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro t _; exact Fin.castSucc_ne_last t
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hS']; omega
    · intro S1 _ S2 _ h
      have hnot1 : Fin.last m ∉ S1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro t _; exact Fin.castSucc_ne_last t
      have hnot2 : Fin.last m ∉ S2.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro t _; exact Fin.castSucc_ne_last t
      have heq : S1.map Fin.castSuccEmb = S2.map Fin.castSuccEmb := by
        have h1 := congrArg (fun T => T.erase (Fin.last m)) h
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using h1
      exact (Finset.map_injective Fin.castSuccEmb) heq
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let S' := Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S)
      have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro t _; exact Fin.castSucc_ne_last t
      have hmap : insert (Fin.last m) (S'.map Fin.castSuccEmb) = S := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp [S', Fin.castSucc_ne_last]
      refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
      have hc := congrArg Finset.card hmap
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hc
      omega
    · intro _ _; rfl

private lemma reg_L1_bound {W : ℕ} (hW : 1 ≤ W) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (m : ℕ) (step : Fin m → Bool → Fin W → Fin W),
        (∀ (t : Fin m) (v : Fin W),
          (Finset.univ.filter (fun p : Fin W × Bool => step t p.2 p.1 = v)).card = 2) →
        ∀ (q : Fin W → ℝ),
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = k),
            ∑ u : Fin W, |evalVec m step S q u| ≤
          2 * ((W : ℝ) - 1) ^ (k - 1) * (rankPot q - rankPot (evalVec m step ∅ q)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ihk =>
    intro m
    induction m with
    | zero =>
      intro step _ q
      have hempty : Finset.univ.filter (fun S : Finset (Fin 0) => S.card = k' + 1) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hS : S = ∅ := by ext i; exact Fin.elim0 i
        rw [hS]; simp
      rw [hempty, Finset.sum_empty, evalVec_zero, sub_self, mul_zero]
    | succ m ihm =>
      intro step hreg q
      let step' : Fin m → Bool → Fin W → Fin W := fun t => step t.castSucc
      have hreg' : ∀ (t : Fin m) (v : Fin W),
          (Finset.univ.filter (fun p : Fin W × Bool => step' t p.2 p.1 = v)).card = 2 :=
        fun t v => hreg t.castSucc v
      have hreg_last : ∀ v : Fin W,
          (Finset.univ.filter (fun p : Fin W × Bool =>
            (if p.2 then step (Fin.last m) true p.1 else step (Fin.last m) false p.1) = v)).card = 2 := by
        intro v
        convert hreg (Fin.last m) v using 2
        ext ⟨u, b⟩; cases b <;> simp
      let qA := opA (step (Fin.last m) false) (step (Fin.last m) true) q
      let qB := opB (step (Fin.last m) false) (step (Fin.last m) true) q
      rw [sum_card_succ_split (Nat.succ_pos k')]
      have hpart1 :
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k' + 1),
            ∑ u : Fin W, |evalVec (m + 1) step (S'.map Fin.castSuccEmb) q u| =
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k' + 1),
            ∑ u : Fin W, |evalVec m step' S' qA u| := by
        refine Finset.sum_congr rfl fun S' _ => ?_
        have hnot : Fin.last m ∉ S'.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro t _; exact Fin.castSucc_ne_last t
        rw [evalVec_succ_not_mem step (S'.map Fin.castSuccEmb) hnot q]
        have hfilt : Finset.univ.filter (fun t : Fin m => t.castSucc ∈ S'.map Fin.castSuccEmb) = S' := by
          ext t; simp
        rw [hfilt]
      have hpart2 :
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k' + 1 - 1),
            ∑ u : Fin W, |evalVec (m + 1) step (insert (Fin.last m) (S'.map Fin.castSuccEmb)) q u| =
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k'),
            ∑ u : Fin W, |evalVec m step' S' qB u| := by
        simp only [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun S' _ => ?_
        have hmem : Fin.last m ∈ insert (Fin.last m) (S'.map Fin.castSuccEmb) :=
          Finset.mem_insert_self _ _
        rw [evalVec_succ_mem step (insert (Fin.last m) (S'.map Fin.castSuccEmb)) hmem q]
        have hfilt : Finset.univ.filter
            (fun t : Fin m => t.castSucc ∈ insert (Fin.last m) (S'.map Fin.castSuccEmb)) = S' := by
          ext t; simp [Fin.castSucc_ne_last]
        rw [hfilt]
      rw [hpart1, hpart2]
      have h1 := ihm step' hreg' qA
      have hempty_eq : evalVec (m + 1) step ∅ q = evalVec m step' ∅ qA := by
        have hnot : Fin.last m ∉ (∅ : Finset (Fin (m + 1))) := Finset.notMem_empty _
        rw [evalVec_succ_not_mem step ∅ hnot q]
        have hf : Finset.univ.filter (fun t : Fin m => t.castSucc ∈ (∅ : Finset (Fin (m + 1)))) = ∅ := by
          ext t; simp
        rw [hf]
      have hcoarea : ∑ u : Fin W, |qB u| ≤ 2 * (rankPot q - rankPot qA) := by
        have h := coarea_drop (step (Fin.last m) false) (step (Fin.last m) true) hreg_last q
        have hqB : ∑ u : Fin W, |qB u| =
            (1 / 2 : ℝ) * ∑ u : Fin W, |q (step (Fin.last m) false u) - q (step (Fin.last m) true u)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [qB, opB]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        rw [hqB]
        exact h
      have hW_nn : 0 ≤ (W : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
        linarith
      have h2 : ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin m) => S'.card = k'),
            ∑ u : Fin W, |evalVec m step' S' qB u| ≤
          2 * ((W : ℝ) - 1) ^ k' * (rankPot q - rankPot qA) := by
        rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
        · simp only [pow_zero, mul_one, Finset.card_eq_zero, Finset.filter_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
          exact le_trans (evalVec_empty_l1_le m step' hreg' qB) hcoarea
        · have hik := ihk hk'_pos m step' hreg' qB
          have hnn := rankPot_nonneg (evalVec m step' ∅ qB)
          have hpow_nn : 0 ≤ ((W : ℝ) - 1) ^ (k' - 1) := pow_nonneg hW_nn _
          have hrp : rankPot qB ≤ ((W : ℝ) - 1) / 2 * ∑ u : Fin W, |qB u| :=
            rankPot_le_l1 hW qB
          have hmul : 2 * ((W : ℝ) - 1) ^ (k' - 1) * rankPot qB ≤
              ((W : ℝ) - 1) ^ k' * ∑ u : Fin W, |qB u| := by
            have hpow : ((W : ℝ) - 1) ^ (k' - 1) * ((W : ℝ) - 1) = ((W : ℝ) - 1) ^ k' := by
              rw [← pow_succ, Nat.sub_add_cancel hk'_pos]
            calc 2 * ((W : ℝ) - 1) ^ (k' - 1) * rankPot qB
                ≤ 2 * ((W : ℝ) - 1) ^ (k' - 1) * (((W : ℝ) - 1) / 2 * ∑ u : Fin W, |qB u|) :=
                  mul_le_mul_of_nonneg_left hrp (by positivity)
              _ = (((W : ℝ) - 1) ^ (k' - 1) * ((W : ℝ) - 1)) * ∑ u : Fin W, |qB u| := by ring
              _ = ((W : ℝ) - 1) ^ k' * ∑ u : Fin W, |qB u| := by rw [hpow]
          have hmul2 : ((W : ℝ) - 1) ^ k' * ∑ u : Fin W, |qB u| ≤
              2 * ((W : ℝ) - 1) ^ k' * (rankPot q - rankPot qA) := by
            have h := mul_le_mul_of_nonneg_left hcoarea (pow_nonneg hW_nn k')
            linarith
          have hdrop : 2 * ((W : ℝ) - 1) ^ (k' - 1) * (rankPot qB - rankPot (evalVec m step' ∅ qB)) ≤
              2 * ((W : ℝ) - 1) ^ (k' - 1) * rankPot qB := by
            nlinarith
          linarith
      rw [hempty_eq]
      simp only [Nat.add_sub_cancel] at h1 ⊢
      linarith

/-! ### Part 5: Adjoint reversal for Permutation ROBPs and final proof of `R16.H1` -/

private lemma foldl_perm_cancel {W : ℕ} :
    ∀ (n : ℕ) (step : Fin n → Bool → Equiv.Perm (Fin W)) (x : Fin n → Bool) (u : Fin W),
      Fin.foldl n (fun s t => (step t.rev (x t.rev)).symm s)
        (Fin.foldl n (fun s t => step t (x t) s) u) = u := by
  intro n
  induction n with
  | zero => intro _ _ u; simp [Fin.foldl_zero]
  | succ n ih =>
    intro step x u
    rw [Fin.foldl_succ_last, Fin.foldl_succ]
    have hrev : ∀ t : Fin n, t.castSucc.rev = t.rev.succ := fun t => by
      ext; simp [Fin.rev]; omega
    have hfn : (fun s (t : Fin n) => (step t.castSucc.rev (x t.castSucc.rev)).symm s) =
        (fun s (t : Fin n) => (step t.rev.succ (x t.rev.succ)).symm s) := by
      funext s t; rw [hrev t]
    rw [hfn, ih (fun t => step t.succ) (fun t => x t.succ) ((step 0 (x 0)) u)]
    have hlast : (Fin.last n).rev = (0 : Fin (n + 1)) := by ext; simp [Fin.rev]
    rw [hlast, Equiv.symm_apply_apply]

private lemma evalVec_perm_adj {W n : ℕ} (step : Fin n → Bool → Equiv.Perm (Fin W))
    (S : Finset (Fin n)) (p q : Fin W → ℝ) :
    ∑ u : Fin W, q u * evalVec n (fun t b s => step t b s) S p u =
    ∑ v : Fin W, p v *
      evalVec n (fun t b s => (step t.rev b).symm s) (S.map Fin.revPerm.toEmbedding) q v := by
  unfold evalVec
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  let ex : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x t => x t.rev
      invFun := fun x t => x t.rev
      left_inv := fun x => by funext t; simp
      right_inv := fun x => by funext t; simp }
  rw [← Equiv.sum_comp ex]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin W)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : ∏ t ∈ S, sgn (ex x t) = ∏ t ∈ S.map Fin.revPerm.toEmbedding, sgn (x t) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [ex]
  let φ : Fin W ≃ Fin W :=
    { toFun := fun u => Fin.foldl n (fun s t => step t (ex x t) s) u
      invFun := fun v => Fin.foldl n (fun s t => (step t.rev (x t)).symm s) v
      left_inv := fun u => by
        have h := foldl_perm_cancel n step (ex x) u
        simpa [ex] using h
      right_inv := fun v => by
        let revStep : Fin n → Bool → Equiv.Perm (Fin W) := fun t b => (step t.rev b).symm
        have h := foldl_perm_cancel n revStep x v
        have h1 : (fun s (t : Fin n) => (revStep t.rev (x t.rev)).symm s) =
            (fun s (t : Fin n) => step t (ex x t) s) := by
          funext s t; simp [revStep, ex]
        rw [h1] at h
        exact h }
  rw [← Equiv.sum_comp φ.symm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hφ : Fin.foldl n (fun s t => step t (ex x t) s) (φ.symm v) = v := φ.apply_symm_apply v
  rw [hφ, hprod]
  dsimp only [φ, Equiv.coe_fn_symm_mk]
  ring

private lemma perm_robp_fei {n W : ℕ} (f : (Fin n → Bool) → Bool) (hW : 2 ≤ W)
    (step : Fin n → Bool → Equiv.Perm (Fin W)) (s0 : Fin W) (acc : Fin W → Bool)
    (hf : ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)) :
    spectralEntropy f ≤ (2 * Real.logb 2 ((W : ℝ) - 1) + 10) * totalInfluence f := by
  have hW1 : 1 ≤ W := by omega
  have hW_ge2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  refine spectralEntropy_le_of_L1_bound f (C := (W : ℝ) - 1) fun k hk _ => ?_
  let revStep : Fin n → Bool → Fin W → Fin W := fun t b s => (step t.rev b).symm s
  have hreg_rev : ∀ (t : Fin n) (v : Fin W),
      (Finset.univ.filter (fun p : Fin W × Bool => revStep t p.2 p.1 = v)).card = 2 := by
    intro t v
    have hsplit : Finset.univ.filter (fun p : Fin W × Bool => revStep t p.2 p.1 = v) =
        {(step t.rev false v, false), (step t.rev true v, true)} := by
      ext ⟨u, b⟩
      cases b <;> simp [revStep, Equiv.symm_apply_eq]
    rw [hsplit, Finset.card_pair]
    simp
  let q : Fin W → ℝ := fun u => if u = s0 then 1 else 0
  let p : Fin W → ℝ := fun v => sgn (acc v)
  have hfourier_le : ∀ S : Finset (Fin n),
      |fourier f S| ≤ ∑ v : Fin W, |evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v| := by
    intro S
    have hf_eq : fourier f S = evalVec n (fun t b s => step t b s) S p s0 := by
      unfold OMA.S_wpc_entropy_influence_conjecture.fourier evalVec
      rw [one_div_mul_eq_div]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hf x]
    have hsum_q : ∑ u : Fin W, q u * evalVec n (fun t b s => step t b s) S p u =
        evalVec n (fun t b s => step t b s) S p s0 := by
      simp [q]
    have hadj := evalVec_perm_adj step S p q
    rw [hsum_q] at hadj
    rw [hf_eq, hadj]
    calc |∑ v : Fin W, p v * evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v|
        ≤ ∑ v : Fin W, |p v * evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : Fin W, |evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v| :=
          Finset.sum_congr rfl fun v _ => by
            rw [abs_mul]
            have hp1 : |p v| = 1 := by
              dsimp only [p]; cases acc v <;> simp [sgn]
            rw [hp1, one_mul]
  have hsum_le :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourier f S| ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        ∑ v : Fin W, |evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v| :=
    Finset.sum_le_sum fun S _ => hfourier_le S
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        ∑ v : Fin W, |evalVec n revStep (S.map Fin.revPerm.toEmbedding) q v| =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k),
        ∑ v : Fin W, |evalVec n revStep T q v| := by
    refine Finset.sum_bij (fun S _ => S.map Fin.revPerm.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [Finset.card_map, hS]
    · intro S1 _ S2 _ h; exact (Finset.map_injective Fin.revPerm.toEmbedding) h
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨T.map Fin.revPerm.toEmbedding, ?_, ?_⟩
      · simp [hT]
      · ext i
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨j, ⟨m, hm, rfl⟩, rfl⟩; simpa using hm
        · intro hi; exact ⟨i.rev, ⟨i, hi, rfl⟩, by simp⟩
    · intro _ _; rfl
  have hbound := reg_L1_bound hW1 k hk n revStep hreg_rev q
  have hnn := rankPot_nonneg (evalVec n revStep ∅ q)
  have hq_rp : rankPot q = ((W : ℝ) - 1) / 2 := rankPot_indicator s0
  have hpow_nn : 0 ≤ ((W : ℝ) - 1) ^ (k - 1) := pow_nonneg (by linarith) _
  have hpow : 2 * ((W : ℝ) - 1) ^ (k - 1) * (((W : ℝ) - 1) / 2) = ((W : ℝ) - 1) ^ k := by
    have h1 : ((W : ℝ) - 1) ^ (k - 1) * ((W : ℝ) - 1) = ((W : ℝ) - 1) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    linarith
  rw [hbij] at hsum_le
  rw [hq_rp] at hbound
  nlinarith

private lemma reg_robp_fei {n W : ℕ} (f : (Fin n → Bool) → Bool) (hW : 2 ≤ W)
    (step : Fin n → Bool → Fin W → Fin W) (s0 : Fin W) (acc : Fin W → Bool)
    (hreg : ∀ (t : Fin n) (v : Fin W),
      (Finset.univ.filter (fun p : Fin W × Bool => step t p.2 p.1 = v)).card = 2)
    (hf : ∀ x : Fin n → Bool, f x = acc (Fin.foldl n (fun s t => step t (x t) s) s0)) :
    spectralEntropy f ≤ (4 * Real.logb 2 (W : ℝ) + 10) * totalInfluence f := by
  have hW1 : 1 ≤ W := by omega
  have hW_ge2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hbase := spectralEntropy_le_of_L1_bound f (C := (W : ℝ) ^ 2) (fun k hk _ => by
    let p : Fin W → ℝ := fun v => sgn (acc v)
    have hfourier_le : ∀ S : Finset (Fin n),
        |fourier f S| ≤ ∑ u : Fin W, |evalVec n step S p u| := by
      intro S
      have hf_eq : fourier f S = evalVec n step S p s0 := by
        unfold OMA.S_wpc_entropy_influence_conjecture.fourier evalVec
        rw [one_div_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hf x]
      rw [hf_eq]
      exact Finset.single_le_sum (fun u _ => abs_nonneg (evalVec n step S p u)) (Finset.mem_univ s0)
    have hsum_le :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourier f S| ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          ∑ u : Fin W, |evalVec n step S p u| :=
      Finset.sum_le_sum fun S _ => hfourier_le S
    have hbound := reg_L1_bound hW1 k hk n step hreg p
    have hnn := rankPot_nonneg (evalVec n step ∅ p)
    have hp_rp : rankPot p ≤ (W : ℝ) ^ 2 / 4 := rankPot_pm_one p (fun v => sgn_pm (acc v))
    have hpow_le : ((W : ℝ) - 1) ^ (k - 1) ≤ ((W : ℝ) ^ 2) ^ (k - 1) := by
      refine pow_le_pow_left₀ (by linarith) (by nlinarith) _
    have hpow_nn : 0 ≤ ((W : ℝ) - 1) ^ (k - 1) := pow_nonneg (by linarith) _
    have hfinal : 2 * ((W : ℝ) - 1) ^ (k - 1) * ((W : ℝ) ^ 2 / 4) ≤ ((W : ℝ) ^ 2) ^ k := by
      have h1 : ((W : ℝ) ^ 2) ^ (k - 1) * (W : ℝ) ^ 2 = ((W : ℝ) ^ 2) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have h2 : ((W : ℝ) - 1) ^ (k - 1) * (W : ℝ) ^ 2 ≤ ((W : ℝ) ^ 2) ^ (k - 1) * (W : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      nlinarith
    have h1 : 2 * ((W : ℝ) - 1) ^ (k - 1) * (rankPot p - rankPot (evalVec n step ∅ p)) ≤
        2 * ((W : ℝ) - 1) ^ (k - 1) * ((W : ℝ) ^ 2 / 4) := by
      nlinarith
    linarith)
  have hlog : 2 * Real.logb 2 ((W : ℝ) ^ 2) = 4 * Real.logb 2 (W : ℝ) := by
    rw [Real.logb, Real.log_pow, Real.logb]; push_cast; ring
  rw [hlog] at hbase
  exact hbase

theorem r16_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R16.H1 := by
  refine ⟨?_, ?_⟩
  · rintro n W f hW ⟨step, s0, acc, hf⟩
    exact perm_robp_fei f hW step s0 acc hf
  · rintro n W f hW ⟨step, s0, acc, hreg, hf⟩
    exact reg_robp_fei f hW step s0 acc hreg hf

end OMA.FEIR16H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R16.H1 :=
  OMA.FEIR16H1.r16_h1_proof
