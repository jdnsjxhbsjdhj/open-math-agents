import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Door 1 Entropic Dirichlet Tangent Reduction (`R21`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the pure-`L²`
natural-logarithm **Entropic Dirichlet Tangent Conjecture** (`(*)`): for every real-valued
`f : (Fin n → Bool) → ℝ` with `‖f‖_∞ ≤ 1`,
`H_spec(f) ≤ J(f) + c₁ · I(f)`,
where `D_i f x = (f (update x i false) - f (update x i true)) / 2`,
`J(f) = ∑_i E_x[Real.negMulLog (D_i f x ^ 2)]`,
`H_spec(f) = ∑_{S ≠ ∅} Real.negMulLog (f̂(S) ^ 2)`, and
`I(f) = ∑_i E_x[D_i f x ^ 2]`.

* `H1` (**Unconditional Door 1 Foundational Package**, proved unconditionally in `R21.H1`):
  1. **Universal Harmonic-Cancellation Immunity**: for all `f : (Fin n → Bool) → ℝ` with
     `∀ x, |f x| ≤ 1`, `-⟨L f, K f⟩ ≤ 2 · (‖L f‖₂² - I(f)) - J(f)`.
  2. **Degree-`≤ 2` Linear Heat-Flow & `(*)`**: for all real `f ∈ [-1, 1]^{2^n}` with `deg(f) ≤ 2`,
     `H_spec(f) ≤ J(f) + 3 · I(f)` AND the exact linear heat-flow tangent bound
     `∑_{S ≠ ∅} |S| · negMulLog (f̂(S) ^ 2) - ⟨L f, K f⟩ ≤ 2 · ‖L f‖₂² + I(f)` (`R'_Δ₂ ≤ 3`).
  3. **Zero-`k` Non-Mean-Zero `k`-Fold Product Tensorization**: for all `k`-fold disjoint-variable
     products `f x = ∏ r, u r x` with `|u r x| ≤ 1` satisfying `(*)` with constant `c`,
     `H_spec(f) ≤ J(f) + (c + 3) · I(f)` (and exact `+ 0` when all `u r` are mean-zero).
  4. **Exact Sharp Symmetric Boolean Heat-Flow Inequality**: for all symmetric Boolean
     `f : (Fin n → Bool) → Bool`,
     `∑_{S ≠ ∅} |S| · negMulLog (f̂(S) ^ 2) ≤ (4 · log 2) · ∑_S |S|² · f̂(S) ^ 2`.
* `H2` (**Full Door 1 Entropic Dirichlet Conjecture `(*)`**):
  there exists a universal real constant `c₁` such that every `f : (Fin n → Bool) → ℝ` with
  `∀ x, |f x| ≤ 1` satisfies `H_spec(f) ≤ J(f) + c₁ · I(f)`.

## Proof outline
For any Boolean `f : (Fin n → Bool) → Bool`, setting `g x = sgn (f x) ∈ {-1, 1}` gives
`D_i g x ∈ {-1, 0, 1}`, hence `D_i g x ^ 2 ∈ {0, 1}` and `J(g) = 0`. By Parseval and
Poincaré, `dirE g = totalInfluence f` and `negMulLog (f̂(∅)^2) ≤ 1 - f̂(∅)^2 ≤ totalInfluence f`.
Using `H1.2.1` on `deg ≤ 2` (`c = 3`) and `H2` otherwise (`c = c₁`), and converting nats to bits
via `1 / log 2`, yields `spectralEntropy f ≤ ((max 3 c₁ + 1) / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R21

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Door 1 Foundational Package, proved in `R21.H1`)**:
(1) universal harmonic-cancellation immunity, (2) degree-`≤ 2` `(*)` and linear heat-flow
`R'_Δ₂ ≤ 3`, (3) zero-`k` non-mean-zero & exact mean-zero `k`-fold product tensorization, and
(4) exact sharp symmetric Boolean heat-flow inequality with constant `4 · log 2`. -/
def H1 : Prop :=
  let fh {n} (f : (Fin n → Bool) → ℝ) S := (1 / (2 : ℝ) ^ n) * ∑ x, f x * ∏ i ∈ S, sgn (x i)
  let di {n} (f : (Fin n → Bool) → ℝ) i x :=
    (f (Function.update x i false) - f (Function.update x i true)) / 2
  let J {n} (f : (Fin n → Bool) → ℝ) :=
    ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, Real.negMulLog (di f i x ^ 2)
  let H {n} (f : (Fin n → Bool) → ℝ) :=
    ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)
  let E {n} (f : (Fin n → Bool) → ℝ) := ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, di f i x ^ 2
  let L {n} (f : (Fin n → Bool) → ℝ) x := ∑ i, sgn (x i) * di f i x
  let K {n} (f : (Fin n → Bool) → ℝ) x :=
    ∑ i, sgn (x i) * di f i x * Real.log (1 / di f i x ^ 2)
  (∀ n (f : (Fin n → Bool) → ℝ), (∀ x, |f x| ≤ 1) →
    -((1 / (2 : ℝ) ^ n) * ∑ x, L f x * K f x) ≤
      2 * ((1 / (2 : ℝ) ^ n) * ∑ x, L f x ^ 2 - E f) - J f) ∧
  (∀ n (f : (Fin n → Bool) → ℝ), (∀ x, |f x| ≤ 1) → (∀ S, 2 < S.card → fh f S = 0) →
    H f ≤ J f + 3 * E f ∧
    (∑ S, if S = ∅ then 0 else (S.card : ℝ) * Real.negMulLog (fh f S ^ 2)) -
      (1 / (2 : ℝ) ^ n) * ∑ x, L f x * K f x ≤ 2 * ((1 / (2 : ℝ) ^ n) * ∑ x, L f x ^ 2) + E f) ∧
  (∀ n k (blk : Fin n → Fin k) (u : Fin k → (Fin n → Bool) → ℝ) (c : ℝ),
    (∀ r x, |u r x| ≤ 1) →
    (∀ r i x b, blk i ≠ r → u r (Function.update x i b) = u r x) →
    (∀ r, H (u r) ≤ J (u r) + c * E (u r)) →
    H (fun x => ∏ r, u r x) ≤ J (fun x => ∏ r, u r x) + (c + 3) * E (fun x => ∏ r, u r x) ∧
    ((∀ r, fh (u r) ∅ = 0) →
      H (fun x => ∏ r, u r x) ≤ J (fun x => ∏ r, u r x) + c * E (fun x => ∏ r, u r x))) ∧
  (∀ n (f : (Fin n → Bool) → Bool), (∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) →
    (∑ S, if S = ∅ then 0 else (S.card : ℝ) * Real.negMulLog (fourier f S ^ 2)) ≤
      (4 * Real.log 2) * ∑ S, (S.card : ℝ) ^ 2 * fourier f S ^ 2)

/-- **Hypothesis 2 (Full Door 1 Entropic Dirichlet Conjecture `(*)`)**:
there exists a universal constant `c₁` such that every `f : (Fin n → Bool) → ℝ` with
`∀ x, |f x| ≤ 1` satisfies `specEntNat f ≤ entDirJ f + c₁ · dirEnergy f`. -/
def H2 : Prop :=
  ∃ c₁ : ℝ, ∀ n (f : (Fin n → Bool) → ℝ), (∀ x, |f x| ≤ 1) →
    (∑ S : Finset (Fin n),
      if S = ∅ then 0
      else Real.negMulLog (((1 / (2 : ℝ) ^ n) * ∑ x, f x * ∏ i ∈ S, sgn (x i)) ^ 2)) ≤
    (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      Real.negMulLog (((f (Function.update x i false) - f (Function.update x i true)) / 2) ^ 2)) +
    c₁ * (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      ((f (Function.update x i false) - f (Function.update x i true)) / 2) ^ 2)

section Helpers

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

private lemma sum_powerset_prod {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ S, a i = ∏ i ∈ A, (1 + a i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j S, a i = a j * ∑ S ∈ A.powerset, ∏ i ∈ S, a i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        exact Finset.prod_insert (fun h => hj (Finset.mem_powerset.mp hS h))
      rw [h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro S hS him
      rw [Finset.mem_image] at him
      rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma sum_fset_prod_sgn {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n),
      (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) = ∏ i ∈ S, (sgn (x i) * sgn (y i)) :=
    fun S => (Finset.prod_mul_distrib).symm
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have h2 : ∀ i : Fin n, 1 + sgn (x i) * sgn (x i) = 2 := fun i => by
      cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma parseval_real {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ i ∈ S, sgn (x i)) ^ 2 =
      (1 / (2 : ℝ) ^ n) * ∑ x, g x ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ i ∈ S, sgn (x i)) ^ 2
      = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, g x * g y * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        simp [sum_fset_prod_sgn]
    _ = (1 / (2 : ℝ) ^ n) * ∑ x, g x ^ 2 := by
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n =
            (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h]; field_simp

private lemma fourier_deriv {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    (1 / (2 : ℝ) ^ n) * ∑ x,
      ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
        ∏ j ∈ S, sgn (x j) =
    if i ∈ S then 0
    else (1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j) := by
  have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
    intro x; ext j; by_cases hj : j = i <;> simp [hj]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have h0 : ∑ x : Fin n → Bool,
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
          ∏ j ∈ S, sgn (x j) = 0 := by
      have hswap : ∀ x : Fin n → Bool,
          ((g (Function.update (Function.update x i (!(x i))) i false) -
            g (Function.update (Function.update x i (!(x i))) i true)) / 2) *
            ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) =
          -(((g (Function.update x i false) - g (Function.update x i true)) / 2) *
            ∏ j ∈ S, sgn (x j)) := by
        intro x
        simp only [Function.update_idem]
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
            ∏ j ∈ S.erase i, sgn (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hrest, Function.update_self]
        cases x i <;> simp [sgn]
      have hs : ∑ x : Fin n → Bool,
          ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
            ∏ j ∈ S, sgn (x j) =
          ∑ x : Fin n → Bool,
            ((g (Function.update (Function.update x i (!(x i))) i false) -
              g (Function.update (Function.update x i (!(x i))) i true)) / 2) *
              ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) :=
        (Equiv.sum_comp hinv.toPerm _).symm
      have hs2 : ∑ x : Fin n → Bool,
          ((g (Function.update (Function.update x i (!(x i))) i false) -
            g (Function.update (Function.update x i (!(x i))) i true)) / 2) *
            ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) =
          -(∑ x : Fin n → Bool,
            ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
              ∏ j ∈ S, sgn (x j)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => hswap x
      linarith
    rw [h0, mul_zero]
  · rw [if_neg hi]; congr 1
    have hpair : ∀ x : Fin n → Bool,
        g x * ∏ j ∈ insert i S, sgn (x j) +
        g (Function.update x i (!(x i))) * ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j) =
        (g (Function.update x i false) - g (Function.update x i true)) * ∏ j ∈ S, sgn (x j) := by
      intro x
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Function.update_self]
      have hrest : ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
      rw [hrest]
      cases hxi : x i
      · have hxf : Function.update x i false = x := by
          ext j; by_cases hj : j = i <;> simp [hj, hxi]
        simp [sgn, hxf]; ring
      · have hxt : Function.update x i true = x := by
          ext j; by_cases hj : j = i <;> simp [hj, hxi]
        simp [sgn, hxt]; ring
    have hs : ∑ x : Fin n → Bool, g x * ∏ j ∈ insert i S, sgn (x j) =
        ∑ x : Fin n → Bool, g (Function.update x i (!(x i))) *
          ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j) :=
      (Equiv.sum_comp hinv.toPerm _).symm
    have h2sum : 2 * ∑ x : Fin n → Bool, g x * ∏ j ∈ insert i S, sgn (x j) =
        ∑ x : Fin n → Bool,
          (g (Function.update x i false) - g (Function.update x i true)) *
            ∏ j ∈ S, sgn (x j) := by
      calc 2 * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)
          = (∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) +
            (∑ x, g (Function.update x i (!(x i))) *
              ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j)) := by
            rw [two_mul]; exact congrArg ((∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) + ·) hs
        _ = ∑ x, (g (Function.update x i false) - g (Function.update x i true)) *
              ∏ j ∈ S, sgn (x j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => hpair x
    have hdiv : ∑ x : Fin n → Bool,
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
          ∏ j ∈ S, sgn (x j) =
        (∑ x : Fin n → Bool,
          (g (Function.update x i false) - g (Function.update x i true)) *
            ∏ j ∈ S, sgn (x j)) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hdiv, ← h2sum]; ring

private lemma dirE_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2) =
    totalInfluence f := by
  let g := fun x => sgn (f x)
  have hstep : ∀ i : Fin n,
      (1 / (2 : ℝ) ^ n) * ∑ x,
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 =
      ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0 := by
    intro i
    rw [← parseval_real]
    simp_rw [fourier_deriv]
    have hsq : ∀ S : Finset (Fin n),
        (if i ∈ S then (0 : ℝ)
          else (1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) ^ 2 =
        if i ∉ S then ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) ^ 2 else 0 := by
      intro S; by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hsq]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∉ S) (s := Finset.univ)]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (fun T => T.erase i) heq
      simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨T.erase i, by simp, Finset.insert_erase hT⟩
    · intro S _
      rfl
  simp_rw [show ∀ i x, sgn (f (Function.update x i false)) = g (Function.update x i false) from
    fun _ _ => rfl,
    show ∀ i x, sgn (f (Function.update x i true)) = g (Function.update x i true) from
    fun _ _ => rfl, hstep]
  rw [Finset.sum_comm]
  unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  simp

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · unfold Real.negMulLog
    have hlog : Real.log (1 / p) ≤ 1 / p - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hp')
    have hmul : p * Real.log (1 / p) ≤ p * (1 / p - 1) := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [one_div, Real.log_inv] at hmul
    have hr : p * (p⁻¹ - 1) = 1 - p := by field_simp
    linarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨c₁, hc₁⟩ := h2
  refine ⟨(max 3 c₁ + 1) / Real.log 2, fun n f => ?_⟩
  let g : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by simp only [g, sgn]; cases f x <;> norm_num
  have hJ0 : (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      Real.negMulLog (((g (Function.update x i false) -
        g (Function.update x i true)) / 2) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    have hval : ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 = 0 ∨
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 = 1 := by
      simp only [g, sgn]
      cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> norm_num
    rcases hval with hv | hv <;> simp [hv]
  have hE : (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2) =
      totalInfluence f := dirE_eq_totalInfluence f
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hne : (∑ S : Finset (Fin n),
      if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) ≤
      max 3 c₁ * totalInfluence f := by
    by_cases hdeg : ∀ S : Finset (Fin n), 2 < S.card → fourier f S = 0
    · have h := (h1.2.1 n g hgb hdeg).1
      simp only [hJ0, zero_add, hE] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left 3 c₁) hI_nn)
    · have h := hc₁ n g hgb
      simp only [hJ0, zero_add, hE] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_right 3 c₁) hI_nn)
  have hpars : ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
    have hp := parseval_real g
    have h1x : ∑ x : Fin n → Bool, g x ^ 2 = (2 : ℝ) ^ n := by
      simp [g, sgn_sq]
    rw [h1x] at hp
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    simpa [S_wpc_entropy_influence_conjecture.fourier, g, one_div_mul_cancel h2pos.ne'] using hp
  have hpoinc : 1 - fourier f ∅ ^ 2 ≤ totalInfluence f := by
    have hsplit : ∑ S : Finset (Fin n), fourier f S ^ 2 =
        fourier f ∅ ^ 2 + ∑ S ∈ Finset.univ.erase ∅, fourier f S ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ ∅)).symm
    have hvar : 1 - fourier f ∅ ^ 2 = ∑ S ∈ Finset.univ.erase ∅, fourier f S ^ 2 := by linarith
    rw [hvar]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hneS : S ≠ ∅ := Finset.ne_of_mem_erase hS
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hneS)
    nlinarith [sq_nonneg (fourier f S)]
  have hempty : Real.negMulLog (fourier f ∅ ^ 2) ≤ totalInfluence f :=
    le_trans (negMulLog_le_one_sub (sq_nonneg _)) hpoinc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconv : spectralEntropy f =
      (Real.negMulLog (fourier f ∅ ^ 2) +
        ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) /
        Real.log 2 := by
    unfold spectralEntropy
    have hsplit : ∑ S : Finset (Fin n), Real.negMulLog (fourier f S ^ 2) =
        Real.negMulLog (fourier f ∅ ^ 2) +
          ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
    rw [← hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold Real.logb Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  rw [hconv, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

end OMA.R_wpc_entropy_influence_conjecture_R21
