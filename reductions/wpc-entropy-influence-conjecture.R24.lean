import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Max-Flow Min-Cut Dual & Polynomial `Theorem M2-STAR` Reduction (`R24`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the degree-free
zero-gap **Max-Flow Min-Cut Dual** (`#162` Thm M3-2), paired with the unconditional **Polynomial
`Theorem M2-STAR` & Internal-Degree Cut-Set Package** proved in `R24.H1`:

* `H1` (**Unconditional Polynomial `M2-STAR` & Cut-Set Package**, proved unconditionally in `R24.H1`):
  1. **Exact Constant-1 Generalized Blei Inequality**: for all `k, m : ℕ`, `t ∈ [1, 2]`, and
     `q = 2(k + 2)t / (t + 2(k + 1))`,
     `‖a‖_{ℓ_q} ≤ ∏_{s : Fin (k + 2)} ‖a‖_{ℓ_t^{(-s)}(ℓ_2^{(s)})}^{1 / (k + 2)}`.
  2. **Polynomial `Theorem M2-STAR` (Derivative-Coupled `L²(ℓ_p)` Bohnenblust–Hille)**:
     for every `k ≥ 1`, `m : ℕ`, `ε ∈ (0, 1/2]`, and every homogeneous degree-`k` rainbow
     multilinear form `F(x) = ∑_{idx} a(idx) ∏_r sgn(x r (idx r))` with `‖F‖_∞ ≤ 1`,
     `k · ∑ |a(idx)|^{2 - 2ε/k} ≤ 3^{ε (1 - 1/k)(1 + H_{k-1})} · E_{2 - 2ε}(F)`
     (ZERO exponential base `1.00000^k`, strictly polynomial `O_ε(k^{(log 3) ε})`!).
  3. **Logarithmic Rainbow Entropic Dirichlet Corollary (`ε → 0⁺`)**:
     for every homogeneous degree-`k` rainbow multilinear form `F ∈ [-1, 1]`,
     `H_spec(F) ≤ J(F) + (1 - 1/k) · log 3 · (1 + H_{k-1}) · I(F)`.
  4. **Internal-Degree / Super-Sparse Cut-Set Closure (`#172` Thm M2-1)**:
     for every Boolean `f` whose support `A = {x | f x = true}` has average internal degree
     `d̄_in(A) ≤ (1 - α) n` (`α > 0`),
     `H_spec(f) + 3 Var(f) ≤ (2 log 2 + 3 + 2 log 2 / α) · totalInfluence f`.
* `H2` (**Degree-Free Zero-Gap Max-Flow Min-Cut Dual of Pure 1996 Boolean FEI**, `#162` Thm M3-2):
  there exists `c ≥ 3` such that every mean-zero `ψ : (Fin n → Bool) → ℝ` admits a flow `H`
  and residual `u` with `div H + u = ψ`, `∀ i x, |H i x| ≤ c`, and
  `E[|u|] ≤ ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`.

## Proof outline
Given `H2` with constant `c ≥ 3` and any Boolean `f`, set `g x = sgn (f x)` and define the dual
witness `ψ x = ∑_{S ≠ ∅} Φ₃'(f̂(S)) χ_S(x)`. By `Φ₃`-convexity on `[-1, 1]`,
`Φ₃^*(Φ₃'(t)) ≤ Φ₃'(t) · t - Φ₃(t)`, so Plancherel yields
`H_spec(g) + 3 Var(g) ≤ ⟨g, ψ⟩ - ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`.
Applying `H2` to `ψ` and integrating `⟨g, div H⟩` by parts gives
`⟨g, div H⟩ ≤ c · ∑_i E[|D_i g|] = c · totalInfluence f` (since `|D_i g| = (D_i g)²` for
Boolean `g`) and `⟨g, u⟩ ≤ E[|u|] ≤ ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`. Thus
`H_spec(g) + 3 Var(g) ≤ c · totalInfluence f`; absorbing `negMulLog (f̂(∅)²) ≤ Var(g) ≤ 3 Var(g)`
and dividing by `log 2` gives `spectralEntropy f ≤ (c / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R24

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Polynomial `M2-STAR` & Cut-Set Package, proved in `R24.H1`)**:
(1) exact constant-1 Generalized Blei, (2) polynomial single-level-`k` `Theorem M2-STAR` for all
`ε ∈ (0, 1/2]`, (3) logarithmic `O(log k)` rainbow Entropic Dirichlet `(*)`, and (4) internal-degree
cut-set closure (`#172` Thm M2-1). -/
def H1 : Prop :=
  (∀ (k m : ℕ) (t : ℝ), 1 ≤ t → t ≤ 2 → ∀ a : (Fin (k + 2) → Fin m) → ℝ,
    let q := 2 * (k + 2 : ℝ) * t / (t + 2 * (k + 1 : ℝ))
    (∑ idx : Fin (k + 2) → Fin m, |a idx| ^ q) ^ (1 / q) ≤
      ∏ s : Fin (k + 2),
        (∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2)) ^
          (1 / ((k + 2 : ℝ) * t))) ∧
  (∀ (k m : ℕ), 1 ≤ k → ∀ (a : (Fin k → Fin m) → ℝ),
    let av (g : (Fin k → Fin m → Bool) → ℝ) := (1 / (2 : ℝ) ^ (k * m)) * ∑ x, g x
    let F (x : Fin k → Fin m → Bool) := ∑ idx : Fin k → Fin m, a idx * ∏ r, sgn (x r (idx r))
    let D (r : Fin k) (j : Fin m) (x : Fin k → Fin m → Bool) :=
      (F (Function.update x r (Function.update (x r) j false)) -
       F (Function.update x r (Function.update (x r) j true))) / 2
    let Hk := ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ))
    (∀ x, |F x| ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (k : ℝ) * ∑ idx : Fin k → Fin m, |a idx| ^ (2 - 2 * ε / (k : ℝ)) ≤
        (3 : ℝ) ^ (ε * (1 - 1 / (k : ℝ)) * (1 + Hk)) *
          ∑ r : Fin k, ∑ j : Fin m, av fun x => |D r j x| ^ (2 - 2 * ε)) ∧
    (∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2) ≤
      (∑ r : Fin k, ∑ j : Fin m, av fun x => Real.negMulLog (D r j x ^ 2)) +
      ((1 - 1 / (k : ℝ)) * Real.log 3 * (1 + Hk)) *
        (∑ r : Fin k, ∑ j : Fin m, av fun x => D r j x ^ 2))) ∧
  (∀ (n : ℕ) (α : ℝ) (f : (Fin n → Bool) → Bool), 0 < α →
    let A := Finset.univ.filter fun x : Fin n → Bool => f x = true
    (∑ x ∈ A, ((Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∈ A).card : ℝ)) ≤
      (1 - α) * (n : ℝ) * (A.card : ℝ) →
    (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) +
      3 * (1 - fourier f ∅ ^ 2) ≤
      (2 * Real.log 2 + 3 + 2 * Real.log 2 / α) * totalInfluence f)

/-- **Hypothesis 2 (Degree-Free Zero-Gap Max-Flow Min-Cut Dual of Pure 1996 Boolean FEI)**:
there exists `c ≥ 3` such that every mean-zero `ψ` admits a flow `H` (`|H i x| ≤ c`) and residual
`u` with `div H + u = ψ` and `E[|u|] ≤ ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`. -/
def H2 : Prop :=
  let fh {n} (f : (Fin n → Bool) → ℝ) S := (1 / (2 : ℝ) ^ n) * ∑ x, f x * ∏ i ∈ S, sgn (x i)
  let cs3 (s : ℝ) := sSup {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + 3 * t ^ 2)}
  ∃ c : ℝ, 3 ≤ c ∧ ∀ n (ψ : (Fin n → Bool) → ℝ), fh ψ ∅ = 0 →
    ∃ (H : Fin n → (Fin n → Bool) → ℝ) (u : (Fin n → Bool) → ℝ),
      (∀ x, (∑ i, (H i x - H i (Function.update x i (!(x i)))) / 2) + u x = ψ x) ∧
      (∀ i x, |H i x| ≤ c) ∧
      (1 / (2 : ℝ) ^ n) * ∑ x, |u x| ≤
        ∑ S : Finset (Fin n), if S = ∅ then 0 else cs3 (fh ψ S)

section Helpers

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) =
          b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) =
          a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
        congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]; intro S hS him
      rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma sum_fset_prod_sgn {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n),
      (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
      ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := by
    intro S; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    have h2 : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
      cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∏ i ∈ S, sgn (x i) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      ite_true]
    exact one_div_mul_cancel (by positivity)
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
      intro x; ext j; by_cases hj : j = i <;> simp [hj]
    have hneg : ∀ x : Fin n → Bool,
        (∏ j ∈ S, sgn (Function.update x i (!(x i)) j)) = -(∏ j ∈ S, sgn (x j)) := by
      intro x
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have hs : ∑ x : Fin n → Bool, (∏ j ∈ S, sgn (x j)) =
        ∑ x : Fin n → Bool, (∏ j ∈ S, sgn (Function.update x i (!(x i)) j)) := by
      have h := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool => ∏ j ∈ S, sgn (x j))).symm
      simpa only [Function.Involutive.coe_toPerm] using h
    have hs2 : ∑ x : Fin n → Bool, (∏ j ∈ S, sgn (Function.update x i (!(x i)) j)) =
        -(∑ x : Fin n → Bool, ∏ j ∈ S, sgn (x j)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => hneg x
    have h0 : ∑ x : Fin n → Bool, (∏ j ∈ S, sgn (x j)) = 0 := by linarith
    rw [h0, mul_zero]

private lemma fh_sum_chi {n : ℕ} (a : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
      (∑ S : Finset (Fin n), a S * ∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) = a T := by
  have h1 : ∑ x : Fin n → Bool,
      (∑ S : Finset (Fin n), a S * ∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) =
      ∑ S : Finset (Fin n), a S * ∑ x : Fin n → Bool,
        (∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  rw [h1, Finset.mul_sum]
  have hterm : ∀ S : Finset (Fin n),
      (1 / (2 : ℝ) ^ n) * (a S * ∑ x : Fin n → Bool,
        (∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i))) = if S = T then a S else 0 := by
    intro S
    have hprod : ∀ x : Fin n → Bool,
        (∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) = ∏ i ∈ symmDiff S T, sgn (x i) := by
      intro x
      have hS : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
      have hT : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
        rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
      have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num [sgn]
      have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
      rw [hS, hT, hsd, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
      calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
            ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
          = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
              ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
        _ = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) := by rw [hsq, mul_one]
    simp_rw [hprod]
    rw [show (1 / (2 : ℝ) ^ n) * (a S * ∑ x : Fin n → Bool, ∏ i ∈ symmDiff S T, sgn (x i)) =
        a S * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∏ i ∈ symmDiff S T, sgn (x i)) by ring, avg_chi]
    by_cases hST : S = T
    · subst hST; simp
    · have hne : symmDiff S T ≠ ∅ := fun h => hST (symmDiff_eq_bot.mp h)
      simp [hST, hne]
  simp_rw [hterm]; simp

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
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_prod_sgn]
    _ = (1 / (2 : ℝ) ^ n) * ∑ x, g x ^ 2 := by
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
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
        intro x; simp only [Function.update_idem]
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
            ∏ j ∈ S.erase i, sgn (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hrest, Function.update_self]; cases x i <;> simp [sgn]
      have hs := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool =>
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) *
          ∏ j ∈ S, sgn (x j))).symm
      simp only [Function.Involutive.coe_toPerm] at hs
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
      intro x; rw [Finset.prod_insert hi, Finset.prod_insert hi, Function.update_self]
      have hrest : ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
      rw [hrest]; cases hxi : x i
      · have hxf : Function.update x i false = x := by
          ext j; by_cases hj : j = i <;> simp [hj, hxi]
        simp [sgn, hxf]; ring
      · have hxt : Function.update x i true = x := by
          ext j; by_cases hj : j = i <;> simp [hj, hxi]
        simp [sgn, hxt]; ring
    have hs := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool =>
      g x * ∏ j ∈ insert i S, sgn (x j))).symm
    simp only [Function.Involutive.coe_toPerm] at hs
    have h2sum : 2 * ∑ x : Fin n → Bool, g x * ∏ j ∈ insert i S, sgn (x j) =
        ∑ x : Fin n → Bool,
          (g (Function.update x i false) - g (Function.update x i true)) * ∏ j ∈ S, sgn (x j) := by
      calc 2 * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)
          = (∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) +
            (∑ x, g (Function.update x i (!(x i))) *
              ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j)) := by
            rw [two_mul]; exact congrArg ((∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) + ·) hs
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => hpair x
    have hdiv : ∑ x : Fin n → Bool,
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) * ∏ j ∈ S, sgn (x j) =
        (∑ x : Fin n → Bool,
          (g (Function.update x i false) - g (Function.update x i true)) * ∏ j ∈ S, sgn (x j)) / 2 := by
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
    intro i; rw [← parseval_real]; simp_rw [fourier_deriv]
    have hsq : ∀ S : Finset (Fin n),
        (if i ∈ S then (0 : ℝ)
          else (1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) ^ 2 =
        if i ∉ S then ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ j ∈ insert i S, sgn (x j)) ^ 2 else 0 := by
      intro S; by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hsq]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∉ S) (s := Finset.univ)]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (fun T => T.erase i) heq
      simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨T.erase i, by simp, Finset.insert_erase hT⟩
    · intro _ _; rfl
  simp_rw [show ∀ i x, sgn (f (Function.update x i false)) = g (Function.update x i false) from
    fun _ _ => rfl,
    show ∀ i x, sgn (f (Function.update x i true)) = g (Function.update x i true) from
    fun _ _ => rfl, hstep]
  rw [Finset.sum_comm]; unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : Real.negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · unfold Real.negMulLog
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hp')
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [one_div, Real.log_inv] at hmul
    have hr : p * (p⁻¹ - 1) = 1 - p := by field_simp
    linarith

private lemma hasDerivAt_psi_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 2 * s * (Real.log (1 / s ^ 2) + 2)) (2 * Real.log (1 / t ^ 2)) t := by
  have heq : ∀ᶠ s in nhds t, 2 * s * (Real.log (1 / s ^ 2) + 2) = -4 * (s * Real.log s) + 4 * s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hml : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht.ne')
  have hd : HasDerivAt (fun s : ℝ => -4 * (s * Real.log s) + 4 * s)
      (-4 * (1 * Real.log t + t * t⁻¹) + 4 * 1) t :=
    (hml.const_mul (-4)).fun_add ((hasDerivAt_id' t).const_mul 4)
  have hval : -4 * (1 * Real.log t + t * t⁻¹) + 4 * 1 = 2 * Real.log (1 / t ^ 2) := by
    rw [mul_inv_cancel₀ ht.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

private lemma psi_mono {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b) :
    2 * a * (Real.log (1 / a ^ 2) + 2) ≤ 2 * b * (Real.log (1 / b ^ 2) + 2) := by
  let ψ : ℝ → ℝ := fun s => 2 * s * (Real.log (1 / s ^ 2) + 2)
  have hneg : ∀ t, ψ (-t) = -ψ t := fun t => by dsimp [ψ]; simp
  have hpos_nn : ∀ t, 0 < t → t ≤ 1 → 0 ≤ ψ t := fun t ht ht1 => by
    dsimp [ψ]
    have hlog : 0 ≤ Real.log (1 / t ^ 2) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
    nlinarith
  have hpos_mono : MonotoneOn ψ (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).mul (ContinuousOn.add ?_ continuousOn_const)
      exact ContinuousOn.log (continuousOn_const.div (continuousOn_id.pow 2)
        fun t ht => pow_ne_zero 2 ht.1.ne') (fun t ht => div_ne_zero one_ne_zero (pow_ne_zero 2 ht.1.ne'))
    · intro t ht; rw [interior_Ioc] at ht
      exact (hasDerivAt_psi_pos ht.1).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      rw [(hasDerivAt_psi_pos ht.1).deriv]
      have hlog : 0 ≤ Real.log (1 / t ^ 2) :=
        Real.log_nonneg ((one_le_div (sq_pos_of_pos ht.1)).mpr (by nlinarith [ht.1, ht.2]))
      linarith
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
  · exact hpos_mono ⟨ha_pos, ha'.2⟩ ⟨lt_of_lt_of_le ha_pos hab, hb'.2⟩ hab
  · rcases hab.eq_or_lt with rfl | hb_pos
    · exact le_rfl
    · simpa [ψ] using hpos_nn b hb_pos hb'.2
  · rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      have h2 := hpos_nn b hb_pos hb'.2
      rw [hneg] at h1; dsimp [ψ] at h1 h2 ⊢; linarith
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      rw [hneg] at h1; dsimp [ψ] at h1 ⊢
      have h0 : 2 * (0 : ℝ) * (Real.log (1 / (0 : ℝ) ^ 2) + 2) = 0 := by norm_num
      rw [h0]; linarith
    · have h := hpos_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -b ≤ -a)
      rw [hneg, hneg] at h; dsimp [ψ] at h ⊢; linarith

private lemma Phi3_tangent {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) :
    (Real.negMulLog (μ ^ 2) + 3 * μ ^ 2) + (2 * μ * (Real.log (1 / μ ^ 2) + 2)) * (t - μ) ≤
      Real.negMulLog (t ^ 2) + 3 * t ^ 2 := by
  let Φ : ℝ → ℝ := fun s => Real.negMulLog (s ^ 2) + 3 * s ^ 2
  let ψ : ℝ → ℝ := fun s => 2 * s * (Real.log (1 / s ^ 2) + 2)
  let q : ℝ → ℝ := fun s => Φ s - Φ μ - ψ μ * (s - μ)
  suffices h : 0 ≤ q t by dsimp [q, Φ, ψ] at h; linarith
  have hqμ : q μ = 0 := by simp [q]
  have hq_cont : Continuous q := by
    have hΦ : Continuous Φ :=
      (Real.continuous_negMulLog.comp (continuous_pow 2)).add (continuous_const.mul (continuous_pow 2))
    exact (hΦ.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hq_deriv : ∀ s, s ≠ 0 → HasDerivAt q (ψ s - ψ μ) s := fun s hs => by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u ^ 2)) (2 * s / s ^ 2) s := by
      simpa [div_eq_mul_inv, mul_comm] using hsq.log (pow_ne_zero 2 hs)
    have hΦd : HasDerivAt Φ (ψ s) s := by
      have htot := ((hsq.fun_neg).fun_mul hlog).fun_add (hsq.const_mul 3)
      have hval : -(2 * s) * Real.log (s ^ 2) + -(s ^ 2) * (2 * s / s ^ 2) + 3 * (2 * s) = ψ s := by
        dsimp [ψ]; rw [one_div, Real.log_inv]
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
        field_simp; ring
      rw [hval] at htot; exact htot
    have hd : HasDerivAt q (ψ s - ψ μ * 1) s :=
      (hΦd.sub_const (Φ μ)).fun_sub (((hasDerivAt_id' s).sub_const μ).const_mul (ψ μ))
    rwa [mul_one] at hd
  have hmono_seg : ∀ a b, a ≤ b → μ ≤ a → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q a ≤ q b := by
    intro a b hab hμa ha1 hb1 h0
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_deriv s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hq_deriv s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hμ hsabs (by linarith [hs.1])]
  have hanti_seg : ∀ a b, a ≤ b → b ≤ μ → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q b ≤ q a := by
    intro a b hab hbμ ha1 hb1 h0
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_deriv s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hq_deriv s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hsabs hμ (by linarith [hs.2])]
  have ht' := abs_le.mp ht; have hμ' := abs_le.mp hμ
  rcases le_total μ t with hle | hle
  · by_cases h0 : 0 ∈ Set.Ioo μ t
    · have h1 := hmono_seg μ 0 h0.1.le le_rfl hμ'.1 (by norm_num) (fun hm => lt_irrefl 0 hm.2)
      have h2 := hmono_seg 0 t h0.2.le h0.1.le (by norm_num) ht'.2 (fun hm => lt_irrefl 0 hm.1)
      linarith
    · linarith [hmono_seg μ t hle le_rfl hμ'.1 ht'.2 h0]
  · by_cases h0 : 0 ∈ Set.Ioo t μ
    · have h1 := hanti_seg 0 μ h0.2.le le_rfl (by norm_num) hμ'.2 (fun hm => lt_irrefl 0 hm.1)
      have h2 := hanti_seg t 0 h0.1.le h0.2.le ht'.1 (by norm_num) (fun hm => lt_irrefl 0 hm.2)
      linarith
    · linarith [hanti_seg t μ hle le_rfl ht'.1 hμ'.2 h0]

private lemma cs3_psi_le {t : ℝ} (ht : |t| ≤ 1) :
    sSup {r | ∃ s ∈ Set.Icc (-1 : ℝ) 1,
      r = (2 * t * (Real.log (1 / t ^ 2) + 2)) * s - (Real.negMulLog (s ^ 2) + 3 * s ^ 2)} ≤
    (2 * t * (Real.log (1 / t ^ 2) + 2)) * t - (Real.negMulLog (t ^ 2) + 3 * t ^ 2) := by
  refine csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro r ⟨s, hs, rfl⟩
  have hsabs : |s| ≤ 1 := abs_le.mpr hs
  linarith [Phi3_tangent hsabs ht]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro _ h2
  obtain ⟨c, hc, hdual⟩ := h2
  refine ⟨c / Real.log 2, fun n f => ?_⟩
  let g : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  let psiT : ℝ → ℝ := fun t => 2 * t * (Real.log (1 / t ^ 2) + 2)
  let a : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else psiT (fourier f S)
  let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), a S * ∏ i ∈ S, sgn (x i)
  have hfh_ψ : ∀ T : Finset (Fin n),
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ψ x * ∏ i ∈ T, sgn (x i) = a T := fun T =>
    fh_sum_chi a T
  have hψ0 : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ψ x * ∏ i ∈ (∅ : Finset (Fin n)), sgn (x i) = 0 := by
    rw [hfh_ψ ∅]; simp [a]
  obtain ⟨H, u, hdiv, hHbd, hu_le⟩ := hdual n ψ hψ0
  have hg2 : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x ^ 2 = 1 := by
    have h1x : ∑ x : Fin n → Bool, g x ^ 2 = (2 : ℝ) ^ n := by simp [g, sgn_sq]
    rw [h1x]; exact one_div_mul_cancel (by positivity)
  have hpars : ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
    simpa [S_wpc_entropy_influence_conjecture.fourier, g] using (parseval_real g).trans hg2
  have hfh_bd : ∀ S : Finset (Fin n), |fourier f S| ≤ 1 := fun S => by
    have hsq : fourier f S ^ 2 ≤ 1 := by
      rw [← hpars]
      exact Finset.single_le_sum (f := fun T : Finset (Fin n) => fourier f T ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hvar_eq : 1 - fourier f ∅ ^ 2 = ∑ S : Finset (Fin n), if S = ∅ then 0 else fourier f S ^ 2 := by
    rw [← hpars, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [add_sub_cancel_left]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
  have hinner_fourier : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ψ x =
      ∑ S : Finset (Fin n), if S = ∅ then 0 else psiT (fourier f S) * fourier f S := by
    have h1 : ∑ x : Fin n → Bool, g x * ψ x =
        ∑ S : Finset (Fin n), a S * ∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i) := by
      simp_rw [ψ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · simp [a, hS]
    · simp only [a, if_neg hS]; unfold S_wpc_entropy_influence_conjecture.fourier; dsimp [g]; ring
  have hprimal_lb :
      (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) +
        3 * (1 - fourier f ∅ ^ 2) +
        (∑ S : Finset (Fin n), if S = ∅ then 0 else
          sSup {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1,
            r = ((1 / (2 : ℝ) ^ n) * ∑ x, ψ x * ∏ i ∈ S, sgn (x i)) * t -
              (Real.negMulLog (t ^ 2) + 3 * t ^ 2)}) ≤
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ψ x := by
    rw [hvar_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hinner_fourier]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S = ∅
    · simp [hS]
    · rw [if_neg hS, if_neg hS, if_neg hS, if_neg hS, hfh_ψ S]
      simp only [a, if_neg hS]
      linarith [cs3_psi_le (hfh_bd S)]
  have hdiv_ub : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ψ x ≤
      c * totalInfluence f + (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |u x| := by
    have hsplit : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ψ x =
        (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          g x * ((H i x - H i (Function.update x i (!(x i)))) / 2)) +
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * u x := by
      have hpt : ∀ x, g x * ψ x =
          (∑ i : Fin n, g x * ((H i x - H i (Function.update x i (!(x i)))) / 2)) + g x * u x := fun x => by
        rw [← hdiv x, mul_add, Finset.mul_sum]
      simp_rw [hpt, Finset.sum_add_distrib, mul_add]
      congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsplit]
    have hterm_i : ∀ i : Fin n,
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          g x * ((H i x - H i (Function.update x i (!(x i)))) / 2) ≤
        c * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2) := by
      intro i
      have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
        intro x; ext j; by_cases hj : j = i <;> simp [hj]
      have hswap : ∑ x : Fin n → Bool, g x * H i (Function.update x i (!(x i))) =
          ∑ x : Fin n → Bool, g (Function.update x i (!(x i))) * H i x := by
        have h := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool =>
          g x * H i (Function.update x i (!(x i))))).symm
        rw [h]; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Function.Involutive.coe_toPerm]
        rw [show Function.update (Function.update x i (!(x i))) i (!(Function.update x i (!(x i)) i)) = x from hinv x]
      have hadj : ∑ x : Fin n → Bool, g x * ((H i x - H i (Function.update x i (!(x i)))) / 2) =
          ∑ x : Fin n → Bool, ((g x - g (Function.update x i (!(x i)))) / 2) * H i x := by
        have h1 : ∑ x : Fin n → Bool, g x * ((H i x - H i (Function.update x i (!(x i)))) / 2) =
            ((∑ x, g x * H i x) - ∑ x, g x * H i (Function.update x i (!(x i)))) / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ x : Fin n → Bool, ((g x - g (Function.update x i (!(x i)))) / 2) * H i x =
            ((∑ x, g x * H i x) - ∑ x, g (Function.update x i (!(x i))) * H i x) / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h2, hswap]
      rw [hadj, ← mul_assoc, mul_comm c, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hdiff_abs : |(g x - g (Function.update x i (!(x i)))) / 2| =
          ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 := by
        cases hxi : x i
        · have hx0 : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
          rw [hx0]; simp only [Bool.not_false]; dsimp [g]
          cases f x <;> cases f (Function.update x i true) <;> norm_num [sgn]
        · have hx1 : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
          rw [hx1]; simp only [Bool.not_true]; dsimp [g]
          cases f (Function.update x i false) <;> cases f x <;> norm_num [sgn]
      calc ((g x - g (Function.update x i (!(x i)))) / 2) * H i x
          ≤ |((g x - g (Function.update x i (!(x i)))) / 2) * H i x| := le_abs_self _
        _ = |(g x - g (Function.update x i (!(x i)))) / 2| * |H i x| := abs_mul _ _
        _ ≤ |(g x - g (Function.update x i (!(x i)))) / 2| * c :=
            mul_le_mul_of_nonneg_left (hHbd i x) (abs_nonneg _)
        _ = c * ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 := by
            rw [hdiff_abs]; ring
    have hu_ub : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * u x ≤
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |u x| := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      have habs : |g x| = 1 := by dsimp [g]; cases f x <;> norm_num [sgn]
      calc g x * u x ≤ |g x * u x| := le_abs_self _
        _ = |g x| * |u x| := abs_mul _ _
        _ = |u x| := by rw [habs, one_mul]
    have hsum_i : (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
          g x * ((H i x - H i (Function.update x i (!(x i)))) / 2)) ≤ c * totalInfluence f := by
      calc _ ≤ ∑ i : Fin n, c * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
            ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm_i i
        _ = c * totalInfluence f := by rw [← Finset.mul_sum, dirE_eq_totalInfluence f]
    linarith
  have hvar_nn : 0 ≤ 1 - fourier f ∅ ^ 2 := by
    rw [hvar_eq]; exact Finset.sum_nonneg fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hempty : Real.negMulLog (fourier f ∅ ^ 2) ≤ 3 * (1 - fourier f ∅ ^ 2) := by
    linarith [negMulLog_le_one_sub (sq_nonneg (fourier f ∅))]
  have htot_nat : Real.negMulLog (fourier f ∅ ^ 2) +
      (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) ≤
      c * totalInfluence f := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconv : spectralEntropy f =
      (Real.negMulLog (fourier f ∅ ^ 2) +
        ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) /
        Real.log 2 := by
    unfold spectralEntropy
    have hsplit : ∑ S : Finset (Fin n), Real.negMulLog (fourier f S ^ 2) =
        Real.negMulLog (fourier f ∅ ^ 2) +
          ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
    rw [← hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold Real.logb Real.negMulLog; rw [one_div, Real.log_inv]; ring
  rw [hconv, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right htot_nat hlog2.le

end OMA.R_wpc_entropy_influence_conjecture_R24
