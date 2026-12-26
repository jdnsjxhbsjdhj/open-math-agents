import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Soft-`A` Orlicz–Hodge Dual & Level-`≤ D` `(*)` Reduction (`R22`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the degree-free
**Soft-`A` `Φ*`-Orlicz–Hodge Dual Conjecture** (`#162` Thm O1), paired with the unconditional
**Level-`≤ D` Entropic Dirichlet Inequality `(*)` for ALL arbitrary-degree `f ∈ [-1, 1]^{2^n}`**
with **ZERO `D`-factor on `entDirJ`** (`#162` Thm O2)!

For `c : ℝ`, `Φ_c(t) := Real.negMulLog (t ^ 2) + c · t ^ 2` (convex on `[-1, 1]` for `c ≥ 3`),
and its Fenchel conjugate on `[-1, 1]` is `Φ_c^*(s) := sSup {s · t - Φ_c(t) | t ∈ [-1, 1]}`.

* `H1` (**Unconditional Level-`≤ D` `(*)` & Soft-`A` Orlicz–Hodge Package**, proved in `R22.H1`):
  1. **Arbitrary-Degree Level-`≤ D` Entropic Dirichlet Inequality (`#162` Thm O2)**:
     for every `n`, every `D ≥ 1`, every `η ∈ (0, 1]`, and every (arbitrary-degree!)
     `f : (Fin n → Bool) → ℝ` with `∀ x, |f x| ≤ 1`,
     `∑_{1 ≤ |S| ≤ D} negMulLog (f̂(S)²) ≤ exp η · J(f) + (exp η · (2 D / η + 2) + 1) · I(f)`.
  2. **Bounded-Degree Orlicz–Hodge Dual Bound (`#162` Thm O2 dual)**:
     for every `n`, `D ≥ 1`, `η ∈ (0, 1]`, mean-zero `ψ` of degree `≤ D`, and `f ∈ [-1, 1]^{2^n}`,
     `⟨f, ψ⟩ - (J(f) + (2 D / η + 6) · I(f)) ≤ exp η · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`.
  3. **Soft-`A` Orlicz–Hodge Primal–Dual Equivalence & Weak Duality (`#162` Thm O1)**:
     for every `n`, `A ≥ 1`, `c ≥ 3`,
     (a) primal Soft-`A` `(*)` `H_spec(f) + (3 + 2 log A) Var(f) ≤ A · J(f) + A c · I(f)`
         holds for all `f ∈ [-1, 1]^{2^n}` iff `⟨f, ψ⟩ - (J(f) + c · I(f)) ≤ A · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`
         for all mean-zero `ψ` and `f ∈ [-1, 1]^{2^n}`; and
     (b) for every decomposition `ψ = div H + u` and every `f ∈ [-1, 1]^{2^n}`,
         `⟨f, ψ⟩ - (J(f) + c · I(f)) ≤ E[|u|] + ∑_i E[Φ_c^*(H_i)]`.
* `H2` (**Degree-Free Soft-`A` `Φ*`-Orlicz–Hodge Dual Conjecture**):
  there exist universal constants `A ≥ 1` and `c ≥ 3` such that every mean-zero
  `ψ : (Fin n → Bool) → ℝ` admits a flow `H` and residual `u` with `div H + u = ψ` and
  `E[|u|] + ∑_i E[Φ_c^*(H_i)] ≤ A · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`.

## Proof outline
Combining `H2` with `H1.2.2` (weak duality + dual-to-primal Soft-`A` equivalence) yields
`H_spec(f) + (3 + 2 log A) Var(f) ≤ A · J(f) + A c · I(f)` for all `f ∈ [-1, 1]^{2^n}`.
Evaluating at Boolean `g x = sgn (f x)` kills `J(g) = 0`, absorbs `negMulLog (f̂(∅)²) ≤ Var(g)`
into `(3 + 2 log A) Var(g)` (`3 + 2 log A ≥ 3 ≥ 1`), and converts nats to bits to give
`spectralEntropy f ≤ (A · c / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R22

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Level-`≤ D` `(*)` & Soft-`A` Orlicz–Hodge Package, proved in
`R22.H1`)**: arbitrary-degree level-`≤ D` Entropic Dirichlet inequality with zero `D`-factor on `J`,
bounded-degree Orlicz dual bound, and exact Soft-`A` Orlicz–Hodge primal–dual equivalence plus weak
duality. -/
def H1 : Prop :=
  let fh {n} (f : (Fin n → Bool) → ℝ) S := (1 / (2 : ℝ) ^ n) * ∑ x, f x * ∏ i ∈ S, sgn (x i)
  let di {n} (f : (Fin n → Bool) → ℝ) i x :=
    (f (Function.update x i false) - f (Function.update x i true)) / 2
  let J {n} (f : (Fin n → Bool) → ℝ) :=
    ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, Real.negMulLog (di f i x ^ 2)
  let E {n} (f : (Fin n → Bool) → ℝ) := ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, di f i x ^ 2
  let cs (c s : ℝ) := sSup {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + c * t ^ 2)}
  (∀ n D (η : ℝ), 1 ≤ D → 0 < η → η ≤ 1 → ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
    (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) ≤
      Real.exp η * J f + (Real.exp η * (2 * (D : ℝ) / η + 2) + 1) * E f) ∧
  (∀ n D (η : ℝ), 1 ≤ D → 0 < η → η ≤ 1 → ∀ ψ f : (Fin n → Bool) → ℝ,
    fh ψ ∅ = 0 → (∀ S, D < S.card → fh ψ S = 0) → (∀ x, |f x| ≤ 1) →
    (1 / (2 : ℝ) ^ n) * ∑ x, f x * ψ x - (J f + (2 * (D : ℝ) / η + 6) * E f) ≤
      Real.exp η * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S)) ∧
  (∀ n (A c : ℝ), 1 ≤ A → 3 ≤ c →
    ((∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
        (3 + 2 * Real.log A) * ((1 / (2 : ℝ) ^ n) * ∑ x, f x ^ 2 - fh f ∅ ^ 2) ≤
        A * J f + A * c * E f) ↔
     (∀ ψ f : (Fin n → Bool) → ℝ, fh ψ ∅ = 0 → (∀ x, |f x| ≤ 1) →
      (1 / (2 : ℝ) ^ n) * ∑ x, f x * ψ x - (J f + c * E f) ≤
        A * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S))) ∧
    (∀ (ψ u : (Fin n → Bool) → ℝ) (H : Fin n → (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → ℝ),
      (∀ x, (∑ i, (H i x - H i (Function.update x i (!(x i)))) / 2) + u x = ψ x) →
      (∀ x, |f x| ≤ 1) →
      (1 / (2 : ℝ) ^ n) * ∑ x, f x * ψ x - (J f + c * E f) ≤
        (1 / (2 : ℝ) ^ n) * ∑ x, |u x| + ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, cs c (H i x)))

/-- **Hypothesis 2 (Degree-Free Soft-`A` `Φ*`-Orlicz–Hodge Dual Conjecture)**:
there exist universal constants `A ≥ 1` and `c ≥ 3` such that every mean-zero `ψ` admits a flow
`H` and residual `u` with `div H + u = ψ` and Orlicz–Hodge cost `≤ A · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`. -/
def H2 : Prop :=
  let fh {n} (f : (Fin n → Bool) → ℝ) S := (1 / (2 : ℝ) ^ n) * ∑ x, f x * ∏ i ∈ S, sgn (x i)
  let cs (c s : ℝ) := sSup {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + c * t ^ 2)}
  ∃ A c : ℝ, 1 ≤ A ∧ 3 ≤ c ∧ ∀ n (ψ : (Fin n → Bool) → ℝ), fh ψ ∅ = 0 →
    ∃ (H : Fin n → (Fin n → Bool) → ℝ) (u : (Fin n → Bool) → ℝ),
      (∀ x, (∑ i, (H i x - H i (Function.update x i (!(x i)))) / 2) + u x = ψ x) ∧
      (1 / (2 : ℝ) ^ n) * ∑ x, |u x| + ∑ i, (1 / (2 : ℝ) ^ n) * ∑ x, cs c (H i x) ≤
        A * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S)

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
  · subst hxy; rw [if_pos rfl]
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

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hdual⟩ := h2
  refine ⟨A * c / Real.log 2, fun n f => ?_⟩
  obtain ⟨hiff, hweak⟩ := h1.2.2 n A c hA hc
  have hprimal := hiff.mpr fun ψ g hψ0 hg => by
    obtain ⟨H, u, hdiv, hcost⟩ := hdual n ψ hψ0
    exact (hweak ψ u H g hdiv hg).trans hcost
  let g : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by simp only [g, sgn]; cases f x <;> norm_num
  have hbound := hprimal g hgb
  have hJ0 : (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      Real.negMulLog (((g (Function.update x i false) -
        g (Function.update x i true)) / 2) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    have hv : ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 = 0 ∨
        ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2 = 1 := by
      simp only [g, sgn]
      cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> norm_num
    rcases hv with h | h <;> simp [h]
  have hE : (∑ i : Fin n, (1 / (2 : ℝ) ^ n) * ∑ x,
      ((g (Function.update x i false) - g (Function.update x i true)) / 2) ^ 2) =
      totalInfluence f := dirE_eq_totalInfluence f
  have hg2 : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x ^ 2 = 1 := by
    have h1x : ∑ x : Fin n → Bool, g x ^ 2 = (2 : ℝ) ^ n := by simp [g, sgn_sq]
    rw [h1x]; exact one_div_mul_cancel (by positivity)
  have hvar_nn : 0 ≤ 1 - fourier f ∅ ^ 2 := by
    have hp := parseval_real g
    rw [hg2] at hp
    have hs : fourier f ∅ ^ 2 ≤ ∑ S : Finset (Fin n), fourier f S ^ 2 :=
      Finset.single_le_sum (f := fun S : Finset (Fin n) => fourier f S ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)
    have hpe : ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
      simpa [S_wpc_entropy_influence_conjecture.fourier, g] using hp
    linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hempty : Real.negMulLog (fourier f ∅ ^ 2) ≤ (3 + 2 * Real.log A) * (1 - fourier f ∅ ^ 2) := by
    have := negMulLog_le_one_sub (sq_nonneg (fourier f ∅))
    nlinarith
  have htot_nat : Real.negMulLog (fourier f ∅ ^ 2) +
      (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) ≤
      A * c * totalInfluence f := by
    simp only [hJ0, mul_zero, zero_add, hE, hg2] at hbound
    change (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) +
      (3 + 2 * Real.log A) * (1 - fourier f ∅ ^ 2) ≤ A * c * totalInfluence f at hbound
    linarith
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
    unfold Real.logb Real.negMulLog
    rw [one_div, Real.log_inv]; ring
  rw [hconv, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right htot_nat hlog2.le

end OMA.R_wpc_entropy_influence_conjecture_R22
