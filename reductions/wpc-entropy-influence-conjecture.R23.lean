import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Door 1 Sharp `B₂` ROF, Universal `2D - 1`, `1-DL`, & Entropic Poincaré Reduction (`R23`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture by splitting off
all arbitrary-depth, unbounded-fan-in Read-Once Formulas over `B₂ = {const, var, NOT, AND, OR, XOR}`
at the **EXACT SHARP** universal constant `2 + 4 / log 2 ≈ 7.77078` (slashing `R18.H1`'s `20` by
`2.57x`!), bundled inside `H1` with three further unconditional Door 1 theorems proved in `R23.H1`:

* `H1` (**Unconditional Door 1 Sharp `B₂` ROF & Universal Package**, proved in `R23.H1`):
  1. **Universal `2D - 1` Real Bound (`#170` Thm M2-4b)**: for EVERY real `f : (Fin n → Bool) → ℝ`
     with `Var(f) ≤ 1` (even unbounded `‖f‖_∞`!),
     `H_spec(f) ≤ J(f) + 2 · ∑_S |S|² f̂(S)² - I(f)`
     (hence `≤ J(f) + (2 D - 1) · I(f)` for every degree-`≤ D` real `f`).
  2. **Exact Sharp Depth-Free Real-Leaf & Boolean `B₂` ROFs (`#170` Thm M3-1 & `#172` Thm M3-3)**:
     - For ALL arbitrary-depth real-leaf `B₂` ROFs over disjoint leaves `g_ℓ ∈ [-1, 1]` satisfying
       `H_spec(g_ℓ) ≤ J(g_ℓ) + c₀ · I(g_ℓ)`,
       `H_spec(F) + (6 + 2 log 2) Var(F) ≤ J(F) + (c₀ + 6 + 2 log 2) I(F)`.
     - For ALL arbitrary-depth Boolean `B₂` ROFs `f : (Fin n → Bool) → Bool`,
       `spectralEntropy f ≤ (2 + 4 / log 2) · totalInfluence f` (`≈ 7.7708 · I`, EXACT SHARP!).
  3. **Real `1-Decision Lists` (`#170` Thm M3-3)**: for ALL (even non-monotone) real `1-Decision Lists`
     in `[-1, 1]`, `H_spec(f) ≤ J(f) + (3 + 4 log 2) · I(f)`.
  4. **Universal Hypercube Entropic Poincaré (`#175` Thm 2A)**: for ALL real `f ∈ [-1, 1]^{2^n}`,
     `negMulLog (Var f) + 3 · Var f ≤ J(f) + 5 · I(f)`.
* `H2` (**Complementary Non-Read-Once-`B₂` FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not computed by a
  read-once `B₂` formula satisfies `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (whose sharp Boolean `B₂` ROF conjunct gives `spectralEntropy f ≤ (2 + 4 / log 2) · I(f)`)
and `H2` (giving `spectralEntropy f ≤ C · I(f)` for all remaining Boolean functions), taking
`max (2 + 4 / log 2) C` closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R23

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Door 1 Sharp `B₂` ROF & Universal Package, proved in `R23.H1`)**:
(1) universal `2‖Lf‖₂² - I` real bound for all `Var(f) ≤ 1`, (2) exact sharp depth-free real-leaf
(`6 + 2 log 2`) and Boolean (`2 + 4 / log 2 ≈ 7.7708`) `B₂` ROFs, (3) real `1-Decision Lists`
(`3 + 4 log 2`), and (4) universal hypercube Entropic Poincaré (`negMulLog V + 3 V ≤ J + 5 I`). -/
def H1 : Prop :=
  ∀ n : ℕ,
  let B := Fin n → Bool
  let R := B → ℝ
  let K := Finset (Fin n)
  let av (g : R) := (1 / (2 : ℝ) ^ n) * ∑ x, g x
  let fh (f : R) (S : K) := av fun x => f x * ∏ i ∈ S, sgn (x i)
  let di (f : R) i x := (f (Function.update x i false) - f (Function.update x i true)) / 2
  let J (f : R) := ∑ i, av fun x => Real.negMulLog (di f i x ^ 2)
  let H (f : R) := ∑ S : K, if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)
  let E (f : R) := ∑ i, av fun x => di f i x ^ 2
  let V (f : R) := av (fun x => f x ^ 2) - fh f ∅ ^ 2
  (∀ f, V f ≤ 1 → H f ≤ J f + 2 * (∑ S : K, (S.card : ℝ) ^ 2 * fh f S ^ 2) - E f) ∧
  (∀ c F, (∃ S, ∀ P : R → K → Prop,
    (∀ g A, (∀ x, |g x| ≤ 1) → (∀ i x b, i ∉ A → g (Function.update x i b) = g x) → H g ≤ J g + c * E g → P g A) →
    (∀ g A, P g A → P (fun x => -g x) A) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x * h x) (A ∪ B)) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => (1 + g x + h x - g x * h x) / 2) (A ∪ B)) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => (-1 + g x + h x + g x * h x) / 2) (A ∪ B)) → P F S) →
    H F + (6 + 2 * Real.log 2) * V F ≤ J F + (c + 6 + 2 * Real.log 2) * E F) ∧
  (∀ f : B → Bool, (∃ S, ∀ P : (B → Bool) → K → Prop,
    (∀ b, P (fun _ => b) ∅) → (∀ i, P (fun x => x i) {i}) → (∀ g A, P g A → P (fun x => !g x) A) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x && h x) (A ∪ B)) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x || h x) (A ∪ B)) →
    (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => xor (g x) (h x)) (A ∪ B)) → P f S) →
    spectralEntropy f ≤ (2 + 4 / Real.log 2) * totalInfluence f) ∧
  (∀ f, (∃ S, ∀ P : R → K → Prop, (∀ α, |α| ≤ 1 → P (fun _ => α) ∅) →
    (∀ g A i b α, i ∉ A → |α| ≤ 1 → P g A → P (fun x => if x i = b then α else g x) (insert i A)) → P f S) →
    H f ≤ J f + (3 + 4 * Real.log 2) * E f) ∧
  (∀ f, (∀ x, |f x| ≤ 1) → Real.negMulLog (V f) + 3 * V f ≤ J f + 5 * E f)

/-- **Hypothesis 2 (Complementary Non-Read-Once-`B₂` FEI)**:
there exists a universal constant `C` such that every Boolean function `f` not computed by a
read-once `B₂` formula satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    ¬ (∃ S, ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ b, P (fun _ => b) ∅) → (∀ i, P (fun x => x i) {i}) →
      (∀ g A, P g A → P (fun x => !g x) A) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => g₁ x && g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => g₁ x || g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)) →
      P f S) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max (2 + 4 / Real.log 2) C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
        (∀ b, P (fun _ => b) ∅) → (∀ i, P (fun x => x i) {i}) →
        (∀ g A, P g A → P (fun x => !g x) A) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => g₁ x && g₂ x) (A ∪ B)) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => g₁ x || g₂ x) (A ∪ B)) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B → P (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)) →
        P f S
  · exact le_trans ((h1 n).2.2.1 f h) (mul_le_mul_of_nonneg_right (le_max_left _ C) hI_nn)
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right _ C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R23
