import Mathlib

namespace OMA.S_g_average_case_np_from_p_neq_np

/-- A probability distribution on a finite instance domain `α`. -/
def IsDist {α : Type*} [Fintype α] (D : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ D x) ∧ ∑ x : α, D x = 1

/-- Uniform probability distribution on `Fin n`. -/
noncomputable def unifDist (n : ℕ) : Fin n → ℝ :=
  fun _ => (1 : ℝ) / (n : ℝ)

/-- Distributional error rate `Pr_{x ~ D}[A x ≠ L x]` of a heuristic `A` against target `L`. -/
def errRate {α β : Type*} [Fintype α] [DecidableEq β] (D : α → ℝ) (L A : α → β) : ℝ :=
  ∑ x : α, if A x ≠ L x then D x else 0

/-- Expected distributional error rate of a randomized heuristic `R : Ω → α → β` over uniform
random coins `ω : Ω`. -/
noncomputable def avgErrRate {α β Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq β]
    (D : α → ℝ) (L : α → β) (R : Ω → α → β) : ℝ :=
  (∑ ω : Ω, errRate D L (R ω)) / (Fintype.card Ω : ℝ)

/-- Levin-style `c`-dominated many-one distributional reduction from `(L₁, D₁)` to `(L₂, D₂)`. -/
def IsDomReduction {α β γ : Type*} [Fintype α] [DecidableEq β]
    (c : ℝ) (D₁ : α → ℝ) (D₂ : β → ℝ) (L₁ : α → γ) (L₂ : β → γ) (f : α → β) : Prop :=
  0 ≤ c ∧
  (∀ x : α, L₁ x = L₂ (f x)) ∧
  (∀ y : β, (∑ x : α, if f x = y then D₁ x else 0) ≤ c * D₂ y)

/-- Two-query multiplicative random self-reduction `r ↦ A (x * r) * (A r)⁻¹` on a group `G`. -/
def rsrQuery {G H : Type*} [Mul G] [Group H] (A : G → H) (x r : G) : H :=
  A (x * r) * (A r)⁻¹

/-- Number of inputs on which `A` disagrees with `f`. -/
def errCard {G H : Type*} [Fintype G] [DecidableEq H] (f A : G → H) : ℕ :=
  (Finset.univ.filter (fun g : G => A g ≠ f g)).card

/-- A randomized non-adaptive `q`-query reduction `Q : Ω → Fin q → α` is `c`-smooth with respect
to `D` if every query coordinate's marginal distribution is dominated by `c * D`. -/
def IsSmoothQuery {α Ω : Type*} [Fintype Ω] [DecidableEq α] {q : ℕ}
    (c : ℝ) (D : α → ℝ) (Q : Ω → Fin q → α) : Prop :=
  ∀ (i : Fin q) (y : α),
    ((Finset.univ.filter (fun ω : Ω => Q ω i = y)).card : ℝ) / (Fintype.card Ω : ℝ) ≤ c * D y

/-- Execution of a randomized non-adaptive `q`-query reduction `(Q, dec)` with oracle `O`. -/
def runRed {α Ω : Type*} {q : ℕ}
    (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool) (O : α → Bool) (ω : Ω) : Bool :=
  dec ω (fun i => O (Q ω i))

/-- Probability over coins `ω : Ω` that `(Q, dec)` outputs different bits under `O₁` vs `O₂`. -/
noncomputable def disagreeProb {α Ω : Type*} [Fintype Ω] {q : ℕ}
    (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool) (O₁ O₂ : α → Bool) : ℝ :=
  ((Finset.univ.filter (fun ω : Ω => runRed Q dec O₁ ω ≠ runRed Q dec O₂ ω)).card : ℝ) /
    (Fintype.card Ω : ℝ)

/-- Acceptance probability over coins `ω : Ω` of `(Q, dec)` with oracle `O`. -/
noncomputable def accProb {α Ω : Type*} [Fintype Ω] {q : ℕ}
    (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool) (O : α → Bool) : ℝ :=
  ((Finset.univ.filter (fun ω : Ω => runRed Q dec O ω = true)).card : ℝ) /
    (Fintype.card Ω : ℝ)

/-- Core structural and barrier theorems for average-case NP hardness from worst-case
assumptions (`g-average-case-np-from-p-neq-np`):
1. **Levin Distributional Reduction Transfer & Yao/Adleman Heuristic Derandomization**:
   Any `c`-dominated many-one reduction `f` from `(L₁, D₁)` to `(L₂, D₂)` transfers any heuristic
   `B` for `(L₂, D₂)` into `B ∘ f` with `errRate D₁ L₁ (B ∘ f) ≤ c * errRate D₂ L₂ B`; and every
   randomized heuristic `R` over a nonempty finite coin space `Ω` has a fixed coin `ω` whose
   deterministic error rate is at most `avgErrRate D L R`.
2. **Worst-Case vs. Average-Case Gap on Sparse Hard Sets**:
   If `L` agrees with `E` outside a subset `H`, then `errRate D L E ≤ ∑ x ∈ H, D x`; in
   particular, for every `n ≥ 1`, there exist distinct Boolean predicates `L ≠ E` on `Fin n`
   (worst-case separated) whose uniform average-case error is `1 / n`.
3. **Exact Worst-Case-to-Average-Case Reduction via Group Random Self-Reducibility**:
   For every homomorphism `f : G →* H` between finite groups and every heuristic `A : G → H`,
   the 2-query random self-reduction `r ↦ A (x * r) * (A r)⁻¹` errs on at most `2 * errCard f A`
   random masks `r` for EVERY worst-case input `x : G`; if `4 * errCard f A < |G|`, strict
   majority over `r : G` recovers `f x` with zero worst-case error.
4. **Bogdanov–Trevisan Smooth Non-Adaptive Query Transfer & Indistinguishability Barrier**:
   For any `c`-smooth non-adaptive `q`-query reduction `(Q, dec)` with respect to `D`:
   `disagreeProb Q dec O₁ O₂ ≤ q * c * errRate D O₁ O₂` and
   `|accProb Q dec O₁ - accProb Q dec O₂| ≤ disagreeProb Q dec O₁ O₂`; consequently, if
   `q * c * errRate D O₁ O₂ < 1 / 2`, no `c`-smooth `q`-query reduction can distinguish `O₁`
   from `O₂` with two-sided error `≤ 1 / 4` (`accProb O₁ ≥ 3 / 4` and `accProb O₂ ≤ 1 / 4`). -/
theorem main :
    (∀ (α β γ : Type) [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
      (c : ℝ) (D₁ : α → ℝ) (D₂ : β → ℝ) (L₁ : α → γ) (L₂ : β → γ) (f : α → β) (B : β → γ),
      IsDomReduction c D₁ D₂ L₁ L₂ f →
      errRate D₁ L₁ (B ∘ f) ≤ c * errRate D₂ L₂ B) ∧
    (∀ (α β Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq β]
      (D : α → ℝ) (L : α → β) (R : Ω → α → β),
      ∃ ω : Ω, errRate D L (R ω) ≤ avgErrRate D L R) ∧
    ((∀ (α β : Type) [Fintype α] [DecidableEq β]
        (D : α → ℝ) (L E : α → β) (H : Finset α),
        (∀ x : α, 0 ≤ D x) → (∀ x : α, x ∉ H → L x = E x) →
        errRate D L E ≤ ∑ x ∈ H, D x) ∧
      (∀ (n : ℕ), 1 ≤ n →
        IsDist (unifDist n) ∧
        ∃ (L E : Fin n → Bool), L ≠ E ∧ errRate (unifDist n) L E = 1 / (n : ℝ))) ∧
    (∀ (G H : Type) [Fintype G] [Group G] [Group H] [DecidableEq H]
      (f : G →* H) (A : G → H),
      (∀ x : G, (Finset.univ.filter (fun r : G => rsrQuery A x r ≠ f x)).card ≤
        2 * errCard f A) ∧
      (4 * errCard f A < Fintype.card G →
        ∀ x : G, Fintype.card G <
          2 * (Finset.univ.filter (fun r : G => rsrQuery A x r = f x)).card)) ∧
    (∀ (α Ω : Type) [Fintype α] [Fintype Ω] [Nonempty Ω] [DecidableEq α]
      (q : ℕ) (c : ℝ) (D : α → ℝ) (Q : Ω → Fin q → α) (dec : Ω → (Fin q → Bool) → Bool)
      (O₁ O₂ : α → Bool),
      0 ≤ c → (∀ x : α, 0 ≤ D x) → IsSmoothQuery c D Q →
      disagreeProb Q dec O₁ O₂ ≤ (q : ℝ) * c * errRate D O₁ O₂ ∧
      |accProb Q dec O₁ - accProb Q dec O₂| ≤ disagreeProb Q dec O₁ O₂ ∧
      ((q : ℝ) * c * errRate D O₁ O₂ < 1 / 2 →
        ¬ (3 / 4 ≤ accProb Q dec O₁ ∧ accProb Q dec O₂ ≤ 1 / 4))) := by
  sorry

end OMA.S_g_average_case_np_from_p_neq_np
