import Mathlib

/-!
# Simple linear asymptotics for leaving time of particle in open-boundary TASEP

Source: https://mathoverflow.net/questions/463426

We formalize the complete chain of inequalities resolving the open-boundary TASEP
linear leaving-time bound at entry rate `α = 1` (following the monotonicity + Rost LPP
proof):
1. Open-boundary TASEP on `n` cells (`0, ..., n - 1`) with arbitrary entry, jump, and exit
   clock rings: attractiveness (order preservation `η₁ ≤ η₂ → η₁' ≤ η₂'`) and Romik's
   tagged-particle monotonicity lemma (`X_{n,k} ≤ Y_n`), proving that under the basic
   coupling every entering particle is always at least as far right as (and exits no later
   than) the particle at cell `0` in the all-full initial configuration.
2. Open-boundary vs. infinite-lattice step-initial-condition TASEP monotonicity (`Y_n ≤ Z_n`):
   under the basic coupling, whenever the tagged particle in step-IC TASEP on `ℕ` reaches
   position `≥ n`, the tagged particle in the all-full open-boundary TASEP has already exited.
3. Exact Last-Passage Percolation (LPP) `G(m, n)` representation of step-IC TASEP departure
   times: `G(m, n)` equals the maximum of `pathWeight w π` over all `Nat.choose (m + n) m`
   up-right lattice paths from `(0, 0)` to `(m, n)`.
4. Quantitative linear-time exponential tail bound for i.i.d. `Exp(1)` LPP at entry rate
   `α = 1`: for every `n ≥ 1`, the Cramér–Chernoff union bound over all
   `Nat.choose (2 * (n - 1)) (n - 1)` paths of length `2n - 1` at threshold `6n` satisfies
   `choose (2(n - 1)) (n - 1) * 2^(2n - 1) * exp(-3n) ≤ (1/8) * (4/5)^n`, together with
   Rost's exact limit shape `Ψ(x, y) = (√x + √y)²` giving `Ψ(1, 1) = 4`.
-/

namespace OMA.S_mo_463426

/-- Pointwise dominance `η₁ ≤ η₂` on finite TASEP configurations (`Fin n → Bool`). -/
def configLe {n : ℕ} (η₁ η₂ : Fin n → Bool) : Prop :=
  ∀ i : Fin n, η₁ i = true → η₂ i = true

/-- One step of the open-boundary TASEP on `Fin n`:
`none` = entry clock at cell `0`; `some i` = rate-1 clock at cell `i`
(hop `i → i + 1` if `i + 1 < n` and target empty; exit if `i + 1 = n`). -/
def tasepOpenStep {n : ℕ} (ev : Option (Fin n)) (η : Fin n → Bool) : Fin n → Bool :=
  match ev with
  | none => fun j => if j.1 = 0 then true else η j
  | some i =>
    if h : i.1 + 1 < n then
      if η i = true ∧ η ⟨i.1 + 1, h⟩ = false then
        fun j => if j = i then false else if j = ⟨i.1 + 1, h⟩ then true else η j
      else η
    else
      fun j => if j = i then false else η j

/-- Tagged-particle position update under `ev` (position `n` denotes exited). -/
def tasepOpenPosStep {n : ℕ} (ev : Option (Fin n)) (η : Fin n → Bool) (p : ℕ) : ℕ :=
  match ev with
  | none => p
  | some i =>
    if p = i.1 then
      if h : i.1 + 1 < n then
        if η i = true ∧ η ⟨i.1 + 1, h⟩ = false then i.1 + 1 else p
      else
        if η i = true then n else p
    else p

/-- Run a sequence of clock events on a tagged open-boundary TASEP state `(η, p)`. -/
def tasepOpenRun {n : ℕ} : List (Option (Fin n)) → (Fin n → Bool) × ℕ → (Fin n → Bool) × ℕ
  | [], st => st
  | ev :: rest, (η, p) => tasepOpenRun rest (tasepOpenStep ev η, tasepOpenPosStep ev η p)

/-- All-full initial configuration on `Fin n` (upper bound `Y_n`). -/
def fullConfig (n : ℕ) : Fin n → Bool := fun _ => true

/-- One step of the infinite-lattice TASEP on `ℕ` when cell `i` rings. -/
def tasepInfStep (i : ℕ) (η : ℕ → Bool) : ℕ → Bool :=
  if η i = true ∧ η (i + 1) = false then
    fun j => if j = i then false else if j = i + 1 then true else η j
  else η

/-- Tagged-particle position update in the infinite-lattice TASEP on `ℕ`. -/
def tasepInfPosStep (i : ℕ) (η : ℕ → Bool) (p : ℕ) : ℕ :=
  if p = i ∧ η i = true ∧ η (i + 1) = false then i + 1 else p

/-- Run a sequence of cell-ring events on a tagged infinite-lattice TASEP state `(η, p)`. -/
def tasepInfRun : List ℕ → (ℕ → Bool) × ℕ → (ℕ → Bool) × ℕ
  | [], st => st
  | i :: rest, (η, p) => tasepInfRun rest (tasepInfStep i η, tasepInfPosStep i η p)

/-- Step initial condition on `ℕ`: cells `< n` occupied, cells `≥ n` empty. -/
def stepIC (n : ℕ) : ℕ → Bool := fun i => decide (i < n)

/-- Project a list of `ℕ` clock rings to open-boundary events on `Fin n` (ignoring rings `≥ n`). -/
def restrictEvents (n : ℕ) : List ℕ → List (Option (Fin n))
  | [] => []
  | i :: rest =>
    if h : i < n then some ⟨i, h⟩ :: restrictEvents n rest
    else restrictEvents n rest

/-- Last-passage percolation (LPP) time `G(m, n)` for a weight array `w : ℕ × ℕ → ℝ`. -/
noncomputable def lpp (w : ℕ × ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => w (0, 0)
  | m + 1, 0 => lpp w m 0 + w (m + 1, 0)
  | 0, n + 1 => lpp w 0 n + w (0, n + 1)
  | m + 1, n + 1 => max (lpp w m (n + 1)) (lpp w (m + 1) n) + w (m + 1, n + 1)

/-- Finite set of all up-right lattice paths from `(0, 0)` to `(m, n)`, encoded in
reverse step order (`false` = right step, `true` = up step). -/
def upRightPaths : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | m + 1, 0 => (upRightPaths m 0).image (false :: ·)
  | 0, n + 1 => (upRightPaths 0 n).image (true :: ·)
  | m + 1, n + 1 =>
    (upRightPaths m (n + 1)).image (false :: ·) ∪ (upRightPaths (m + 1) n).image (true :: ·)

/-- Total vertex weight along a reverse-encoded up-right lattice path from `(0, 0)`. -/
def pathWeight (w : ℕ × ℕ → ℝ) : List Bool → ℝ
  | [] => w (0, 0)
  | b :: rest => w ((b :: rest).count false, (b :: rest).count true) + pathWeight w rest

/-- Rost's hydrodynamic LPP limit shape `Ψ(x, y) = (√x + √y)²`. -/
noncomputable def rostShape (x y : ℝ) : ℝ :=
  (Real.sqrt x + Real.sqrt y) ^ 2

/-- Open-boundary TASEP attractiveness, Romik's tagged-particle monotonicity (`X_{n,k} ≤ Y_n`),
open-to-step-IC monotonicity (`Y_n ≤ Z_n`), exact LPP up-right path max representation and
path count, and the explicit exponentially decaying Cramér–Chernoff linear-time tail bound
at entry rate `α = 1`. -/
theorem main :
    (∀ (n : ℕ) (events : List (Option (Fin n))) (η₁ η₂ : Fin n → Bool) (p₁ p₂ : ℕ),
      configLe η₁ η₂ →
      configLe (tasepOpenRun events (η₁, p₁)).1 (tasepOpenRun events (η₂, p₂)).1) ∧
    (∀ (n : ℕ) (hn : 0 < n) (events : List (Option (Fin n))) (η : Fin n → Bool),
      η ⟨0, hn⟩ = true →
      (tasepOpenRun events (fullConfig n, 0)).2 ≤ (tasepOpenRun events (η, 0)).2 ∧
      ((tasepOpenRun events (fullConfig n, 0)).2 = n → (tasepOpenRun events (η, 0)).2 = n)) ∧
    (∀ (n : ℕ) (hn : 0 < n) (events : List ℕ),
      min (tasepInfRun events (stepIC n, 0)).2 n ≤
        (tasepOpenRun (restrictEvents n events) (fullConfig n, 0)).2 ∧
      (n ≤ (tasepInfRun events (stepIC n, 0)).2 →
        (tasepOpenRun (restrictEvents n events) (fullConfig n, 0)).2 = n)) ∧
    (∀ (w : ℕ × ℕ → ℝ) (m n : ℕ),
      (upRightPaths m n).card = Nat.choose (m + n) m ∧
      (∀ π ∈ upRightPaths m n, π.length = m + n ∧ pathWeight w π ≤ lpp w m n) ∧
      (∃ π ∈ upRightPaths m n, pathWeight w π = lpp w m n)) ∧
    ((∀ n : ℕ, 1 ≤ n →
        (Nat.choose (2 * (n - 1)) (n - 1) : ℝ) * (2 : ℝ) ^ (2 * n - 1) *
          Real.exp (-3 * (n : ℝ)) ≤ (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ n) ∧
      rostShape 1 1 = 4) := by
  sorry

end OMA.S_mo_463426
