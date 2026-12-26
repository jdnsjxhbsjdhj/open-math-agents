import Mathlib

namespace OMA.S_b2_ordos_057

open scoped BigOperators

/-- A Restricted Santa Claus (max-min fair allocation) instance with finite players `P`,
finite resources `R`, non-negative resource values `v`, and acceptability relation `desire`. -/
structure SantaClausInstance (P R : Type*) [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R] where
  v : R → ℝ
  v_nonneg : ∀ r, 0 ≤ v r
  desire : P → R → Bool

/-- An integral allocation assigns each resource to at most one player. -/
abbrev Allocation (P R : Type*) := R → Option P

/-- Bundle value received by player `p` under integral allocation `alloc`. -/
def bundleVal {P R : Type*} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (inst : SantaClausInstance P R) (alloc : Allocation P R) (p : P) : ℝ :=
  ∑ r : R, if alloc r = some p ∧ inst.desire p r = true then inst.v r else 0

/-- An integral allocation achieves max-min value at least `T`. -/
def AchievesIntegral {P R : Type*} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (inst : SantaClausInstance P R) (alloc : Allocation P R) (T : ℝ) : Prop :=
  ∀ p : P, T ≤ bundleVal inst alloc p

/-- Feasibility of the Bansal–Sviridenko Configuration LP at target `T`:
each player `p` is assigned a probability distribution `x p` over acceptable configurations
`C ⊆ R_p` of value at least `T`, such that each resource `r` has total fractional usage `≤ 1`. -/
def ConfigLPFeasible {P R : Type*} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (inst : SantaClausInstance P R) (T : ℝ) : Prop :=
  ∃ x : P → Finset R → ℝ,
    (∀ p C, 0 ≤ x p C) ∧
    (∀ p C, x p C ≠ 0 → (∀ r ∈ C, inst.desire p r = true) ∧ T ≤ ∑ r ∈ C, inst.v r) ∧
    (∀ p : P, ∑ C : Finset R, x p C = 1) ∧
    (∀ r : R, ∑ p : P, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C ≤ 1)

/-- Explicit 6-player, 9-resource `K₃ ⊔ K₃` Restricted Santa Claus instance witnessing the exact
factor-2 Configuration LP integrality gap:
- Resources `0, 1, 2` are big items (value `2`) shared by pairs `{0,1}`, `{2,3}`, `{4,5}`.
- Resources `3, 4, 5` are small items (value `1`) forming triangle `{0,2,4}`.
- Resources `6, 7, 8` are small items (value `1`) forming triangle `{1,3,5}`. -/
def gapDesire (p : Fin 6) (r : Fin 9) : Bool :=
  match r.val with
  | 0 => p.val == 0 || p.val == 1
  | 1 => p.val == 2 || p.val == 3
  | 2 => p.val == 4 || p.val == 5
  | 3 => p.val == 0 || p.val == 2
  | 4 => p.val == 2 || p.val == 4
  | 5 => p.val == 4 || p.val == 0
  | 6 => p.val == 1 || p.val == 3
  | 7 => p.val == 3 || p.val == 5
  | 8 => p.val == 5 || p.val == 1
  | _ => false

def gapVal (r : Fin 9) : ℝ :=
  if r.val < 3 then 2 else 1

def gapInstance : SantaClausInstance (Fin 6) (Fin 9) where
  v := gapVal
  v_nonneg := by intro r; unfold gapVal; split_ifs <;> norm_num
  desire := gapDesire

/-- Pick a player in `Fin m` (`m ≥ 1`) with minimum current load `load : Fin m → ℝ`. -/
noncomputable def argminLoad {m : ℕ} (hm : 1 ≤ m) (load : Fin m → ℝ) : Fin m :=
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Classical.choose (Finite.exists_min load)

/-- Sequential min-load greedy algorithm processing the first `k` resources `0, ..., k - 1`
(assigning each resource to a player with minimum current load). -/
noncomputable def greedyPrefix {m n : ℕ} (hm : 1 ≤ m) (v : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → (Allocation (Fin m) (Fin n) × (Fin m → ℝ))
  | 0, _ => (fun _ => none, fun _ => 0)
  | k + 1, hk =>
    let prev := greedyPrefix hm v k (Nat.le_of_succ_le hk)
    let r : Fin n := ⟨k, hk⟩
    let pStar := argminLoad hm prev.2
    (fun s => if s = r then some pStar else prev.1 s,
     fun p => if p = pStar then prev.2 p + v r else prev.2 p)

/-- Explicit polynomial-time `O(m · n)` min-load greedy allocation for `Fin m` players and
`Fin n` resources. -/
noncomputable def greedyMinAlloc {m n : ℕ} (hm : 1 ≤ m) (v : Fin n → ℝ) :
    Allocation (Fin m) (Fin n) :=
  (greedyPrefix hm v n le_rfl).1

/-- Core structural, integrality-gap, and algorithmic theorems for Restricted Santa Claus
(`b2-ordos-057`):
1. **Configuration LP Weak Duality & Generalized Hall Subset-Demand Upper Bound**:
   - Every integral allocation achieving `T` yields a feasible Configuration LP solution at `T`.
   - Whenever `ConfigLPFeasible inst T` holds, every player subset `S : Finset P` satisfies
     `S.card * T ≤ ∑ r ∈ N(S), inst.v r`, where `N(S) = {r | ∃ p ∈ S, inst.desire p r}`.
2. **Exact Configuration LP Integrality Gap of `2`**:
   On the explicit 6-player, 9-resource restricted instance `gapInstance`:
   - The Configuration LP is feasible at `T = 2` (`ConfigLPFeasible gapInstance 2`),
   - Integral value `1` is achievable (`∃ alloc, AchievesIntegral gapInstance alloc 1`),
   - NO integral allocation achieves any value `> 1` (`∀ alloc T, AchievesIntegral gapInstance alloc T → T ≤ 1`).
3. **Explicit Polynomial-Time Min-Load Greedy Algorithm (`greedyMinAlloc`)**:
   For every `m ≥ 1`, `n`, identical-desire instance `inst : SantaClausInstance (Fin m) (Fin n)`,
   and upper bound `M` on resource values (`∀ r, inst.v r ≤ M`):
   - **Pairwise Load-Spread Invariant**:
     `∀ p q : Fin m, bundleVal inst (greedyMinAlloc hm inst.v) q ≤ bundleVal inst (greedyMinAlloc hm inst.v) p + M`.
   - **Exact Additive Max-Min Bound**:
     `∀ p : Fin m, ∑ r : Fin n, inst.v r ≤ m * bundleVal inst (greedyMinAlloc hm inst.v) p + (m - 1) * M`.
   - **Exact `2`-Approximation Guarantee (Small-Item Regime)**:
     Whenever `ConfigLPFeasible inst T` holds and `∀ r, inst.v r ≤ T / 2`, the explicit algorithm
     `greedyMinAlloc hm inst.v` achieves `AchievesIntegral inst (greedyMinAlloc hm inst.v) (T / 2)`. -/
theorem main :
    (∀ (P R : Type) [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
      (inst : SantaClausInstance P R) (T : ℝ),
      (∀ alloc : Allocation P R, AchievesIntegral inst alloc T → ConfigLPFeasible inst T) ∧
      (ConfigLPFeasible inst T →
        ∀ S : Finset P,
          (S.card : ℝ) * T ≤
            ∑ r ∈ Finset.univ.filter (fun r : R => ∃ p ∈ S, inst.desire p r = true), inst.v r)) ∧
    (ConfigLPFeasible gapInstance 2 ∧
      (∃ alloc : Allocation (Fin 6) (Fin 9), AchievesIntegral gapInstance alloc 1) ∧
      (∀ alloc : Allocation (Fin 6) (Fin 9), ∀ T : ℝ,
        AchievesIntegral gapInstance alloc T → T ≤ 1)) ∧
    (∀ (m n : ℕ) (hm : 1 ≤ m) (inst : SantaClausInstance (Fin m) (Fin n)),
      (∀ p r, inst.desire p r = true) →
      (∀ M : ℝ, 0 ≤ M → (∀ r, inst.v r ≤ M) →
        (∀ p q : Fin m,
          bundleVal inst (greedyMinAlloc hm inst.v) q ≤
            bundleVal inst (greedyMinAlloc hm inst.v) p + M) ∧
        (∀ p : Fin m,
          ∑ r : Fin n, inst.v r ≤
            (m : ℝ) * bundleVal inst (greedyMinAlloc hm inst.v) p + ((m - 1 : ℕ) : ℝ) * M)) ∧
      (∀ T : ℝ, ConfigLPFeasible inst T → (∀ r, inst.v r ≤ T / 2) →
        AchievesIntegral inst (greedyMinAlloc hm inst.v) (T / 2))) := by
  sorry

end OMA.S_b2_ordos_057
