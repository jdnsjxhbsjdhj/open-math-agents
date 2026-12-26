import Mathlib

namespace OMA.S_ls_simulates_cp

/-- An integer linear inequality `∑ i, a i * x i + b ≥ 0` over `n` variables. -/
structure LinIneq (n : ℕ) where
  a : Fin n → ℤ
  b : ℤ

/-- A degree-at-most-2 integer polynomial inequality
`∑ i, ∑ j, q i j * x i * x j + ∑ i, a i * x i + b ≥ 0` over `n` variables. -/
structure QuadPoly (n : ℕ) where
  q : Fin n → Fin n → ℤ
  a : Fin n → ℤ
  b : ℤ

/-- Evaluates a linear form at an integer point `x`. -/
def LinIneq.eval {n : ℕ} (L : LinIneq n) (x : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, L.a i * x i) + L.b

/-- Evaluates a quadratic form at an integer point `x`. -/
def QuadPoly.eval {n : ℕ} (Q : QuadPoly n) (x : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, ∑ j : Fin n, Q.q i j * x i * x j) + (∑ i : Fin n, Q.a i * x i) + Q.b

/-- A point `x : Fin n → ℤ` is 0/1-valued. -/
def IsZeroOne {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = 1

/-- Boolean axiom `x_k ≥ 0`. -/
def varNonneg {n : ℕ} (k : Fin n) : LinIneq n :=
  ⟨fun i => if i = k then 1 else 0, 0⟩

/-- Boolean axiom `1 - x_k ≥ 0`. -/
def varLeOne {n : ℕ} (k : Fin n) : LinIneq n :=
  ⟨fun i => if i = k then -1 else 0, 1⟩

/-- Contradiction inequality `-1 ≥ 0`. -/
def negOneLin {n : ℕ} : LinIneq n :=
  ⟨fun _ => 0, -1⟩

/-- Non-negative integer scaling of a linear inequality. -/
def smulLin {n : ℕ} (c : ℕ) (L : LinIneq n) : LinIneq n :=
  ⟨fun i => (c : ℤ) * L.a i, (c : ℤ) * L.b⟩

/-- Sum of two linear inequalities. -/
def addLin {n : ℕ} (L₁ L₂ : LinIneq n) : LinIneq n :=
  ⟨fun i => L₁.a i + L₂.a i, L₁.b + L₂.b⟩

/-- Embedding of a linear inequality into degree-2 polynomials. -/
def ofLin {n : ℕ} (L : LinIneq n) : QuadPoly n :=
  ⟨fun _ _ => 0, L.a, L.b⟩

/-- Contradiction `-1 ≥ 0` as a quadratic inequality. -/
def negOneQuad {n : ℕ} : QuadPoly n :=
  ofLin negOneLin

/-- Boolean quadratic axiom `x_k^2 - x_k ≥ 0`. -/
def boolSqPos {n : ℕ} (k : Fin n) : QuadPoly n :=
  ⟨fun i j => if i = k ∧ j = k then 1 else 0, fun i => if i = k then -1 else 0, 0⟩

/-- Boolean quadratic axiom `x_k - x_k^2 ≥ 0`. -/
def boolSqNeg {n : ℕ} (k : Fin n) : QuadPoly n :=
  ⟨fun i j => if i = k ∧ j = k then -1 else 0, fun i => if i = k then 1 else 0, 0⟩

/-- Non-negative integer scaling of a quadratic inequality. -/
def smulQuad {n : ℕ} (c : ℕ) (Q : QuadPoly n) : QuadPoly n :=
  ⟨fun i j => (c : ℤ) * Q.q i j, fun i => (c : ℤ) * Q.a i, (c : ℤ) * Q.b⟩

/-- Sum of two quadratic inequalities. -/
def addQuad {n : ℕ} (Q₁ Q₂ : QuadPoly n) : QuadPoly n :=
  ⟨fun i j => Q₁.q i j + Q₂.q i j, fun i => Q₁.a i + Q₂.a i, Q₁.b + Q₂.b⟩

/-- LS lifting of a linear inequality `L` by `x_k`: produces `x_k * L(x) ≥ 0`. -/
def mulVar {n : ℕ} (k : Fin n) (L : LinIneq n) : QuadPoly n :=
  ⟨fun i j => if i = k then L.a j else 0, fun i => if i = k then L.b else 0, 0⟩

/-- LS lifting of a linear inequality `L` by `1 - x_k`: produces `(1 - x_k) * L(x) ≥ 0`. -/
def mulOneSubVar {n : ℕ} (k : Fin n) (L : LinIneq n) : QuadPoly n :=
  ⟨fun i j => if i = k then -L.a j else 0,
   fun i => L.a i - (if i = k then L.b else 0),
   L.b⟩

/-- Single valid line in a Cutting Planes (CP) derivation (axioms, non-negative linear
combinations, and Chvátal–Gomory division). -/
def CPLineValid {n : ℕ} (Φ : List (LinIneq n)) (prev : List (LinIneq n)) (L : LinIneq n) : Prop :=
  L ∈ Φ ∨
  (∃ k : Fin n, L = varNonneg k ∨ L = varLeOne k) ∨
  (∃ c₁ c₂ : ℕ, ∃ L₁ ∈ prev, ∃ L₂ ∈ prev, L = addLin (smulLin c₁ L₁) (smulLin c₂ L₂)) ∨
  (∃ d : ℕ, 0 < d ∧ ∃ L' ∈ prev,
    (∀ i, L'.a i = (d : ℤ) * L.a i) ∧ L.b = Int.ediv L'.b d)

/-- A valid Cutting Planes (CP) DAG proof (newest line at the head of the list). -/
def CPValid {n : ℕ} (Φ : List (LinIneq n)) : List (LinIneq n) → Prop
  | [] => True
  | L :: rest => CPValid Φ rest ∧ CPLineValid Φ rest L

/-- A Cutting Planes refutation of `Φ`. -/
def CPRefutation {n : ℕ} (Φ : List (LinIneq n)) (π : List (LinIneq n)) : Prop :=
  CPValid Φ π ∧ negOneLin ∈ π

/-- Single valid line in a basic Lovász–Schrijver (LS) derivation (linear axioms, Boolean
linear and quadratic axioms, non-negative linear combinations, and lifting by `x_k` or `1 - x_k`). -/
def LSLineValid {n : ℕ} (Φ : List (LinIneq n)) (prev : List (QuadPoly n)) (Q : QuadPoly n) : Prop :=
  (∃ L ∈ Φ, Q = ofLin L) ∨
  (∃ k : Fin n, Q = ofLin (varNonneg k) ∨ Q = ofLin (varLeOne k) ∨
    Q = boolSqPos k ∨ Q = boolSqNeg k) ∨
  (∃ c₁ c₂ : ℕ, ∃ Q₁ ∈ prev, ∃ Q₂ ∈ prev, Q = addQuad (smulQuad c₁ Q₁) (smulQuad c₂ Q₂)) ∨
  (∃ k : Fin n, ∃ L : LinIneq n, ofLin L ∈ prev ∧ (Q = mulVar k L ∨ Q = mulOneSubVar k L))

/-- A valid basic Lovász–Schrijver (LS) DAG proof (newest line at the head of the list). -/
def LSValid {n : ℕ} (Φ : List (LinIneq n)) : List (QuadPoly n) → Prop
  | [] => True
  | Q :: rest => LSValid Φ rest ∧ LSLineValid Φ rest Q

/-- A basic Lovász–Schrijver refutation of `Φ`. -/
def LSRefutation {n : ℕ} (Φ : List (LinIneq n)) (ρ : List (QuadPoly n)) : Prop :=
  LSValid Φ ρ ∧ negOneQuad ∈ ρ

/-- Single valid line in the unit-split Cutting Planes fragment (axioms, non-negative linear
combinations, and Boolean-variable split cuts deriving `L ≥ 0` from `L + x_k ≥ 0` and
`L + (1 - x_k) ≥ 0`). -/
def CPUnitSplitLineValid {n : ℕ} (Φ : List (LinIneq n)) (prev : List (LinIneq n))
    (L : LinIneq n) : Prop :=
  L ∈ Φ ∨
  (∃ k : Fin n, L = varNonneg k ∨ L = varLeOne k) ∨
  (∃ c₁ c₂ : ℕ, ∃ L₁ ∈ prev, ∃ L₂ ∈ prev, L = addLin (smulLin c₁ L₁) (smulLin c₂ L₂)) ∨
  (∃ k : Fin n, addLin L (varNonneg k) ∈ prev ∧ addLin L (varLeOne k) ∈ prev)

/-- A valid unit-split Cutting Planes DAG proof. -/
def CPUnitSplitValid {n : ℕ} (Φ : List (LinIneq n)) : List (LinIneq n) → Prop
  | [] => True
  | L :: rest => CPUnitSplitValid Φ rest ∧ CPUnitSplitLineValid Φ rest L

/-- A refutation in the unit-split Cutting Planes fragment. -/
def CPUnitSplitRefutation {n : ℕ} (Φ : List (LinIneq n)) (π : List (LinIneq n)) : Prop :=
  CPUnitSplitValid Φ π ∧ negOneLin ∈ π

/-- Soundness of Cutting Planes (CP) and basic Lovász–Schrijver (LS) over 0/1 points,
embedding of unit-split Cutting Planes into standard CP (at most 2x lines), and exact linear
simulation of unit-split Cutting Planes by basic Lovász–Schrijver (at most 5x lines). -/
theorem main :
    (∀ {n : ℕ} (Φ : List (LinIneq n)),
      (∃ x : Fin n → ℤ, IsZeroOne x ∧ ∀ L ∈ Φ, 0 ≤ L.eval x) →
      (∀ π, ¬ CPRefutation Φ π) ∧ (∀ ρ, ¬ LSRefutation Φ ρ)) ∧
    (∀ {n : ℕ} (Φ π : List (LinIneq n)),
      CPUnitSplitRefutation Φ π →
      (∃ π', CPRefutation Φ π' ∧ π'.length ≤ 2 * π.length) ∧
      (∃ ρ, LSRefutation Φ ρ ∧ ρ.length ≤ 5 * π.length)) := by
  sorry

end OMA.S_ls_simulates_cp
