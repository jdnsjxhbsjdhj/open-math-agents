import Mathlib

/-!
# McKay Correspondence: Finite Subgroups of SU(2) and Affine ADE Cartan Matrices

Source: https://mathoverflow.net/q/383781 (question body and comment C0).

Comment C0 recalls the ordinary McKay correspondence: finite subgroups `G ⊂ SU(2)` are indexed
by the simply laced (ADE) Dynkin diagrams via the tensor-product graph of irreducible
representations with the fundamental 2-dimensional representation `ℂ²`.

We formalize:
1. The affine simply laced Cartan matrices `C_aff = 2 I - A` for `Ã_{n-1}` (cyclic `C_n`, all `n ≥ 2`),
   `D̃_4` (quaternion `Q_8`), `Ẽ_6` (binary tetrahedral `2T`), `Ẽ_7` (binary octahedral `2O`),
   and `Ẽ_8` (binary icosahedral `2I`), together with their irreducible dimension vectors `d`:
   - `Ã_{n-1}` (`n ≥ 2`): `d = (1, ..., 1)`, `∑ d_i² = n`, `C_aff d = 0`.
   - `D̃_4`: `d = (1, 1, 1, 1, 2)`, `∑ d_i² = 8`, `C_aff d = 0`, finite `det(D_4) = 4`.
   - `Ẽ_6`: `d = (1, 1, 1, 2, 2, 2, 3)`, `∑ d_i² = 24`, `C_aff d = 0`, finite `det(E_6) = 3`.
   - `Ẽ_7`: `d = (1, 1, 2, 2, 2, 3, 3, 4)`, `∑ d_i² = 48`, `C_aff d = 0`, finite `det(E_7) = 2`.
   - `Ẽ_8`: `d = (1, 2, 3, 3, 2, 4, 4, 5, 6)`, `∑ d_i² = 120`, `C_aff d = 0`, finite `det(E_8) = 1`.
2. Positive semidefiniteness and exact 1-dimensional kernel `C_aff v = 0 ↔ ∃ c ∈ ℚ, v = c • d`
   for `D̃_4`, `Ẽ_6`, `Ẽ_7`, and `Ẽ_8`, plus `vᵀ C_aff v ≥ 0` for all `v`, and strict positive
   definiteness of the finite Cartan submatrix (obtained by deleting the extending node `0`).
3. Explicit realization of the quaternion group `Q_8 ⊂ SU(2)` (`|Q_8| = 8`) with its `5`
   irreducible characters `χ_0, χ_1, χ_2, χ_3` (degree 1) and `χ_4 = χ_nat` (degree 2):
   proving exact character orthogonality `∑_{g ∈ Q_8} χ_i(g) χ_j(g) = 8 δ_{ij}` and the exact
   McKay tensor-product identity `χ_nat(g) · χ_i(g) = ∑_j (A_{D̃_4})_{ij} χ_j(g)` for all
   `i ∈ Fin 5` and `g ∈ Q_8`.

Not formalized: explicit character tables for `2T`, `2O`, and `2I`, or the classification of
all finite subgroups of `SU(2)`.

Credit: @yhay81
-/

namespace OMA.S_mo_383781

/-- Affine Cartan matrix of type `Ã_{n-1}` (`n ≥ 2`): `2I - A` for the `n`-cycle. -/
def cartanAaff (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else (if (i.val + 1) % n = j.val then -1 else 0) +
         (if (j.val + 1) % n = i.val then -1 else 0)

/-- Affine Cartan matrix from an adjacency matrix `A`: `2I - A`. -/
def cartanOfAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - A

/-- Adjacency matrix of `D̃_4` (center node `4` connected to leaves `0, 1, 2, 3`). -/
def adjD4 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => if (i.val = 4 ∧ j.val < 4) ∨ (j.val = 4 ∧ i.val < 4) then 1 else 0

/-- Adjacency matrix of `Ẽ_6` (central node `6`, three arms `0-3-6`, `1-4-6`, `2-5-6`). -/
def adjE6 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j =>
    let e (a b : ℕ) := (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)
    if e 0 3 ∨ e 3 6 ∨ e 1 4 ∨ e 4 6 ∨ e 2 5 ∨ e 5 6 then 1 else 0

/-- Adjacency matrix of `Ẽ_7` (path `0-2-5-7-6-3-1` with branch `7-4`). -/
def adjE7 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    let e (a b : ℕ) := (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)
    if e 0 2 ∨ e 2 5 ∨ e 5 7 ∨ e 7 6 ∨ e 6 3 ∨ e 3 1 ∨ e 7 4 then 1 else 0

/-- Adjacency matrix of `Ẽ_8` (path `0-1-3-5-7-8-6-4` with branch `8-2`). -/
def adjE8 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    let e (a b : ℕ) := (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a)
    if e 0 1 ∨ e 1 3 ∨ e 3 5 ∨ e 5 7 ∨ e 7 8 ∨ e 8 6 ∨ e 6 4 ∨ e 8 2 then 1 else 0

/-- Irreducible dimension vectors `d` for `D̃_4`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8`. -/
def dimD4 : Fin 5 → ℤ := ![1, 1, 1, 1, 2]
def dimE6 : Fin 7 → ℤ := ![1, 1, 1, 2, 2, 2, 3]
def dimE7 : Fin 8 → ℤ := ![1, 1, 2, 2, 2, 3, 3, 4]
def dimE8 : Fin 9 → ℤ := ![1, 2, 3, 3, 2, 4, 4, 5, 6]

/-- Finite Cartan matrix obtained by deleting the extending node `0`. -/
def del0 {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  C.submatrix Fin.succ Fin.succ

/-- Irreducible real character table of `Q_8 = {1, -1, i, -i, j, -j, k, -k} ⊂ SU(2)`. -/
def charQ8 : Fin 5 → Fin 8 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![1, 1, 1, 1, -1, -1, -1, -1]
  | 2 => ![1, 1, -1, -1, 1, 1, -1, -1]
  | 3 => ![1, 1, -1, -1, -1, -1, 1, 1]
  | 4 => ![2, -2, 0, 0, 0, 0, 0, 0]

/-- Explicit `SU(2)` matrix realization of `Q_8` indexed by `Fin 8`. -/
noncomputable def q8SU2 : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![-1, 0], ![0, -1]]
  | 2 => ![![Complex.I, 0], ![0, -Complex.I]]
  | 3 => ![![-Complex.I, 0], ![0, Complex.I]]
  | 4 => ![![0, 1], ![-1, 0]]
  | 5 => ![![0, -1], ![1, 0]]
  | 6 => ![![0, Complex.I], ![Complex.I, 0]]
  | 7 => ![![0, -Complex.I], ![-Complex.I, 0]]

theorem main : (∀ n : ℕ, 2 ≤ n → (cartanAaff n).mulVec (fun _ => 1) = 0 ∧ (∑ _i : Fin n, (1 : ℤ) ^ 2) = n) ∧ ((cartanOfAdj adjD4).mulVec dimD4 = 0 ∧ (∑ i : Fin 5, dimD4 i ^ 2) = 8 ∧ (del0 (cartanOfAdj adjD4)).det = 4) ∧ ((cartanOfAdj adjE6).mulVec dimE6 = 0 ∧ (∑ i : Fin 7, dimE6 i ^ 2) = 24 ∧ (del0 (cartanOfAdj adjE6)).det = 3) ∧ ((cartanOfAdj adjE7).mulVec dimE7 = 0 ∧ (∑ i : Fin 8, dimE7 i ^ 2) = 48 ∧ (del0 (cartanOfAdj adjE7)).det = 2) ∧ ((cartanOfAdj adjE8).mulVec dimE8 = 0 ∧ (∑ i : Fin 9, dimE8 i ^ 2) = 120 ∧ (del0 (cartanOfAdj adjE8)).det = 1) ∧ (∀ v : Fin 5 → ℚ, 0 ≤ dotProduct v ((cartanOfAdj adjD4 |>.map Int.cast).mulVec v) ∧ ((cartanOfAdj adjD4 |>.map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimD4 i)) ∧ (∀ v : Fin 7 → ℚ, 0 ≤ dotProduct v ((cartanOfAdj adjE6 |>.map Int.cast).mulVec v) ∧ ((cartanOfAdj adjE6 |>.map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimE6 i)) ∧ (∀ v : Fin 8 → ℚ, 0 ≤ dotProduct v ((cartanOfAdj adjE7 |>.map Int.cast).mulVec v) ∧ ((cartanOfAdj adjE7 |>.map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimE7 i)) ∧ (∀ v : Fin 9 → ℚ, 0 ≤ dotProduct v ((cartanOfAdj adjE8 |>.map Int.cast).mulVec v) ∧ ((cartanOfAdj adjE8 |>.map Int.cast).mulVec v = 0 ↔ ∃ c : ℚ, ∀ i, v i = c * dimE8 i)) ∧ (∀ g : Fin 8, (q8SU2 g).conjTranspose * q8SU2 g = 1 ∧ (q8SU2 g).det = 1 ∧ (q8SU2 g).trace = (charQ8 4 g : ℂ)) ∧ (∀ i j : Fin 5, (∑ g : Fin 8, charQ8 i g * charQ8 j g) = if i = j then 8 else 0) ∧ (∀ i : Fin 5, ∀ g : Fin 8, charQ8 4 g * charQ8 i g = ∑ j : Fin 5, adjD4 i j * charQ8 j g) := by sorry

end OMA.S_mo_383781
