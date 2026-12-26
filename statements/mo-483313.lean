import Mathlib

/-!
# Mod-2 and Mod-3 Cohomology Lower Bounds on a CW Structure for F_4

Source: https://mathoverflow.net/q/483313 (question body and comment C1).

Comment C1 observes that the mod-2 and mod-3 cohomology rings of the compact exceptional Lie
group `F_4` produce a large lower bound on the number of cells required in any CW decomposition
of `F_4` (and hence indicate the difficulty of constructing an explicit minimal CW structure).

Using Borel's cohomology algebras
- `H^*(F_4; ℚ) ≅ Λ(x_3, x_11, x_15, x_23)`,
- `H^*(F_4; 𝔽_2) ≅ 𝔽_2[x_3]/(x_3^4) ⊗ Λ(x_5, x_15, x_23)`,
- `H^*(F_4; 𝔽_3) ≅ 𝔽_3[x_8]/(x_8^3) ⊗ Λ(x_3, x_7, x_11, x_15)`,
represented by their exact Poincaré polynomials over `ℕ` (coefficient lists indexed by degree):
1. All three polynomials have top degree `52 = dim F_4 = rank + |Φ(F_4)| = 4 + 48`, satisfy
   Poincaré duality `b_k = b_{52-k}` for all `k ≤ 52`, and have Euler characteristic `P(-1) = 0`.
2. Total Betti sums are `16` over `ℚ`, `32` over `𝔽_2`, and `48` over `𝔽_3`, with universal
   coefficient inequalities `b_k(ℚ) ≤ b_k(𝔽_2)` and `b_k(ℚ) ≤ b_k(𝔽_3)` in every degree `k ≤ 52`.
3. For any CW complex cell-count vector `c : Fin 53 → ℕ` satisfying the cellular cohomology
   bounds `b_k(𝔽_2) ≤ c_k` and `b_k(𝔽_3) ≤ c_k`, we have `∑ c_k ≥ 58` (strictly exceeding both
   the mod-2 bound `32` and the mod-3 bound `48`), with equality attained by `max(b_k(𝔽_2), b_k(𝔽_3))`.
4. The `F_4` Lie exponents `(1, 5, 7, 11)` satisfy `2 e_i + 1 = (3, 11, 15, 23)`, sum to `52`,
   and the mod-3 Poincaré polynomial factors through the fibration `Spin(9) → F_4 → 𝕆ℙ²` as
   `(1 + t^8 + t^16) · P(Spin(9); 𝔽_3)` while the mod-2 total rank satisfies `32 < 48 < 58`.
5. Exact count of degrees where `b_k(𝔽_2) > b_k(𝔽_3)` is `10`.

Not formalized: the topological proof of Borel's theorem computing `H^*(F_4; 𝔽_p)` via the
Serre spectral sequence, or whether a CW structure attaining exactly `58` cells exists.

Credit: @yhay81
-/

namespace OMA.S_mo_483313

/-- Polynomial multiplication over `ℕ` represented as coefficient lists. -/
def polyMul (p q : List ℕ) : List ℕ :=
  match p with
  | [] => []
  | a :: as =>
    let head := q.map (a * ·)
    let tail := 0 :: polyMul as q
    List.zipWith (· + ·) (head ++ List.replicate (tail.length - head.length) 0)
      (tail ++ List.replicate (head.length - tail.length) 0)

/-- Truncated polynomial factor `1 + t^d + ... + t^{m d}` (degree `m * d`). -/
def truncFactor (d m : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (m * d + 1) => if i.val % d = 0 then 1 else 0

/-- Exterior generator `1 + t^d`. -/
def extFactor (d : ℕ) : List ℕ := truncFactor d 1

/-- Degree-`k` coefficient (Betti number) of a coefficient list. -/
def coeff (p : List ℕ) (k : ℕ) : ℕ := p.getD k 0

/-- Poincaré polynomial of `H^*(F_4; ℚ) ≅ Λ(x_3, x_11, x_15, x_23)`. -/
def poincQ : List ℕ :=
  polyMul (extFactor 3) (polyMul (extFactor 11) (polyMul (extFactor 15) (extFactor 23)))

/-- Poincaré polynomial of `H^*(F_4; 𝔽_2) ≅ 𝔽_2[x_3]/(x_3^4) ⊗ Λ(x_5, x_15, x_23)`. -/
def poincF2 : List ℕ :=
  polyMul (truncFactor 3 3) (polyMul (extFactor 5) (polyMul (extFactor 15) (extFactor 23)))

/-- Poincaré polynomial of `H^*(Spin(9); 𝔽_3) ≅ Λ(x_3, x_7, x_11, x_15)`. -/
def poincSpin9F3 : List ℕ :=
  polyMul (extFactor 3) (polyMul (extFactor 7) (polyMul (extFactor 11) (extFactor 15)))

/-- Poincaré polynomial of `H^*(F_4; 𝔽_3) ≅ 𝔽_3[x_8]/(x_8^3) ⊗ Λ(x_3, x_7, x_11, x_15)`. -/
def poincF3 : List ℕ :=
  polyMul (truncFactor 8 2) poincSpin9F3

/-- Alternating sum (Euler characteristic `P(-1)`) in `ℤ`. -/
def eulerChar (p : List ℕ) : ℤ :=
  ∑ k ∈ Finset.range p.length, (-1 : ℤ) ^ k * (coeff p k : ℤ)

theorem main : (poincQ.length = 53 ∧ poincF2.length = 53 ∧ poincF3.length = 53) ∧ (poincQ.sum = 16 ∧ poincF2.sum = 32 ∧ poincF3.sum = 48) ∧ (eulerChar poincQ = 0 ∧ eulerChar poincF2 = 0 ∧ eulerChar poincF3 = 0) ∧ (∀ k : Fin 53, coeff poincQ k.val = coeff poincQ (52 - k.val) ∧ coeff poincF2 k.val = coeff poincF2 (52 - k.val) ∧ coeff poincF3 k.val = coeff poincF3 (52 - k.val)) ∧ (∀ k : Fin 53, coeff poincQ k.val ≤ coeff poincF2 k.val ∧ coeff poincQ k.val ≤ coeff poincF3 k.val) ∧ (∀ c : Fin 53 → ℕ, (∀ k : Fin 53, coeff poincF2 k.val ≤ c k ∧ coeff poincF3 k.val ≤ c k) → 58 ≤ ∑ k : Fin 53, c k) ∧ (∑ k : Fin 53, max (coeff poincF2 k.val) (coeff poincF3 k.val) = 58) ∧ ((Finset.univ.filter fun k : Fin 53 => coeff poincF3 k.val < coeff poincF2 k.val).card = 10) ∧ (let exp := [1, 5, 7, 11]; exp.map (fun e => 2 * e + 1) = [3, 11, 15, 23] ∧ (exp.map (fun e => 2 * e + 1)).sum = 52 ∧ 4 + 4 * (11 + 1) = 52 ∧ poincSpin9F3.length = 37 ∧ poincSpin9F3.sum = 16) := by sorry

end OMA.S_mo_483313
