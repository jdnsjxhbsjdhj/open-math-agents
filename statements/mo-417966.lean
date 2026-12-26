import Mathlib.Init

namespace OMA.S_mo_417966

/-- An additive group acting as the weight lattice `Λ` of a reductive group. -/
structure WeightLattice where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A group `W` (modeling the Weyl group) acting linearly on a weight lattice `Λ`. -/
structure WeylAction (Λ : WeightLattice) where
  W : Type
  one : W
  mul : W → W → W
  act : W → Λ.carrier → Λ.carrier
  act_one : ∀ x, act one x = x
  act_mul : ∀ w₁ w₂ x, act (mul w₁ w₂) x = act w₁ (act w₂ x)
  act_add : ∀ w x y, act w (Λ.add x y) = Λ.add (act w x) (act w y)
  act_neg : ∀ w x, act w (Λ.neg x) = Λ.neg (act w x)

/-- The shifted (dot) action `w • wt = w(wt + ρ) - ρ` of the Weyl group on `Λ`. -/
def dotAct {Λ : WeightLattice} (A : WeylAction Λ) (ρ : Λ.carrier)
    (w : A.W) (wt : Λ.carrier) : Λ.carrier :=
  Λ.add (A.act w (Λ.add wt ρ)) (Λ.neg ρ)

/-- The `A₁` (i.e. `SL₂ / B = ℙ¹`) Weyl group `W = {e, s}` with length `ℓ(e) = 0, ℓ(s) = 1`. -/
inductive W_A1 where
  | e : W_A1
  | s : W_A1
  deriving DecidableEq

/-- The `A₁` dot action on `ℤ` with `ρ = 1`: `e • wt = wt`, `s • wt = -wt - 2`. -/
def dotA1 (w : W_A1) (wt : Int) : Int :=
  match w with
  | W_A1.e => wt
  | W_A1.s => -wt - 2

/-- Length function on `W_A1`. -/
def lenA1 (w : W_A1) : Nat :=
  match w with
  | W_A1.e => 0
  | W_A1.s => 1

/-- Cohomology dimension `hⁱ(ℙ¹, O(wt))` (Borel–Weil–Bott for `SL₂/B ≅ ℙ¹`). -/
def cohomDimP1 (i : Nat) (wt : Int) : Nat :=
  match i with
  | 0 => if 0 ≤ wt then (wt + 1).toNat else 0
  | 1 => if wt ≤ -2 then (-wt - 1).toNat else 0
  | _ => 0

/-- Core theorem of Borel–Weil–Bott:
    1. For any Weyl group action on a weight lattice with shift `ρ`, the dot action
       `w • wt = w(wt + ρ) - ρ` is a genuine left group action intertwined with the linear
       action by `wt ↦ wt + ρ`.
    2. For `A₁` (`SL₂ / B ≅ ℙ¹`), every weight `wt ∈ ℤ` satisfies the exact BWB trichotomy:
       - dominant (`wt ≥ 0`): unique `w = e` has `w • wt ≥ 0`, `h^{ℓ(e)}(O(wt)) = wt + 1`, others `0`;
       - singular (`wt = -1`): `s • wt = wt` and `hⁱ(O(wt)) = 0` for all `i`;
       - anti-dominant (`wt ≤ -2`): unique `w = s` has `w • wt ≥ 0`, `h^{ℓ(s)}(O(wt)) = (s • wt) + 1`,
         and all other `hⁱ = 0`. -/
theorem main :
    (∀ {Λ : WeightLattice} (A : WeylAction Λ) (ρ : Λ.carrier),
      (∀ wt, dotAct A ρ A.one wt = wt) ∧
      (∀ w₁ w₂ wt, dotAct A ρ (A.mul w₁ w₂) wt = dotAct A ρ w₁ (dotAct A ρ w₂ wt)) ∧
      (∀ w wt, Λ.add (dotAct A ρ w wt) ρ = A.act w (Λ.add wt ρ))) ∧
    (∀ wt : Int,
      (0 ≤ wt →
        (∀ w : W_A1, 0 ≤ dotA1 w wt ↔ w = W_A1.e) ∧
        cohomDimP1 (lenA1 W_A1.e) wt = (dotA1 W_A1.e wt + 1).toNat ∧
        (∀ i : Nat, i ≠ lenA1 W_A1.e → cohomDimP1 i wt = 0)) ∧
      (wt = -1 →
        dotA1 W_A1.s wt = wt ∧ ∀ i : Nat, cohomDimP1 i wt = 0) ∧
      (wt ≤ -2 →
        (∀ w : W_A1, 0 ≤ dotA1 w wt ↔ w = W_A1.s) ∧
        cohomDimP1 (lenA1 W_A1.s) wt = (dotA1 W_A1.s wt + 1).toNat ∧
        (∀ i : Nat, i ≠ lenA1 W_A1.s → cohomDimP1 i wt = 0))) := by
  sorry

end OMA.S_mo_417966
