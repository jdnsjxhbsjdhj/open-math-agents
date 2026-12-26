import Mathlib

/-!
# The superconformal algebra from quantised supertwistors

Source: https://mathoverflow.net/questions/424510

The question observes that the generators of the Wess-Zumino superconformal algebra look like quantum
analogues of twistors and asks about the link. The theorem establishes the algebraic link: take quantised
supertwistors, that is generators Z_i (coordinates) and W_i (momenta) with a parity, subject to the graded
canonical commutation relations. Then the bilinears M_ij = Z_i W_j close under the graded commutator with
exactly the relations of the matrix units of gl(m|n), the Z_i transform in the fundamental representation and
the sum of the M_ii is central. For four even and one odd index this is the complexification of the algebra
containing su(2,2|1), with conformal part given by the four even indices. The last part shows that such
supertwistor operators exist.
-/

namespace OMA.S_mo_424510

/-- The Koszul sign of two parities (true means odd). -/
def sgn (a b : Bool) : ℤ := if a && b then -1 else 1

/-- The graded commutator of x of parity a with y of parity b. -/
def sbr {A : Type} [Ring A] (a b : Bool) (x y : A) : A := x * y - sgn a b • (y * x)

/-- Graded canonical commutation relations. -/
def IsSupertwistor {A ι : Type} [Ring A] [DecidableEq ι] (p : ι → Bool) (Z W : ι → A) : Prop :=
  (∀ i j, sbr (p i) (p j) (W i) (Z j) = if i = j then 1 else 0) ∧
  (∀ i j, sbr (p i) (p j) (Z i) (Z j) = 0) ∧
  (∀ i j, sbr (p i) (p j) (W i) (W j) = 0)

/-- The bilinear generator. -/
def gen {A ι : Type} [Ring A] (Z W : ι → A) (i j : ι) : A := Z i * W j

/-- Parity of the generator M_ij. -/
def deg {ι : Type} (p : ι → Bool) (i j : ι) : Bool := xor (p i) (p j)

/-- Four even (twistor) indices and one odd index. -/
def par : Fin 4 ⊕ Unit → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem main :
    (∀ (A ι : Type) [Ring A] [Fintype ι] [DecidableEq ι] (p : ι → Bool) (Z W : ι → A),
      IsSupertwistor p Z W →
      -- the bilinears satisfy the relations of gl(m|n)
      (∀ i j k l, sbr (deg p i j) (deg p k l) (gen Z W i j) (gen Z W k l)
        = (if j = k then gen Z W i l else 0)
          - sgn (deg p i j) (deg p k l) • (if l = i then gen Z W k j else 0)) ∧
      -- the supertwistor is in the fundamental representation
      (∀ i j k, sbr (deg p i j) (p k) (gen Z W i j) (Z k) = if j = k then Z i else 0) ∧
      -- the central charge
      (∀ i j, Commute (∑ k, gen Z W k k) (gen Z W i j))) ∧
    -- supertwistor operators with four even and one odd index exist
    (∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (Z W : Fin 4 ⊕ Unit → A), IsSupertwistor par Z W) := by
  sorry

end OMA.S_mo_424510
