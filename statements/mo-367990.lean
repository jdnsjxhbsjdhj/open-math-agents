import Mathlib

/-!
# Character table, Schur orthogonality, and fusion type of `Rep(PSL(2, q))`

Source: https://mathoverflow.net/q/367990
- Question body: discusses the unitary fusion categories `Rep(G(q))` for finite groups of
  Lie type over `𝔽_q`, notes that for classical `G` and prime power `q = p^r` with `r > 1`
  the group `G(q)` differs from `G(ℤ/qℤ)`, and states the representation type of
  `Rep(PSL(2, q))` for even `q`: `[[1, 1], [q - 1, q/2], [q, 1], [q + 1, (q - 2)/2]]`.

Conventions:
- `SL2 R := Matrix.SpecialLinearGroup (Fin 2) R`.
- For any finite field `K` of characteristic `2` with `q = Fintype.card K`, `SL2 K` has
  trivial center (so `PSL(2, K) = SL(2, K)`) and order `q * (q^2 - 1)`; we state the
  unipotent conjugacy class (`g ≠ 1 ∧ trace g = 0`), its order `q^2 - 1`, and the
  conjugacy of all non-identity unipotent elements to `!![1, 1; 0, 1]`, plus the exact
  count `(q - 2)/2` of split semisimple traces `a + a⁻¹` (`a ∈ Kˣ \ {1}`) and `q/2` of
  nonsplit traces with no root of `X^2 + t X + 1` in `K`.
- We contrast `SL2 (GaloisField 2 2)` (order `60`, trivial center) with `SL2 (ZMod 4)`
  (order `48`, quotient by center of order `24`).
- `evenCharTable q` defines the exact `(q + 1) × (q + 1)` character table over `ℂ` of
  `PSL(2, q)` for every even `q ≥ 2` (`[[1, 1], [q - 1, q/2], [q, 1], [q + 1, (q - 2)/2]]`),
  and states both full Schur row orthogonality and full Schur column orthogonality, as
  well as the sum-of-squares identity `∑ d_i^2 = q(q^2 - 1)`.
- We also state the dimension-multiplicity sum-of-squares identity for odd `q ≥ 3`:
  `q ≡ 1 (mod 4)` (`[[1, 1], [(q+1)/2, 2], [q-1, (q-1)/4], [q, 1], [q+1, (q-5)/4]]`) and
  `q ≡ 3 (mod 4)` (`[[1, 1], [(q-1)/2, 2], [q-1, (q-3)/4], [q, 1], [q+1, (q-3)/4]]`).
- Not stated: existence of interpolated non-symmetric fusion categories for non-prime-power
  `n`, nor construction of the 6j-symbols of `Rep(PSL(2, q))`.

Credit: @yhay81
-/

namespace OMA.S_mo_367990

/-- Special linear group `SL_2(R)`. -/
abbrev SL2 (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

/-- Irreducible character labels for `PSL(2, q)` with even `q ≥ 2`:
`triv`, `steinberg`, `(q-2)/2` principal series `α_k`, and `q/2` cuspidal `β_j`. -/
inductive EvenRow (q : ℕ) : Type
  | triv
  | st
  | alpha (k : Fin ((q - 2) / 2))
  | beta (j : Fin (q / 2))
  deriving DecidableEq

/-- Conjugacy class labels for `PSL(2, q)` with even `q ≥ 2`:
`one`, unipotent `unip`, `(q-2)/2` split semisimple, and `q/2` nonsplit elliptic. -/
inductive EvenCol (q : ℕ) : Type
  | one
  | unip
  | split (a : Fin ((q - 2) / 2))
  | ellip (b : Fin (q / 2))
  deriving DecidableEq

/-- Conjugacy class sizes of `PSL(2, q)` for even `q ≥ 2`. -/
def evenClassSize (q : ℕ) : EvenCol q → ℕ
  | .one => 1
  | .unip => q ^ 2 - 1
  | .split _ => q * (q + 1)
  | .ellip _ => q * (q - 1)

/-- Primitive `m`-th root of unity `exp(2π i / m)` in `ℂ`. -/
noncomputable def rootC (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- Exact character table of `PSL(2, q) = SL_2(𝔽_q)` over `ℂ` for even `q ≥ 2`. -/
noncomputable def evenCharTable (q : ℕ) : EvenRow q → EvenCol q → ℂ
  | .triv, _ => 1
  | .st, .one => (q : ℂ)
  | .st, .unip => 0
  | .st, .split _ => 1
  | .st, .ellip _ => -1
  | .alpha _, .one => (q : ℂ) + 1
  | .alpha _, .unip => 1
  | .alpha k, .split a =>
      rootC (q - 1) ^ ((k.val + 1) * (a.val + 1)) +
        (rootC (q - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹
  | .alpha _, .ellip _ => 0
  | .beta _, .one => (q : ℂ) - 1
  | .beta _, .unip => -1
  | .beta _, .split _ => 0
  | .beta j, .ellip b =>
      -(rootC (q + 1) ^ ((j.val + 1) * (b.val + 1)) +
        (rootC (q + 1) ^ ((j.val + 1) * (b.val + 1)))⁻¹)

/-- Fintype instance on `EvenRow q`. -/
instance instFintypeEvenRow (q : ℕ) : Fintype (EvenRow q) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin ((q - 2) / 2) ⊕ Fin (q / 2))
    { toFun := fun
        | .inl () => .triv
        | .inr (.inl ()) => .st
        | .inr (.inr (.inl k)) => .alpha k
        | .inr (.inr (.inr j)) => .beta j
      invFun := fun
        | .triv => .inl ()
        | .st => .inr (.inl ())
        | .alpha k => .inr (.inr (.inl k))
        | .beta j => .inr (.inr (.inr j))
      left_inv := by rintro (_ | _ | k | j) <;> rfl
      right_inv := by rintro (_ | _ | k | j) <;> rfl }

/-- Fintype instance on `EvenCol q`. -/
instance instFintypeEvenCol (q : ℕ) : Fintype (EvenCol q) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin ((q - 2) / 2) ⊕ Fin (q / 2))
    { toFun := fun
        | .inl () => .one
        | .inr (.inl ()) => .unip
        | .inr (.inr (.inl a)) => .split a
        | .inr (.inr (.inr b)) => .ellip b
      invFun := fun
        | .one => .inl ()
        | .unip => .inr (.inl ())
        | .split a => .inr (.inr (.inl a))
        | .ellip b => .inr (.inr (.inr b))
      left_inv := by rintro (_ | _ | a | b) <;> rfl
      right_inv := by rintro (_ | _ | a | b) <;> rfl }

/-- Exact group order, trivial center, unipotent class, and trace split/nonsplit counts of
`SL_2(K)` for finite fields `K` of characteristic `2`; distinction from `SL_2(ℤ/4ℤ)` and
`PSL_2(ℤ/4ℤ)`; full character table with Schur row and column orthogonality for
`PSL(2, q)` of type `[[1, 1], [q - 1, q/2], [q, 1], [q + 1, (q - 2)/2]]` for all even
`q ≥ 2`; and sum-of-squares type identities for odd `q ≥ 3`. -/
theorem main : (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2], let q := Fintype.card K; Nat.card (SL2 K) = q * (q ^ 2 - 1) ∧ Subgroup.center (SL2 K) = ⊥ ∧ (Finset.univ.filter (fun g : SL2 K => g ≠ 1 ∧ Matrix.trace g.val = 0)).card = q ^ 2 - 1 ∧ (∀ g : SL2 K, g ≠ 1 → Matrix.trace g.val = 0 → (g.val - 1) ^ 2 = 0 ∧ ∃ h : SL2 K, h * g * h⁻¹ = ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩) ∧ (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ a + a⁻¹ = t)).card = (q - 2) / 2 ∧ (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∀ a : K, a ^ 2 + t * a + 1 ≠ 0)).card = q / 2) ∧ (Nat.card (SL2 (ZMod 4)) = 48 ∧ Nat.card (SL2 (ZMod 4) ⧸ Subgroup.center (SL2 (ZMod 4))) = 24 ∧ Nat.card (SL2 (ZMod 4)) ≠ Nat.card (SL2 (GaloisField 2 2))) ∧ (∀ q : ℕ, 2 ≤ q → 2 ∣ q → (∑ c : EvenCol q, evenClassSize q c = q * (q ^ 2 - 1)) ∧ (1 ^ 2 * 1 + (q - 1) ^ 2 * (q / 2) + q ^ 2 * 1 + (q + 1) ^ 2 * ((q - 2) / 2) = q * (q ^ 2 - 1)) ∧ (∀ i j : EvenRow q, ∑ c : EvenCol q, (evenClassSize q c : ℂ) * evenCharTable q i c * starRingEnd ℂ (evenCharTable q j c) = if i = j then (q * (q ^ 2 - 1) : ℂ) else 0) ∧ (∀ c₁ c₂ : EvenCol q, ∑ i : EvenRow q, evenCharTable q i c₁ * starRingEnd ℂ (evenCharTable q i c₂) = if c₁ = c₂ then ((q * (q ^ 2 - 1) : ℂ) / (evenClassSize q c₁ : ℂ)) else 0)) ∧ (∀ q : ℕ, 3 ≤ q → (q % 4 = 1 → 1 ^ 2 * 1 + ((q + 1) / 2) ^ 2 * 2 + (q - 1) ^ 2 * ((q - 1) / 4) + q ^ 2 * 1 + (q + 1) ^ 2 * ((q - 5) / 4) = q * (q ^ 2 - 1) / 2) ∧ (q % 4 = 3 → 1 ^ 2 * 1 + ((q - 1) / 2) ^ 2 * 2 + (q - 1) ^ 2 * ((q - 3) / 4) + q ^ 2 * 1 + (q + 1) ^ 2 * ((q - 3) / 4) = q * (q ^ 2 - 1) / 2)) := by sorry

end OMA.S_mo_367990
