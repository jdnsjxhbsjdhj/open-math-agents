import Mathlib

namespace OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f

/-- Bitstrings of length `k`. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- A function `g : Bits n → Bits ρ → Bits M` lies in `NC⁰_d` (has joint locality at most `d`)
if every output bit depends on at most `d` input/randomness coordinates. -/
def HasJointLocality (d : ℕ) {n ρ M : ℕ} (g : Bits n → Bits ρ → Bits M) : Prop :=
  ∀ j : Fin M, ∃ S : Finset (Fin n ⊕ Fin ρ), S.card ≤ d ∧
    ∀ x₁ x₂ : Bits n, ∀ r₁ r₂ : Bits ρ,
      (∀ i : Fin n, Sum.inl i ∈ S → x₁ i = x₂ i) →
      (∀ i : Fin ρ, Sum.inr i ∈ S → r₁ i = r₂ i) →
      g x₁ r₁ j = g x₂ r₂ j

/-- A perfect randomized encoding of `f : Bits n → Bits m` in `NC⁰_d`
(Applebaum–Ishai–Kushilevitz 2006): `enc` has locality at most `d`, `dec` recovers `f(x)` from
`enc x r`, and `sim (f x) ω` matches the output distribution of `enc x r` exactly. -/
structure PerfectRandomizedEncoding {n m : ℕ} (f : Bits n → Bits m) (d : ℕ) where
  ρ : ℕ
  M : ℕ
  σ : ℕ
  enc : Bits n → Bits ρ → Bits M
  dec : Bits M → Bits m
  sim : Bits m → Bits σ → Bits M
  locality : HasJointLocality d enc
  correct : ∀ x r, dec (enc x r) = f x
  privacy : ∀ x z,
    open Classical in
    2 ^ σ * (Finset.univ.filter (fun r : Bits ρ => enc x r = z)).card =
    2 ^ ρ * (Finset.univ.filter (fun ω : Bits σ => sim (f x) ω = z)).card

/-- Number of inputs on which deterministic inverter `A` successfully inverts `f`. -/
noncomputable def invCount {n m : ℕ} (f : Bits n → Bits m) (A : Bits m → Bits n) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun x : Bits n => f (A (f x)) = f x)).card

/-- Number of input-randomness pairs on which `A` successfully inverts `g`. -/
noncomputable def jointInvCount {n ρ M : ℕ}
    (g : Bits n → Bits ρ → Bits M) (A : Bits M → Bits n × Bits ρ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun p : Bits n × Bits ρ =>
    g (A (g p.1 p.2)).1 (A (g p.1 p.2)).2 = g p.1 p.2)).card

/-- XOR (parity) of a bitstring of length `n`. -/
def xorFin : ∀ {n : ℕ}, Bits n → Bool
  | 0, _ => false
  | _ + 1, x => Bool.xor (x 0) (xorFin (fun i => x i.succ))

/-- The `(n + 1)`-bit parity function as a map `Bits (n + 1) → Bits 1`. -/
def parityFn (n : ℕ) : Bits (n + 1) → Bits 1 :=
  fun x _ => xorFin x

/-- Applebaum–Ishai–Kushilevitz randomized-encoding theorem for one-way functions in `NC⁰`:
(1) Any function `f` admitting a locality-`d` perfect randomized encoding `E` compiles to an
`NC⁰_d` function `E.enc` whose exact inversion probability under any inverter `Ahat` is bounded
above by the inversion probability of `f` under an induced inverter `y ↦ (Ahat (E.sim y ω)).1`.
(2) For every `n`, the `(n + 1)`-bit parity function admits a locality-`3` (`NC⁰_3`) perfect
randomized encoding. -/
theorem main :
    (∀ {n m d : ℕ} (f : Bits n → Bits m) (E : PerfectRandomizedEncoding f d)
      (Ahat : Bits E.M → Bits n × Bits E.ρ),
      ∃ ω : Bits E.σ,
        jointInvCount E.enc Ahat ≤
          2 ^ E.ρ * invCount f (fun y => (Ahat (E.sim y ω)).1)) ∧
    (∀ n : ℕ, Nonempty (PerfectRandomizedEncoding (parityFn n) 3)) := by
  sorry

end OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f
