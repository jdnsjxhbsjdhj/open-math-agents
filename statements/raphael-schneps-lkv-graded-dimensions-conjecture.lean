import Mathlib

/-!
# Raphael–Schneps Conjecture on Graded Dimensions of the Linearized Kashiwara–Vergne Lie Algebra

Source: https://arxiv.org/abs/1706.08299
Credit: @Pampasgras

Primary source: H. Furusho, N. Komiyama, E. Raphael, L. Schneps, On linearised and elliptic versions
of the Kashiwara-Vergne Lie algebra, arXiv:1706.08299v2 (called [FKRS] below). The conjecture in the
form stated here, for all three spaces and all weights `n ≥ 2`, is Conjecture 2 of F. Naef, T.
Willwacher, arXiv:2508.08081 (called [NW]), restricted to the three spaces that the problem names.

The statement: for every `n ≥ 2`, `dim lkv_n = dim lds_n = dim grt_n`, where
* `lkv` is the linearized Kashiwara-Vergne Lie algebra ([FKRS] write `lkrv`, [NW] write `lkv` with a
  hat),
* `lds` is the linearized double shuffle Lie algebra ([FKRS] write `ls`),
* `grt` stands for the associated graded, for the depth filtration, of the Grothendieck-Teichmüller
  Lie algebra.
There are known injections `gr grt → lds → lkv` which respect weight and depth, and every weight
component has finite dimension, so equality of the dimensions says that the injections are
isomorphisms in weight `n`. The three Lie brackets play no role in the statement, so they are not
defined here.

Definitions used (all spaces are over `ℚ`, and one weight component at a time, so that polynomials
and power series make no difference). Weight is the length of a word in `x, y`, depth is its number
of `y`s.
* `lkv_n`, [FKRS], definition of the linearized Kashiwara-Vergne Lie algebra (cited as Definition
  1.7 in [NW]): Lie polynomials `b` that are (i) push-invariant and (ii) circ-neutral. Circ-neutral
  means that `bʸ` in `b = c + x bˣ + y bʸ` is push-neutral. The source says `in depths r > 1`: here
  `r` is the depth of `b`, so the parts of `bʸ` of depth `r - 1 ≥ 1` are meant, and the part of `b`
  of depth 1 gets no condition. This is what the derivation in the section of [FKRS] on the
  linearized Lie algebra and the remark at the end of Section 2.3 of [NW] say; the other reading
  would give a nonzero space in weight 5, depth 2, against Table 1 of [NW].
* `lds_n`, [FKRS], definition of the linearized double shuffle Lie algebra, after F. Brown: Lie
  polynomials `f` such that `f_y y`, rewritten in `y_i = x^(i-1) y`, lies in the free Lie algebra on
  the `y_i`, and without a part of depth 1 when the weight is even.
* `grt_n`: Lie polynomials `ψ` with the three defining relations of Drinfeld and Ihara
  (antisymmetry, hexagon, pentagon). [FKRS] name only the pentagon and recall that it implies the
  other two (H. Furusho); that needs the coefficient of `x y` to be zero, since `[x, y]` of weight 2
  satisfies the pentagon but not the hexagon. With all three relations no such side condition is
  needed.
* Depth-graded `grt_n`: the span of the lowest-depth parts of the elements of `grt_n`, which is `⨁_r
  gr^r (grt_n)`, realized inside `ℚ⟨x, y⟩`.

Low weights: [FKRS] define `lkrv` and `ls` as spaces of elements of weight `≥ 3`. The definitions
below make sense in every weight and give `0` in weight 2 for all three spaces, which agrees with
the source. They are not meant for weights 0 and 1, which the statement does not use.
-/

namespace OMA.S_raphael_schneps_lkv_graded_dimensions_conjecture

/-- The two free generators `x` and `y`. -/
inductive Letter where
  | x
  | y
  deriving DecidableEq

/-- The free associative algebra `ℚ⟨x, y⟩`: finite rational combinations of words in `x` and `y`.
`b.coeff (FreeMonoid.ofList w)` is the coefficient `(b | w)` of the word `w` in `b`. -/
abbrev Poly := MonoidAlgebra ℚ (FreeMonoid Letter)

/-- `ℚ⟨x, y⟩` as a Lie ring with the commutator bracket `[a, b] = a b - b a`. -/
noncomputable instance : LieRing Poly := LieRing.ofAssociativeRing

/-- `ℚ⟨x, y⟩` as a Lie algebra over `ℚ` with the commutator bracket. -/
noncomputable instance : LieAlgebra ℚ Poly := LieAlgebra.ofAssociativeAlgebra

/-- The word `w`, as an element of `ℚ⟨x, y⟩`. -/
noncomputable def word (w : List Letter) : Poly :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

/-- The coefficient `(b | w)` of the word `w` in `b`. -/
def coeffAt (b : Poly) (w : List Letter) : ℚ :=
  b.coeff (FreeMonoid.ofList w)

/-- The depth of a word: its number of letters `y`. -/
def depth (w : List Letter) : ℕ := w.count Letter.y

/-- `b` is homogeneous of weight `n`: only words with exactly `n` letters occur in it. -/
def HasWeight (n : ℕ) (b : Poly) : Prop :=
  ∀ w : List Letter, coeffAt b w ≠ 0 → w.length = n

/-- The part of depth `r` of `b`: keep only the words with exactly `r` letters `y`. -/
noncomputable def depthPart (r : ℕ) (b : Poly) : Poly :=
  MonoidAlgebra.ofCoeff (b.coeff.filter fun w => depth (FreeMonoid.toList w) = r)

/-- The natural map from the free Lie algebra on `x, y` to `ℚ⟨x, y⟩` with its commutator bracket;
it sends each generator to the one-letter word. (It is injective.) -/
noncomputable def toPoly : FreeLieAlgebra ℚ Letter →ₗ⁅ℚ⁆ Poly :=
  FreeLieAlgebra.lift ℚ fun a => word [a]

/-- `lie₂` inside `ℚ⟨x, y⟩`: the Lie polynomials in `x` and `y`. -/
noncomputable def lie2 : LieSubalgebra ℚ Poly := toPoly.range

/-! ### The linearized Kashiwara–Vergne Lie algebra -/

/-- The push operator on words,
`push (x^a₀ y x^a₁ y ⋯ y x^aᵣ) = x^aᵣ y x^a₀ y ⋯ y x^aᵣ₋₁`:
cut the word at its letters `y`, move the last block to the front, and glue with `y` again. -/
def push (w : List Letter) : List Letter :=
  [Letter.y].intercalate (w.splitOn Letter.y).rotateRight

/-- `push b = b`, written on coefficients (`push` permutes the words). -/
def PushInvariant (b : Poly) : Prop :=
  ∀ w : List Letter, coeffAt b (push w) = coeffAt b w

/-- Circ-neutrality of `b = c + x bˣ + y bʸ`: the polynomial `bʸ` is push-neutral, that is, for
every word `w` of depth `r ≥ 1` the coefficients of `bʸ` at `w, push w, …, push^r w` sum to `0`.
The coefficient of `bʸ` at `v` is the coefficient of `b` at `y v`. -/
def CircNeutral (b : Poly) : Prop :=
  ∀ w : List Letter, 1 ≤ depth w →
    ∑ i ∈ Finset.range (depth w + 1), coeffAt b (Letter.y :: push^[i] w) = 0

/-- The weight `n` component of the linearized Kashiwara–Vergne Lie algebra: Lie polynomials of
weight `n` that are push-invariant and circ-neutral. -/
def lkv (n : ℕ) : Submodule ℚ Poly where
  carrier := {b | b ∈ lie2 ∧ HasWeight n b ∧ PushInvariant b ∧ CircNeutral b}
  zero_mem' := by
    refine ⟨lie2.zero_mem, ?_, ?_, ?_⟩
    · intro w h; exact absurd (by simp [coeffAt]) h
    · intro w; simp [coeffAt]
    · intro w _; simp [coeffAt]
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    have e : ∀ w, coeffAt (a + b) w = coeffAt a w + coeffAt b w := fun w => by simp [coeffAt]
    refine ⟨lie2.add_mem ha1 hb1, ?_, ?_, ?_⟩
    · intro w h
      by_contra hw
      apply h
      rw [e, not_not.mp (mt (ha2 w) hw), not_not.mp (mt (hb2 w) hw), add_zero]
    · intro w; rw [e, e, ha3, hb3]
    · intro w hw; simp only [e, Finset.sum_add_distrib, ha4 w hw, hb4 w hw, add_zero]
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3, ha4⟩
    have e : ∀ w, coeffAt (c • a) w = c * coeffAt a w := fun w => by simp [coeffAt]
    refine ⟨lie2.smul_mem c ha1, ?_, ?_, ?_⟩
    · intro w h
      exact ha2 w fun h0 => h (by rw [e, h0, mul_zero])
    · intro w; rw [e, e, ha3]
    · intro w hw; simp only [e, ← Finset.mul_sum, ha4 w hw, mul_zero]

/-! ### The linearized double shuffle Lie algebra -/

/-- The part `f_y y` of `f = c + f_x x + f_y y`: keep only the words that end in `y`. -/
noncomputable def endingInY (f : Poly) : Poly :=
  MonoidAlgebra.ofCoeff
    (f.coeff.filter fun w => (FreeMonoid.toList w).getLast? = some Letter.y)

/-- The Lie algebra generated by `y₁ = y, y₂ = x y, y₃ = x² y, …` inside `ℚ⟨x, y⟩`. The words `yᵢ`
generate a free associative subalgebra, so this is the free Lie algebra on the `yᵢ`. -/
noncomputable def lieY : LieSubalgebra ℚ Poly :=
  LieSubalgebra.lieSpan ℚ Poly
    (Set.range fun k : ℕ => word (List.replicate k Letter.x ++ [Letter.y]))

/-- The weight `n` component of the linearized double shuffle Lie algebra: Lie polynomials `f` of
weight `n` such that `f_y y`, rewritten in the variables `yᵢ = x^(i-1) y`, is a Lie polynomial in the
`yᵢ`, and whose part of depth `1` vanishes when `n` is even. -/
noncomputable def lds (n : ℕ) : Submodule ℚ Poly where
  carrier := {f | f ∈ lie2 ∧ HasWeight n f ∧ endingInY f ∈ lieY ∧ (Even n → depthPart 1 f = 0)}
  zero_mem' := by
    refine ⟨lie2.zero_mem, ?_, ?_, ?_⟩
    · intro w h; exact absurd (by simp [coeffAt]) h
    · have : endingInY 0 = 0 := by
        apply MonoidAlgebra.coeff_injective; ext w; simp [endingInY, Finsupp.filter_apply]
      rw [this]; exact lieY.zero_mem
    · intro _
      apply MonoidAlgebra.coeff_injective; ext w; simp [depthPart, Finsupp.filter_apply]
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨lie2.add_mem ha1 hb1, ?_, ?_, ?_⟩
    · intro w h
      by_contra hw
      apply h
      have e : coeffAt (a + b) w = coeffAt a w + coeffAt b w := by simp [coeffAt]
      rw [e, not_not.mp (mt (ha2 w) hw), not_not.mp (mt (hb2 w) hw), add_zero]
    · have : endingInY (a + b) = endingInY a + endingInY b := by
        simp [endingInY, Finsupp.filter_add]
      rw [this]; exact lieY.add_mem ha3 hb3
    · intro hn
      have : depthPart 1 (a + b) = depthPart 1 a + depthPart 1 b := by
        simp [depthPart, Finsupp.filter_add]
      rw [this, ha4 hn, hb4 hn, add_zero]
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3, ha4⟩
    refine ⟨lie2.smul_mem c ha1, ?_, ?_, ?_⟩
    · intro w h
      have e : coeffAt (c • a) w = c * coeffAt a w := by simp [coeffAt]
      exact ha2 w fun h0 => h (by rw [e, h0, mul_zero])
    · have : endingInY (c • a) = c • endingInY a := by
        simp [endingInY, Finsupp.filter_smul]
      rw [this]; exact lieY.smul_mem c ha3
    · intro hn
      have : depthPart 1 (c • a) = c • depthPart 1 a := by
        simp [depthPart, Finsupp.filter_smul]
      rw [this, ha4 hn, smul_zero]

/-! ### The Grothendieck–Teichmüller Lie algebra and its depth-graded version -/

/-- The generator `t i j` before the relations are imposed. -/
noncomputable def preT (i j : Fin 4) : FreeLieAlgebra ℚ (Fin 4 × Fin 4) :=
  FreeLieAlgebra.of ℚ (i, j)

/-- The defining relations of the Drinfeld–Kohno Lie algebra on four strands: `t i i = 0`,
`t i j = t j i`, `[t i j, t i k + t j k] = 0` for distinct `i, j, k`, and `[t i j, t k l] = 0` for
distinct `i, j, k, l`. An element `a` with `DKRel a` is set to zero. -/
inductive DKRel : FreeLieAlgebra ℚ (Fin 4 × Fin 4) → Prop
  | diag (i : Fin 4) : DKRel (preT i i)
  | symm (i j : Fin 4) : DKRel (preT i j - preT j i)
  | triple (i j k : Fin 4) : i ≠ j → i ≠ k → j ≠ k → DKRel ⁅preT i j, preT i k + preT j k⁆
  | comm (i j k l : Fin 4) : i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      DKRel ⁅preT i j, preT k l⁆

/-- The Lie ideal generated by the relations. -/
noncomputable def dkIdeal : LieIdeal ℚ (FreeLieAlgebra ℚ (Fin 4 × Fin 4)) :=
  LieSubmodule.lieSpan ℚ (FreeLieAlgebra ℚ (Fin 4 × Fin 4)) {a | DKRel a}

/-- The Drinfeld–Kohno Lie algebra `t₄` (Lie algebra of infinitesimal pure braids, four strands). -/
abbrev T4 := FreeLieAlgebra ℚ (Fin 4 × Fin 4) ⧸ dkIdeal

/-- The generator `t i j` of `t₄`, with strands numbered `0, 1, 2, 3`. -/
noncomputable def t (i j : Fin 4) : T4 := LieSubmodule.Quotient.mk (preT i j)

/-- Substitution `ψ(a, b)`: the value of the Lie polynomial `ψ` at `x = a`, `y = b`. -/
noncomputable def subst {L : Type} [LieRing L] [LieAlgebra ℚ L] (a b : L) :
    FreeLieAlgebra ℚ Letter →ₗ⁅ℚ⁆ L :=
  FreeLieAlgebra.lift ℚ fun c => match c with
    | Letter.x => a
    | Letter.y => b

/-- The generator `x` of the free Lie algebra. -/
noncomputable def gx : FreeLieAlgebra ℚ Letter := FreeLieAlgebra.of ℚ Letter.x

/-- The generator `y` of the free Lie algebra. -/
noncomputable def gy : FreeLieAlgebra ℚ Letter := FreeLieAlgebra.of ℚ Letter.y

/-- The weight `n` component of the Grothendieck–Teichmüller Lie algebra: Lie polynomials `ψ(x, y)`
of weight `n` with
* `ψ(x, y) + ψ(y, x) = 0`,
* `ψ(x, y) + ψ(y, z) + ψ(z, x) = 0` for `z = -x - y`,
* the pentagon relation in `t₄` (strands numbered `1, 2, 3, 4` here, `0, 1, 2, 3` in the code):
  `ψ(t₁₂, t₂₃ + t₂₄) + ψ(t₁₃ + t₂₃, t₃₄) = ψ(t₂₃, t₃₄) + ψ(t₁₂ + t₁₃, t₂₄ + t₃₄) + ψ(t₁₂, t₂₃)`. -/
noncomputable def grt (n : ℕ) : Submodule ℚ (FreeLieAlgebra ℚ Letter) where
  carrier := {ψ | HasWeight n (toPoly ψ) ∧
    subst gx gy ψ + subst gy gx ψ = 0 ∧
    subst gx gy ψ + subst gy (-gx - gy) ψ + subst (-gx - gy) gx ψ = 0 ∧
    subst (t 0 1) (t 1 2 + t 1 3) ψ + subst (t 0 2 + t 1 2) (t 2 3) ψ =
      subst (t 1 2) (t 2 3) ψ + subst (t 0 1 + t 0 2) (t 1 3 + t 2 3) ψ + subst (t 0 1) (t 1 2) ψ}
  zero_mem' := by
    refine ⟨?_, by simp, by simp, by simp⟩
    intro w h; exact absurd (by simp [coeffAt]) h
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w h
      by_contra hw
      apply h
      have e : coeffAt (toPoly (a + b)) w = coeffAt (toPoly a) w + coeffAt (toPoly b) w := by
        simp [coeffAt]
      rw [e, not_not.mp (mt (ha1 w) hw), not_not.mp (mt (hb1 w) hw), add_zero]
    · simp only [map_add]
      linear_combination (norm := module) ha2 + hb2
    · simp only [map_add]
      linear_combination (norm := module) ha3 + hb3
    · simp only [map_add]
      linear_combination (norm := module) ha4 + hb4
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3, ha4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w h
      have e : coeffAt (toPoly (c • a)) w = c * coeffAt (toPoly a) w := by simp [coeffAt]
      exact ha1 w fun h0 => h (by rw [e, h0, mul_zero])
    · simp only [map_smul, ← smul_add, ha2, smul_zero]
    · simp only [map_smul, ← smul_add, ha3, smul_zero]
    · simp only [map_smul, ← smul_add, ha4]

/-- The weight `n` component of the depth-graded Grothendieck–Teichmüller Lie algebra: the span of
the lowest-depth parts of the elements of `grt n`. For `ψ` without terms of depth `< r`, the part of
depth `r` represents its class in `gr^r`; the parts for different `r` are linearly independent, so
this span is the direct sum over `r` of the graded pieces `gr^r (grt n)`. -/
noncomputable def grGrt (n : ℕ) : Submodule ℚ Poly :=
  Submodule.span ℚ {p | ∃ ψ ∈ grt n, ∃ r : ℕ,
    (∀ s < r, depthPart s (toPoly ψ) = 0) ∧ p = depthPart r (toPoly ψ)}

/-- For every `n ≥ 2`: `dim lkv_n = dim lds_n = dim grt_n` (depth-graded). -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    Module.finrank ℚ (lkv n) = Module.finrank ℚ (lds n) ∧
    Module.finrank ℚ (lds n) = Module.finrank ℚ (grGrt n) := by
  sorry

end OMA.S_raphael_schneps_lkv_graded_dimensions_conjecture
