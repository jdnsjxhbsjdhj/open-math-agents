import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Generators for Hecke algebra quotients

Source: https://mathoverflow.net/questions/26195

We formalize the question of whether, for the `(k, r)`-quotient `H_n^{(k, r)}(q)` of the type-`A`
Iwahori-Hecke algebra `H_n(q)` at a primitive `r`-th root of unity `q ∈ ℂ` (Wenzl 1988;
Goodman-Wenzl 1990), the kernel of `H_n(q) → H_n^{(k, r)}(q)` is generated as a two-sided ideal by
just the two idempotent projections corresponding to the `1`-row Young diagram of length
`r - k + 1` and the `1`-column Young diagram of length `k + 1` (in the nontrivial regime `2 ≤ k`
and `k + 2 ≤ r`, where both quantum factorials `[r - k + 1]_q!` and `[k + 1]_{q⁻¹}!` are nonzero so
that both projections are defined).
-/

namespace OMA.S_mo_26195

/-- Defining quadratic, braid, and far-commutation relations of the type-`A` Iwahori-Hecke algebra
`H_n(q)` over `ℂ` on standard generators `T_0, …, T_{n - 2}` with `(T_i - q)(T_i + 1) = 0`. -/
inductive HeckeRel (q : ℂ) (n : ℕ) :
    FreeAlgebra ℂ (Fin (n - 1)) → FreeAlgebra ℂ (Fin (n - 1)) → Prop
  | quad (i : Fin (n - 1)) :
      HeckeRel q n
        ((FreeAlgebra.ι ℂ i - algebraMap ℂ (FreeAlgebra ℂ (Fin (n - 1))) q) *
          (FreeAlgebra.ι ℂ i + 1))
        0
  | braid (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      HeckeRel q n
        (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)
        (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j)
  | comm (i j : Fin (n - 1)) (h : i.1 + 2 ≤ j.1) :
      HeckeRel q n
        (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j)
        (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

/-- The type-`A` Iwahori-Hecke algebra `H_n(q)` over `ℂ` on `n` strands. -/
abbrev HeckeAlgebra (q : ℂ) (n : ℕ) : Type :=
  RingQuot (HeckeRel q n)

/-- The `i`-th standard Coxeter generator `T_i ∈ H_n(q)` (`0 ≤ i < n - 1`). -/
noncomputable def heckeGen (q : ℂ) {n : ℕ} (i : Fin (n - 1)) : HeckeAlgebra q n :=
  RingQuot.mkAlgHom ℂ (HeckeRel q n) (FreeAlgebra.ι ℂ i)

/-- Auxiliary lift `FreeAlgebra ℂ (Fin (m - 1)) →ₐ[ℂ] H_n(q)` for `m ≤ n`. -/
noncomputable def heckeInclFree (q : ℂ) {m n : ℕ} (h : m ≤ n) :
    FreeAlgebra ℂ (Fin (m - 1)) →ₐ[ℂ] HeckeAlgebra q n :=
  FreeAlgebra.lift ℂ fun i : Fin (m - 1) =>
    heckeGen q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right h 1)⟩

/-- The canonical parabolic inclusion `H_m(q) →ₐ[ℂ] H_n(q)` (`m ≤ n`) mapping `T_i ↦ T_i`. -/
noncomputable def heckeIncl (q : ℂ) {m n : ℕ} (h : m ≤ n) :
    HeckeAlgebra q m →ₐ[ℂ] HeckeAlgebra q n :=
  RingQuot.liftAlgHom ℂ ⟨heckeInclFree q h, fun {_ _} hxy =>
  HeckeRel.rec
    (fun i =>
      let i' : Fin (n - 1) := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right h 1)⟩
      let mk := RingQuot.mkAlgHom ℂ (HeckeRel q n)
      let lhs :=
        (FreeAlgebra.ι ℂ i' - algebraMap ℂ (FreeAlgebra ℂ (Fin (n - 1))) q) *
          (FreeAlgebra.ι ℂ i' + 1)
      have hmap : heckeInclFree q h
          ((FreeAlgebra.ι ℂ i - algebraMap ℂ (FreeAlgebra ℂ (Fin (m - 1))) q) *
            (FreeAlgebra.ι ℂ i + 1)) = mk lhs :=
        (map_mul (heckeInclFree q h) _ _).trans
          ((congrArg₂ (· * ·)
              ((map_sub (heckeInclFree q h) _ _).trans
                ((congrArg₂ (· - ·) (FreeAlgebra.lift_ι_apply _ i)
                    ((AlgHom.commutes (heckeInclFree q h) q).trans
                      (AlgHom.commutes mk q).symm)).trans
                  (map_sub mk _ _).symm))
              ((map_add (heckeInclFree q h) _ _).trans
                ((congrArg₂ (· + ·) (FreeAlgebra.lift_ι_apply _ i)
                    ((map_one (heckeInclFree q h)).trans (map_one mk).symm)).trans
                  (map_add mk _ _).symm))).trans
            (map_mul mk _ _).symm)
      hmap.trans
        ((RingQuot.mkAlgHom_rel ℂ (HeckeRel.quad i')).trans
          ((map_zero mk).trans (map_zero (heckeInclFree q h)).symm)))
    (fun i j hij =>
      let i' : Fin (n - 1) := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right h 1)⟩
      let j' : Fin (n - 1) := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right h 1)⟩
      let mk := RingQuot.mkAlgHom ℂ (HeckeRel q n)
      have triple : ∀ a b c : Fin (m - 1),
          heckeInclFree q h (FreeAlgebra.ι ℂ a * FreeAlgebra.ι ℂ b * FreeAlgebra.ι ℂ c) =
            mk (FreeAlgebra.ι ℂ ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le_sub_right h 1)⟩ *
              FreeAlgebra.ι ℂ ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.sub_le_sub_right h 1)⟩ *
              FreeAlgebra.ι ℂ ⟨c.1, Nat.lt_of_lt_of_le c.2 (Nat.sub_le_sub_right h 1)⟩) :=
        fun a b c =>
          (map_mul (heckeInclFree q h) _ _).trans
            ((congrArg₂ (· * ·)
                ((map_mul (heckeInclFree q h) _ _).trans
                  ((congrArg₂ (· * ·) (FreeAlgebra.lift_ι_apply _ a)
                      (FreeAlgebra.lift_ι_apply _ b)).trans
                    (map_mul mk _ _).symm))
                (FreeAlgebra.lift_ι_apply _ c)).trans
              (map_mul mk _ _).symm)
      (triple i j i).trans
        ((RingQuot.mkAlgHom_rel ℂ (HeckeRel.braid i' j' hij)).trans (triple j i j).symm))
    (fun i j hij =>
      let i' : Fin (n - 1) := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right h 1)⟩
      let j' : Fin (n - 1) := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right h 1)⟩
      let mk := RingQuot.mkAlgHom ℂ (HeckeRel q n)
      have pair : ∀ a b : Fin (m - 1),
          heckeInclFree q h (FreeAlgebra.ι ℂ a * FreeAlgebra.ι ℂ b) =
            mk (FreeAlgebra.ι ℂ ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le_sub_right h 1)⟩ *
              FreeAlgebra.ι ℂ ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.sub_le_sub_right h 1)⟩) :=
        fun a b =>
          (map_mul (heckeInclFree q h) _ _).trans
            ((congrArg₂ (· * ·) (FreeAlgebra.lift_ι_apply _ a)
                (FreeAlgebra.lift_ι_apply _ b)).trans
              (map_mul mk _ _).symm)
      (pair i j).trans
        ((RingQuot.mkAlgHom_rel ℂ (HeckeRel.comm i' j' hij)).trans (pair j i).symm))
    hxy⟩

/-- The quantum integer `[m]_q = 1 + q + ⋯ + q^{m - 1}` and quantum factorial
`[m]_q! = [1]_q [2]_q ⋯ [m]_q`. -/
def qNumber (q : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range m, q ^ j

/-- The quantum factorial `[m]_q! = ∏_{j = 1}^m [j]_q`. -/
def qFactorial (q : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, qNumber q (j + 1)

/-- Ascending reduced Coxeter product `T_a T_{a + 1} ⋯ T_{a + len - 1} ∈ H_n(q)` of the
transposition cycle `s_a s_{a + 1} ⋯ s_{a + len - 1}`. -/
noncomputable def ascGenProd (q : ℂ) (n : ℕ) : ℕ → ℕ → HeckeAlgebra q n
  | _, 0 => 1
  | a, len + 1 =>
      if h : a + 1 < n then
        heckeGen q ⟨a, Nat.lt_sub_of_add_lt h⟩ * ascGenProd q n (a + 1) len
      else 1

/-- The unnormalized `q`-symmetrizer `∑_{w ∈ S_m} T_w ∈ H_m(q)`, factored along left cosets of
`S_{m - 1}` in `S_m`. -/
noncomputable def rowSymSum (q : ℂ) : (m : ℕ) → HeckeAlgebra q m
  | 0 => 1
  | m + 1 =>
      (∑ j ∈ Finset.range (m + 1), ascGenProd q (m + 1) (m - j) j) *
        heckeIncl q (Nat.le_succ m) (rowSymSum q m)

/-- The idempotent projection `(1 / [m]_q!) ∑_{w ∈ S_m} T_w ∈ H_m(q)` onto the `1`-row Young
diagram `(m)` of length `m` (characterized by `T_i p = p T_i = q p` for all `i < m - 1`). -/
noncomputable def rowProjector (q : ℂ) (m : ℕ) : HeckeAlgebra q m :=
  (qFactorial q m)⁻¹ • rowSymSum q m

/-- The unnormalized `q`-antisymmetrizer `∑_{w ∈ S_m} (-q)^{-ℓ(w)} T_w ∈ H_m(q)`, factored along
left cosets of `S_{m - 1}` in `S_m`. -/
noncomputable def colAntisymSum (q : ℂ) : (m : ℕ) → HeckeAlgebra q m
  | 0 => 1
  | m + 1 =>
      (∑ j ∈ Finset.range (m + 1), ((-q)⁻¹ ^ j) • ascGenProd q (m + 1) (m - j) j) *
        heckeIncl q (Nat.le_succ m) (colAntisymSum q m)

/-- The idempotent projection `(1 / [m]_{q⁻¹}!) ∑_{w ∈ S_m} (-q)^{-ℓ(w)} T_w ∈ H_m(q)` onto the
`1`-column Young diagram `(1^m)` of length `m` (characterized by `T_i p = p T_i = -p` for all
`i < m - 1`). -/
noncomputable def colProjector (q : ℂ) (m : ℕ) : HeckeAlgebra q m :=
  (qFactorial q⁻¹ m)⁻¹ • colAntisymSum q m

/-- The set of (at most two) projections in `H_n(q)` corresponding to the `1`-row Young diagram of
length `r - k + 1` (present when `r - k + 1 ≤ n`) and the `1`-column Young diagram of length
`k + 1` (present when `k + 1 ≤ n`). -/
def twoProjectorGenerators (q : ℂ) (k r n : ℕ) : Set (HeckeAlgebra q n) :=
  {x | (∃ h : r - k + 1 ≤ n, x = heckeIncl q h (rowProjector q (r - k + 1))) ∨
       (∃ h : k + 1 ≤ n, x = heckeIncl q h (colProjector q (k + 1)))}

/-- A `k`-row shape `μ = (μ_0 ≥ ⋯ ≥ μ_{k - 1} ≥ 0)` is `(k, r)`-admissible in the sense of Wenzl
if it has at most `k` rows and satisfies `μ_0 - μ_{k - 1} ≤ r - k`. -/
def IsKRAdmissibleShape (k r : ℕ) (μ : Fin k → ℕ) : Prop :=
  Antitone μ ∧ ∀ i j : Fin k, μ i - μ j ≤ r - k

/-- The type `Λ_n^{(k, r)}` of `(k, r)`-admissible Young diagrams of size `n`. -/
def KRDiagram (k r n : ℕ) : Type :=
  {lam : Fin k → ℕ // IsKRAdmissibleShape k r lam ∧ ∑ i : Fin k, lam i = n}

/-- The shape formed by the first `m` entries of a row-recording sequence `row : Fin n → Fin k`. -/
def prefixShape {k n : ℕ} (row : Fin n → Fin k) (m : ℕ) (i : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun s => s.1 < m ∧ row s = i).card

/-- A `(k, r)`-admissible standard Young tableau of shape `lam ∈ Λ_n^{(k, r)}`: every prefix shape
for `0 ≤ m ≤ n` is `(k, r)`-admissible and the full shape is `lam`. -/
def IsKRTableau {k r n : ℕ} (lam : KRDiagram k r n) (row : Fin n → Fin k) : Prop :=
  (∀ m ≤ n, IsKRAdmissibleShape k r (prefixShape row m)) ∧ prefixShape row n = lam.1

/-- The finite type of `(k, r)`-admissible standard Young tableaux of shape `lam ∈ Λ_n^{(k, r)}`. -/
def KRTableau {k r n : ℕ} (lam : KRDiagram k r n) : Type :=
  {row : Fin n → Fin k // IsKRTableau lam row}

noncomputable instance instFintypeKRTableau {k r n : ℕ} (lam : KRDiagram k r n) :
    Fintype (KRTableau lam) :=
  letI : DecidablePred (IsKRTableau lam) := Classical.decPred _
  Subtype.fintype (IsKRTableau lam)

/-- The underlying `ℂ`-vector space `V_lam^{(k, r)}` of Wenzl's irreducible `(k, r)`-representation
indexed by `lam ∈ Λ_n^{(k, r)}`, with basis indexed by `KRTableau lam`. -/
abbrev KRModule {k r n : ℕ} (lam : KRDiagram k r n) : Type :=
  KRTableau lam → ℂ

/-- Content `col - row` (zero-indexed) of the `s`-th box added in `row : Fin n → Fin k`. -/
def boxContent {k n : ℕ} (row : Fin n → Fin k) (s : Fin n) : ℤ :=
  (prefixShape row s.1 (row s) : ℤ) - (row s : ℤ)

/-- Young seminormal diagonal coefficient `a_d(q) = (q - 1) / (1 - q^{-d})`. -/
noncomputable def axialCoeff (q : ℂ) (d : ℤ) : ℂ :=
  (q - 1) / (1 - q ^ (-d))

/-- Transposition of entries `i` and `i + 1` in a row-recording sequence `Fin n → Fin k`. -/
def swapEntry {k n : ℕ} (row : Fin n → Fin k) (i : Fin (n - 1)) : Fin n → Fin k :=
  row ∘ Equiv.swap
    ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
    ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩

/-- Action of `T_i` on the basis vector `e_t` in the seminormal form of Wenzl's irreducible
`(k, r)`-representation `V_lam^{(k, r)}`. -/
noncomputable def wenzlBasisAction (q : ℂ) {k r n : ℕ} (lam : KRDiagram k r n)
    (i : Fin (n - 1)) (t : KRTableau lam) : KRModule lam :=
  letI : DecidableEq (KRTableau lam) := Classical.decEq _
  let s0 : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
  let s1 : Fin n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  let a : ℂ := axialCoeff q (boxContent t.1 s1 - boxContent t.1 s0)
  let sw : Fin n → Fin k := swapEntry t.1 i
  fun u => (if u = t then a else 0) + (if u.1 = sw ∧ sw ≠ t.1 then 1 + a else 0)

/-- The linear operator representing `T_i` on `V_lam^{(k, r)}`. -/
noncomputable def wenzlGenOp (q : ℂ) {k r n : ℕ} (lam : KRDiagram k r n)
    (i : Fin (n - 1)) : Module.End ℂ (KRModule lam) where
  toFun v u := ∑ t : KRTableau lam, v t * wenzlBasisAction q lam i t u
  map_add' v w :=
    funext fun u =>
      (Finset.sum_congr rfl fun t _ => add_mul (v t) (w t) (wenzlBasisAction q lam i t u)).trans
        Finset.sum_add_distrib
  map_smul' c v :=
    funext fun u =>
      (Finset.sum_congr rfl fun t _ => mul_assoc c (v t) (wenzlBasisAction q lam i t u)).trans
        (Finset.mul_sum Finset.univ (fun t => v t * wenzlBasisAction q lam i t u) c).symm

/-- The kernel of Wenzl's `(k, r)`-quotient `H_n(q) ↠ H_n^{(k, r)}(q)`, i.e. the joint kernel of
the irreducible `(k, r)`-representations `V_lam^{(k, r)}` as `lam` ranges over `Λ_n^{(k, r)}`. -/
def krQuotientKernel (q : ℂ) (k r n : ℕ) : TwoSidedIdeal (HeckeAlgebra q n) :=
  TwoSidedIdeal.mk'
    {x : HeckeAlgebra q n |
      ∀ (lam : KRDiagram k r n)
        (ρ : HeckeAlgebra q n →ₐ[ℂ] Module.End ℂ (KRModule lam)),
        (∀ i : Fin (n - 1), ρ (heckeGen q i) = wenzlGenOp q lam i) → ρ x = 0}
    (fun _ ρ _ => map_zero ρ)
    (fun hx hy lam ρ hρ =>
      (map_add ρ _ _).trans
        ((congrArg₂ (· + ·) (hx lam ρ hρ) (hy lam ρ hρ)).trans (add_zero 0)))
    (fun hx lam ρ hρ =>
      (map_neg ρ _).trans ((congrArg Neg.neg (hx lam ρ hρ)).trans neg_zero))
    (fun {a _} hx lam ρ hρ =>
      (map_mul ρ a _).trans ((congrArg (ρ a * ·) (hx lam ρ hρ)).trans (mul_zero (ρ a))))
    (fun {_ b} hx lam ρ hρ =>
      (map_mul ρ _ b).trans ((congrArg (· * ρ b) (hx lam ρ hρ)).trans (zero_mul (ρ b))))

/-- For all `k, r, n : ℕ` with `2 ≤ k` and `k + 2 ≤ r` and every primitive `r`-th root of unity
`q ∈ ℂ`, the kernel of the `(k, r)`-quotient of the type-`A` Iwahori-Hecke algebra `H_n(q)` is
generated as a two-sided ideal by the `1`-row projection of length `r - k + 1` and the `1`-column
projection of length `k + 1`. -/
theorem main :
    ∀ (k r n : ℕ), 2 ≤ k → k + 2 ≤ r →
      ∀ (q : ℂ), IsPrimitiveRoot q r →
        krQuotientKernel q k r n =
          TwoSidedIdeal.span (twoProjectorGenerators q k r n) := by
  sorry

end OMA.S_mo_26195
