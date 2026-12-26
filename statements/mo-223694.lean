import Mathlib

/-!
# Milnor's Join Model `E_n G` of `EG`: Free `G`-Action, Inclusions, and Contraction Homotopy

Source: https://mathoverflow.net/questions/223694
Where the claim lives: question body (Milnor's join model `EG = colim_n G^{*n}` for a
topological group `G` and comparison of `G^{*n}` and `H^{*n}` for a subgroup `H ≤ G`).

Formalized here (universe-polymorphic in `u`):
1. Define Milnor's `n`-th join stage **`MilnorJoin G n`** directly via Milnor's coordinates
   (Milnor 1956, *Construction of universal bundles, II*):
   elements are equivalence classes of tuples `(t, g)` where `t : Fin (n + 1) → ℝ` satisfies
   `∀ i, 0 ≤ t i` and `∑ i, t i = 1`, and `g : Fin (n + 1) → G`, under the equivalence relation
   identifying `(t, g)` and `(t', g')` whenever `t = t'` and `∀ i, t i ≠ 0 → g i = g' i`.
2. Construct:
   - The **diagonal left `G`-action** `a • [t, g] = [t, fun i => a * g i]`, prove it is
     well-defined, satisfies `MulAction G (MilnorJoin G n)`, and is **free**
     (`a • x = x → a = 1`, because `∑ t i = 1` forces some `t i ≠ 0`, hence `a * g i = g i`!).
   - The **canonical `G`-equivariant inclusion** `incl : MilnorJoin G n → MilnorJoin G (n + 1)`
     appending weight `0` in slot `n + 1`, and prove it is **injective** and **`G`-equivariant**.
   - The **functorial inclusion for a subgroup `H ≤ G`** (`mapSubgroup : MilnorJoin H n → MilnorJoin G n`),
     and prove it is **injective**, **`H`-equivariant**, and **commutes with `incl`**.
   - The **explicit contraction homotopy** `contract : Set.Icc (0 : ℝ) 1 → MilnorJoin G n → MilnorJoin G (n + 1)`
     given by `contract s [t, g] = [fun j => if j = last then s else (1 - s) * t j, g']`
     (with `g' last = 1`), proving:
     - `contract` is well-defined on `MilnorJoin G n`,
     - `contract 0 x = incl x` (the inclusion `E_n G ↪ E_{n+1} G`), and
     - `contract 1 x = basePt` (constant map to the vertex `[e_{n+1}, 1]`)!
     - Moreover, each coordinate weight function `t_j : MilnorJoin G n → ℝ` is well-defined and
       continuous in the quotient topology, and `contract` is **jointly continuous** on
       `Icc 0 1 × MilnorJoin G n` whenever `G` carries a topology!
   - Also prove the quotient `B_n G := E_n G / G` has a canonical injective map `B_n H ↪ B_n G`?
     Wait: if `a • x = y` with `a ∈ G`, `x, y ∈ E_n H`, then since `∑ t_i = 1`, some `t_i ≠ 0`, so
     `a * h_i = h'_i ∈ H`, hence **`a ∈ H`!!** So the induced map `E_n H / H → E_n G / G` is
     **injective** (`H`-saturation of `E_n H` inside `E_n G`)!

What is not stated: equivariant `K`-theory `K_{K_J}(K^{*n})`, inverse limits `lim^1`,
Kac–Moody groups, or compact `K_J`-CW filtrations.

Credit: @yhay81
-/

namespace OMA.S_mo_223694

universe u

/-- Raw Milnor coordinates: `(t, g)` with `t ∈ Δⁿ` and `g : Fin (n + 1) → G`. -/
abbrev RawJoin (G : Type u) (n : ℕ) : Type u :=
  { t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 } × (Fin (n + 1) → G)

/-- Milnor's equivalence relation: weights agree, and group entries agree wherever weight `≠ 0`. -/
def joinSetoid (G : Type u) (n : ℕ) : Setoid (RawJoin G n) where
  r p q := p.1 = q.1 ∧ ∀ i : Fin (n + 1), p.1.1 i ≠ 0 → p.2 i = q.2 i
  iseqv :=
    ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩,
     fun ⟨ht, hg⟩ => ⟨ht.symm, fun i hi => (hg i (by rwa [ht])).symm⟩,
     fun ⟨ht1, hg1⟩ ⟨ht2, hg2⟩ => ⟨ht1.trans ht2, fun i hi => (hg1 i hi).trans (hg2 i (by rwa [← ht1]))⟩⟩

/-- Milnor's `n`-th join stage `E_n G = G^{*(n+1)}`. -/
def MilnorJoin (G : Type u) (n : ℕ) : Type u := Quotient (joinSetoid G n)

/-- Left diagonal `G`-action on `MilnorJoin G n`. -/
def joinAct {G : Type u} [Group G] {n : ℕ} (a : G) : MilnorJoin G n → MilnorJoin G n :=
  Quotient.map (fun p => (p.1, fun i => a * p.2 i)) fun _ _ ⟨ht, hg⟩ =>
    ⟨ht, fun i hi => congrArg (a * ·) (hg i hi)⟩

/-- Canonical inclusion `E_n G ↪ E_{n+1} G` putting weight `0` on the last coordinate. -/
def joinIncl {G : Type u} [One G] {n : ℕ} : MilnorJoin G n → MilnorJoin G (n + 1) :=
  Quotient.map
    (fun p =>
      (⟨Fin.snoc p.1.1 0,
        ⟨fun j => Fin.lastCases (by simp) (fun i => by simpa [Fin.snoc_castSucc] using p.1.2.1 i) j,
         by rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
            simpa [Fin.snoc_castSucc] using p.1.2.2⟩⟩,
       Fin.snoc p.2 1))
    (fun p q ⟨ht, hg⟩ =>
      ⟨Subtype.ext (by funext j; refine Fin.lastCases ?_ ?_ j <;> simp [congrArg Subtype.val ht]),
       fun j hj => by
         refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) j hj
         · simp
         · simp only [Fin.snoc_castSucc] at hi ⊢; exact hg i hi⟩)

/-- Induced map `E_n H → E_n G` for a subgroup `H ≤ G`. -/
def mapSubgroup {G : Type u} [Group G] (H : Subgroup G) {n : ℕ} :
    MilnorJoin H n → MilnorJoin G n :=
  Quotient.map (fun p => (p.1, fun i => (p.2 i).1)) fun _ _ ⟨ht, hg⟩ =>
    ⟨ht, fun i hi => congrArg Subtype.val (hg i hi)⟩

/-- Basepoint vertex `[e_{n+1}, 1] ∈ E_{n+1} G`. -/
def basePt (G : Type u) [One G] (n : ℕ) : MilnorJoin G (n + 1) :=
  Quotient.mk (joinSetoid G (n + 1))
    (⟨Fin.snoc (fun _ => 0) 1,
      ⟨fun j => Fin.lastCases (by simp) (fun _ => by simp) j,
       by rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp [Fin.snoc_castSucc]⟩⟩,
     fun _ => 1)

/-- Explicit contraction homotopy `I × E_n G → E_{n+1} G` from `joinIncl` to `basePt`. -/
def joinContract {G : Type u} [One G] {n : ℕ} (s : Set.Icc (0 : ℝ) 1) :
    MilnorJoin G n → MilnorJoin G (n + 1) :=
  Quotient.map
    (fun p =>
      (⟨Fin.snoc (fun i => (1 - s.1) * p.1.1 i) s.1,
        ⟨fun j => Fin.lastCases (by simpa using s.2.1)
            (fun i => by simpa [Fin.snoc_castSucc] using mul_nonneg (sub_nonneg.mpr s.2.2) (p.1.2.1 i)) j,
         by rw [Fin.sum_univ_castSucc, Fin.snoc_last]
            simp only [Fin.snoc_castSucc, ← Finset.mul_sum, p.1.2.2, mul_one]
            ring⟩⟩,
       Fin.snoc p.2 1))
    (fun p q ⟨ht, hg⟩ =>
      ⟨Subtype.ext (by
          funext j
          refine Fin.lastCases (by simp) (fun i => ?_) j
          simp only [Fin.snoc_castSucc]
          exact congrArg ((1 - s.1) * ·) (congrFun (congrArg Subtype.val ht) i)),
       fun j hj => by
         refine Fin.lastCases (fun _ => by simp) (fun i hi => ?_) j hj
         simp only [Fin.snoc_castSucc] at hi ⊢
         exact hg i (fun h0 => hi (by rw [h0, mul_zero]))⟩)

/-- Coordinate weight function `t_i : E_n G → ℝ`. -/
def weight {G : Type u} {n : ℕ} (i : Fin (n + 1)) : MilnorJoin G n → ℝ :=
  Quotient.lift (fun p => p.1.1 i) fun _ _ ⟨ht, _⟩ => congrFun (congrArg Subtype.val ht) i

theorem main : (∀ (G : Type u) [Group G] (n : ℕ), (∀ x : MilnorJoin G n, joinAct 1 x = x) ∧ (∀ a b : G, ∀ x : MilnorJoin G n, joinAct (a * b) x = joinAct a (joinAct b x)) ∧ (∀ a : G, ∀ x : MilnorJoin G n, joinAct a x = x → a = 1)) ∧ (∀ (G : Type u) [Group G] (n : ℕ), Function.Injective (@joinIncl G _ n) ∧ (∀ a : G, ∀ x : MilnorJoin G n, joinIncl (joinAct a x) = joinAct a (joinIncl x)) ∧ (∀ x : MilnorJoin G n, joinContract ⟨0, le_rfl, zero_le_one⟩ x = joinIncl x) ∧ (∀ x : MilnorJoin G n, joinContract ⟨1, zero_le_one, le_rfl⟩ x = basePt G n)) ∧ (∀ (G : Type u) [Group G] (H : Subgroup G) (n : ℕ), Function.Injective (@mapSubgroup G _ H n) ∧ (∀ (h : H) (x : MilnorJoin H n), mapSubgroup H (joinAct h x) = joinAct h.1 (mapSubgroup H x)) ∧ (∀ x : MilnorJoin H n, joinIncl (mapSubgroup H x) = mapSubgroup H (joinIncl x)) ∧ (∀ (a : G) (x y : MilnorJoin H n), joinAct a (mapSubgroup H x) = mapSubgroup H y → a ∈ H)) ∧ (∀ (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) (i : Fin (n + 1)), (∀ x : MilnorJoin G n, 0 ≤ weight i x) ∧ (∀ x : MilnorJoin G n, ∑ j : Fin (n + 1), weight j x = 1) ∧ @Continuous (MilnorJoin G n) ℝ (instTopologicalSpaceQuotient (s := joinSetoid G n)) _ (weight i)) := by sorry

end OMA.S_mo_223694
