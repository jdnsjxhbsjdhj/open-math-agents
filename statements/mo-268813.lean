import Mathlib

/-!
# Extendibility mappings which act nontrivially on each other

Source: https://mathoverflow.net/questions/268813
Credit: @Kay0k1

For λ inaccessible, an extendibility mapping is a map f on V_(λ+1) which for every α > λ is the cut
A ↦ j(A) ∩ V_λ of some elementary embedding j from V_α to some V_β. The post lets Φ(f_1, ..., f_n, λ) say that
(i) the f_i are extendibility mappings with increasing critical points below λ, and (ii) for i < j each embedding
which induces f_j maps f_i to a mapping whose cut is again f_i. It asks whether n extendible cardinals are
equiconsistent with such mappings for which Φ fails.

The theorem reduces the failure of (ii) to a property of one mapping. Assume (i).
(1) If (ii) holds, then f_j fixes f_i(A) for all i < j and all A contained in V_κ, κ the critical point of f_i.
(2) If for some i < j the mapping f_i anticipates κ_j, then (ii) fails. Here f_i anticipates y if for some ℓ contained
in V_κ the set f_i(ℓ) has exactly one pair with first coordinate κ, namely (κ, y). This is what a Laver
function ℓ for κ provides: for each y there is an embedding j with critical point κ and j(ℓ)(κ) = y.
(3) For n at most 1 condition (ii) always holds, so there the question is only meaningful for n at least 2.

Scope: the existence of Laver functions for extendible cardinals, a known theorem, is not formalized, so the
equiconsistency itself is not a formal statement here. In (ii) only those V_α are used which contain the mapping f_i,
since otherwise j(f_i) has no meaning. Elementary embeddings are those of Mathlib, for the
language with one binary relation, interpreted as membership.
-/

namespace OMA.S_mo_268813

open FirstOrder ZFSet

/-- The structure V_α. -/
def Lev (α : Ordinal.{0}) : Type 1 := {x : ZFSet.{0} // x ∈ vonNeumann α}

/-- The binary relation is membership. -/
instance (α : Ordinal.{0}) : Language.graph.Structure (Lev α) where
  RelMap | .adj => fun v => (v 0).1 ∈ (v 1).1

/-- The mapping f, a function on V_(λ+1) coded as a set of pairs, is A ↦ j(A) ∩ V_λ. -/
def IsCut (l : Ordinal.{0}) {α β : Ordinal.{0}} (j : Lev α ↪ₑ[Language.graph] Lev β)
    (f : ZFSet.{0}) : Prop :=
  ∀ a : Lev α, a.1 ⊆ vonNeumann l → pair a.1 ((j a).1 ∩ vonNeumann l) ∈ f

/-- Extendibility mappings. -/
def IsExtMap (l : Ordinal.{0}) (f : ZFSet.{0}) : Prop :=
  IsFunc (vonNeumann (l + 1)) (vonNeumann (l + 1)) f ∧
    ∀ α > l, ∃ β, ∃ j : Lev α ↪ₑ[Language.graph] Lev β, IsCut l j f

/-- The critical point of f is κ: all points of V_κ are fixed and κ is moved. -/
def IsCrit (f : ZFSet.{0}) (κ : Ordinal.{0}) : Prop :=
  (∀ x ∈ vonNeumann κ, pair x x ∈ f) ∧ pair κ.toZFSet κ.toZFSet ∉ f

/-- Condition (i). -/
structure PhiOne (n : ℕ) (f : Fin n → ZFSet.{0}) (κ : Fin n → Ordinal.{0}) (l : Ordinal.{0}) :
    Prop where
  inaccessible : ∃ c : Cardinal.{0}, c.IsInaccessible ∧ l = c.ord
  ext : ∀ i, IsExtMap l (f i)
  crit : ∀ i, IsCrit (f i) (κ i)
  mono : StrictMono κ
  lt : ∀ i, κ i < l

/-- Condition (ii): if j induces f_j, then the cut of j(f_i) is f_i, for all i < j. -/
def PhiTwo (n : ℕ) (f : Fin n → ZFSet.{0}) (l : Ordinal.{0}) : Prop :=
  ∀ i j, i < j → ∀ (α β : Ordinal.{0}) (k : Lev α ↪ₑ[Language.graph] Lev β), l < α → IsCut l k (f j) →
    ∀ F : Lev α, F.1 = f i → ∀ A ⊆ vonNeumann l, ∀ B, pair A B ∈ (k F).1 →
      pair A (B ∩ vonNeumann l) ∈ f i

/-- For some ℓ contained in V_κ the only pair in f(ℓ) with first coordinate κ is (κ, y). -/
def Anticipates (f : ZFSet.{0}) (κ : Ordinal.{0}) (y : ZFSet.{0}) : Prop :=
  ∃ ℓ ⊆ vonNeumann κ, ∃ B, pair ℓ B ∈ f ∧
    ∀ p, (p ∈ B ∧ {κ.toZFSet} ∈ p) ↔ p = pair κ.toZFSet y

theorem main : ∀ (n : ℕ) (f : Fin n → ZFSet.{0}) (κ : Fin n → Ordinal.{0}) (l : Ordinal.{0}),
    PhiOne n f κ l →
      (PhiTwo n f l → ∀ i j, i < j → ∀ A ⊆ vonNeumann (κ i), ∀ B, pair A B ∈ f i →
        pair B B ∈ f j) ∧
      (∀ i j, i < j → Anticipates (f i) (κ i) (κ j).toZFSet → ¬ PhiTwo n f l) ∧
      (n ≤ 1 → PhiTwo n f l) := by
  sorry

end OMA.S_mo_268813
