import OMAStatements.S_mo_401912
import Mathlib
/-
mo-401912
The main statement follows by the accepted reduction R1, which splits the equivalence into the comparable
case (H1) and the failure-of-choice case (H2). Both hypotheses are proved on main.
This file joins accepted files from main, in this order:
1. reductions/mo-401912.R1.lean
2. proofs/mo-401912.R1.H1.lean
3. proofs/mo-401912.R1.H2.lean
Their text is unchanged; the closing theorem of each proof is renamed. The new part is at the end.
Sources, licences and credits are the ones given in the parts below.
-/

-- Part 1: the accepted reduction mo-401912.R1 on main.
section

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_401912_R1

open FirstOrder FirstOrder.Language OMA.S_mo_401912

private theorem realize_formula_relabel {M : Type} [LSet.Structure M]
    {α β : Type} {k : ℕ} (φ : LSet.Formula α) (g : α → β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  change _ ↔ BoundedFormula.Realize φ _ default
  have hx : xs ∘ Fin.castAdd 0 = xs := by
    funext i
    exact congrArg xs (Fin.ext rfl)
  have hy : xs ∘ Fin.natAdd k = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  rw [hx, hy]

private theorem realize_two {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 2)) (a b : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b] = ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private theorem realize_three {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 3)) (a b c : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private theorem reflection_iff {M : Type} [LSet.Structure M] :
    M ⊨ expStrictMono ↔ ∀ (m n pm pn : M),
      isPowerSetF.Realize ![pm, m] → isPowerSetF.Realize ![pn, n] →
      cardLtF.Realize ![pm, pn] → cardLtF.Realize ![m, n] := by
  change BoundedFormula.Realize expStrictMono default (![] : Fin 0 → M) ↔ _
  simp only [expStrictMono, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, isPowerSet, cardLt, realize_two, bv, Sum.elim_inr]
  constructor
  · intro h m n pm pn ha hb hc
    exact h m n pm pn ⟨⟨ha, hb⟩, hc⟩
  · rintro h m n pm pn ⟨⟨ha, hb⟩, hc⟩
    exact h m n pm pn ha hb hc

private theorem injection_of_lt {M : Type} [LSet.Structure M] {a b : M}
    (h : cardLtF.Realize ![a, b]) : ∃ f : M, injectionF.Realize ![f, a, b] := by
  have hh := (BoundedFormula.realize_inf.mp h).1
  simp only [BoundedFormula.realize_ex, injection, realize_three, bv, fv,
    Sum.elim_inr, Sum.elim_inl] at hh
  obtain ⟨f, hf⟩ := hh
  have he : Fin.snoc (α := fun _ : Fin 1 => M) default f 0 = f :=
    Fin.snoc_last (α := fun _ : Fin 1 => M) f default
  exact ⟨f, by simpa only [he, Matrix.cons_val_zero, Matrix.cons_val_one] using hf⟩

/-- The comparable case. The choice alternative supplies comparability internally
by the well-ordering theorem. An injection induces an injection of power sets by
sending each subset to its direct image (using Separation and Replacement). -/
def H1 : Prop :=
  ∀ (M : Type) [LSet.Structure M] [Nonempty M] [M ⊨ ZF] (m n pm pn : M),
    ((M ⊨ AC) ∨ (∃ f : M, injectionF.Realize ![f, m, n]) ∨
      (∃ f : M, injectionF.Realize ![f, n, m])) →
    isPowerSetF.Realize ![pm, m] → isPowerSetF.Realize ![pn, n] →
    cardLtF.Realize ![pm, pn] → cardLtF.Realize ![m, n]

/-- The open remainder: in a model where Choice fails (equivalently, with a
non-well-orderable set), find incomparable exponents with strictly ordered power sets. -/
def H2 : Prop :=
  ∀ (M : Type) [LSet.Structure M] [Nonempty M] [M ⊨ ZF],
    ¬ (M ⊨ AC) → ∃ (m n pm pn : M),
      isPowerSetF.Realize ![pm, m] ∧ isPowerSetF.Realize ![pn, n] ∧
      cardLtF.Realize ![pm, pn] ∧
      (¬ ∃ f : M, injectionF.Realize ![f, m, n]) ∧
      (¬ ∃ f : M, injectionF.Realize ![f, n, m])

theorem main : H1 → H2 → type_of% @OMA.S_mo_401912.main := by
  intro h₁ h₂
  apply Theory.models_sentence_iff.mpr
  intro M
  apply (Sentence.realize_iff (M := M)).mpr
  constructor
  · intro h
    by_contra hn
    obtain ⟨m, n, pm, pn, hm, hn', hp, hmn, _⟩ := h₂ M hn
    exact hmn (injection_of_lt (reflection_iff.mp h m n pm pn hm hn' hp))
  · intro hc
    exact reflection_iff.mpr fun m n pm pn => h₁ M m n pm pn (Or.inl hc)

end OMA.R_mo_401912_R1

end

-- Part 2: the accepted proof of mo-401912.R1.H1 on main.
section

open FirstOrder FirstOrder.Language OMA.S_mo_401912

namespace OMA.Mo401912H1Proof

/-- Semantic membership in a model of `LSet`. -/
private abbrev memM {M : Type} [LSet.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := LSet) memRel ![x, y]

private theorem zf_ax {M : Type} [LSet.Structure M] [hM : M ⊨ ZF]
    {φ : LSet.Sentence} (h : IsZFAxiom φ) : M ⊨ φ :=
  hM.realize_of_mem φ h

private theorem realize_alls_apply {M : Type} [LSet.Structure M] :
    ∀ {n : ℕ} (φ : LSet.BoundedFormula Empty n) (xs : Fin n → M),
      φ.alls.Realize (default : Empty → M) → φ.Realize default xs
  | 0, φ, xs, h => by
    have hxs : xs = default := funext fun i => Fin.elim0 i
    subst hxs
    exact h
  | n + 1, φ, xs, h => by
    have h1 := realize_alls_apply φ.all (Fin.init xs) h
    have h2 := (BoundedFormula.realize_all.mp h1) (xs (Fin.last n))
    simpa only [Fin.snoc_init_self] using h2

private theorem realize_formula_relabel {M : Type} [LSet.Structure M]
    {α β : Type} {k : ℕ} (φ : LSet.Formula α) (g : α → β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  change _ ↔ BoundedFormula.Realize φ _ default
  have hx : xs ∘ Fin.castAdd 0 = xs := by
    funext i
    exact congrArg xs (Fin.ext rfl)
  have hy : xs ∘ Fin.natAdd k = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  rw [hx, hy]

private theorem realize_one {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 1)) (a : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a] φ).Realize v xs ↔ φ.Realize ![Sum.elim v xs a] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a] = ![Sum.elim v xs a] := by
    funext i; fin_cases i; rfl
  rw [h]

private theorem realize_two {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 2)) (a b : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b] = ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_three {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 3)) (a b c : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_five {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 5)) (a b c d e : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c, d, e] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c, d, e] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_six {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 6)) (a b c d e f : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c, d, e, f] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e, Sum.elim v xs f] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c, d, e, f] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e, Sum.elim v xs f] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_mem {M : Type} [LSet.Structure M] {α : Type} {k : ℕ}
    (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (mem a b).Realize v xs ↔ memM (Sum.elim v xs a) (Sum.elim v xs b) := by
  simp only [mem, Relations.boundedFormula₂, Relations.boundedFormula, memM]
  change Structure.RelMap (L := LSet) memRel
    (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) ↔ _
  have h : (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) =
      ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_equal {M : Type} [LSet.Structure M] {α : Type} {k : ℕ}
    (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (equal a b).Realize v xs ↔ Sum.elim v xs a = Sum.elim v xs b := by
  simp only [equal, BoundedFormula.realize_bdEqual, Term.realize_var]

private theorem snoc_0 {M : Type} (xs : Fin 0 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 1 => M) xs a = ![a] := by
  funext i; fin_cases i
  exact Fin.snoc_last (α := fun _ : Fin 1 => M) a xs

private theorem snoc_1 {M : Type} (xs : Fin 1 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 2 => M) xs a = ![xs 0, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 2 => M) a xs 0
  · exact Fin.snoc_last (α := fun _ : Fin 2 => M) a xs

private theorem snoc_2 {M : Type} (xs : Fin 2 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 3 => M) xs a = ![xs 0, xs 1, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => M) a xs 1
  · exact Fin.snoc_last (α := fun _ : Fin 3 => M) a xs

private theorem snoc_3 {M : Type} (xs : Fin 3 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 4 => M) xs a = ![xs 0, xs 1, xs 2, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 2
  · exact Fin.snoc_last (α := fun _ : Fin 4 => M) a xs

private theorem snoc_4 {M : Type} (xs : Fin 4 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 5 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 3
  · exact Fin.snoc_last (α := fun _ : Fin 5 => M) a xs

private theorem snoc_5 {M : Type} (xs : Fin 5 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 6 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, xs 4, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 3
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 4
  · exact Fin.snoc_last (α := fun _ : Fin 6 => M) a xs

private theorem snoc_6 {M : Type} (xs : Fin 6 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 7 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 3
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 4
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 5
  · exact Fin.snoc_last (α := fun _ : Fin 7 => M) a xs

/-- Semantic predicates corresponding to the `LSet` formulas of `OMA.S_mo_401912`. -/
private def subM {M : Type} [LSet.Structure M] (a b : M) : Prop :=
  ∀ z : M, memM z a → memM z b

private def upairM {M : Type} [LSet.Structure M] (p x y : M) : Prop :=
  ∀ z : M, memM z p ↔ z = x ∨ z = y

private def kpairM {M : Type} [LSet.Structure M] (p x y : M) : Prop :=
  ∃ s₁ s₂ : M, (upairM s₁ x x ∧ upairM s₂ x y) ∧ upairM p s₁ s₂

private def pairMemM {M : Type} [LSet.Structure M] (f x y : M) : Prop :=
  ∃ p : M, memM p f ∧ kpairM p x y

private def funOnM {M : Type} [LSet.Structure M] (f d : M) : Prop :=
  (∀ p : M, memM p f → ∃ x y : M, memM x d ∧ kpairM p x y) ∧
  (∀ x : M, memM x d → ∃ y : M, pairMemM f x y ∧ ∀ y' : M, pairMemM f x y' → y' = y)

private def mapsToM {M : Type} [LSet.Structure M] (f d r : M) : Prop :=
  funOnM f d ∧ ∀ x y : M, (memM x d ∧ pairMemM f x y) → memM y r

private def injM {M : Type} [LSet.Structure M] (f d r : M) : Prop :=
  mapsToM f d r ∧ ∀ x₁ x₂ y : M,
    (((memM x₁ d ∧ memM x₂ d) ∧ pairMemM f x₁ y) ∧ pairMemM f x₂ y) → x₁ = x₂

private def powM {M : Type} [LSet.Structure M] (p a : M) : Prop :=
  ∀ x : M, memM x p ↔ subM x a

private def cardLtM {M : Type} [LSet.Structure M] (a b : M) : Prop :=
  (∃ f : M, injM f a b) ∧ ¬ ∃ f : M, injM f b a

private def choiceOnM {M : Type} [LSet.Structure M] (c A : M) : Prop :=
  funOnM c A ∧ ∀ s : M, memM s A → ∃ y : M, pairMemM c s y ∧ memM y s

private def isUnionM {M : Type} [LSet.Structure M] (u S : M) : Prop :=
  ∀ z : M, memM z u ↔ ∃ s : M, memM s S ∧ memM z s

private theorem vcons_0 {M : Type} {n : ℕ} (a : M) (xs : Fin n → M) :
    Matrix.vecCons a xs 0 = a := rfl
private theorem vcons_1 {M : Type} {n : ℕ} (a b : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b xs) 1 = b := rfl
private theorem vcons_2 {M : Type} {n : ℕ} (a b c : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c xs)) 2 = c := rfl
private theorem vcons_3 {M : Type} {n : ℕ} (a b c d : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d xs))) 3 = d := rfl
private theorem vcons_4 {M : Type} {n : ℕ} (a b c d e : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e xs)))) 4 = e := rfl
private theorem vcons_5 {M : Type} {n : ℕ} (a b c d e f : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e (Matrix.vecCons f xs))))) 5 = f := rfl
private theorem vcons_6 {M : Type} {n : ℕ} (a b c d e f g : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e (Matrix.vecCons f (Matrix.vecCons g xs)))))) 6 = g := rfl

private theorem realize_subsetF {M : Type} [LSet.Structure M] (a b : M) :
    subsetF.Realize ![a, b] ↔ subM a b := by
  change BoundedFormula.Realize subsetF ![a, b] default ↔ _
  simp only [subsetF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, subM]

private theorem realize_isEmptyF {M : Type} [LSet.Structure M] (a : M) :
    isEmptyF.Realize ![a] ↔ ∀ z : M, ¬ memM z a := by
  change BoundedFormula.Realize isEmptyF ![a] default ↔ _
  simp only [isEmptyF, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0]

private theorem realize_isNonemptyF {M : Type} [LSet.Structure M] (a : M) :
    isNonemptyF.Realize ![a] ↔ ∃ z : M, memM z a := by
  change BoundedFormula.Realize isNonemptyF ![a] default ↔ _
  simp only [isNonemptyF, BoundedFormula.realize_ex,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0]

private theorem realize_unorderedPairF {M : Type} [LSet.Structure M] (p x y : M) :
    unorderedPairF.Realize ![p, x, y] ↔ upairM p x y := by
  change BoundedFormula.Realize unorderedPairF ![p, x, y] default ↔ _
  simp only [unorderedPairF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2, upairM]

private theorem realize_orderedPairF {M : Type} [LSet.Structure M] (p x y : M) :
    orderedPairF.Realize ![p, x, y] ↔ kpairM p x y := by
  change BoundedFormula.Realize orderedPairF ![p, x, y] default ↔ _
  simp only [orderedPairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPair, realize_three, realize_unorderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1, vcons_2, kpairM]

private theorem realize_pairMemF {M : Type} [LSet.Structure M] (f x y : M) :
    pairMemF.Realize ![f, x, y] ↔ pairMemM f x y := by
  change BoundedFormula.Realize pairMemF ![f, x, y] default ↔ _
  simp only [pairMemF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mem, orderedPair, realize_three, realize_orderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2, pairMemM]

private theorem realize_functionOnF {M : Type} [LSet.Structure M] (f d : M) :
    functionOnF.Realize ![f, d] ↔ funOnM f d := by
  change BoundedFormula.Realize functionOnF ![f, d] default ↔ _
  simp only [functionOnF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_mem, realize_equal, orderedPair, pairMem, realize_three,
    realize_orderedPairF, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, funOnM]

private theorem realize_mapsToF {M : Type} [LSet.Structure M] (f d r : M) :
    mapsToF.Realize ![f, d, r] ↔ mapsToM f d r := by
  change BoundedFormula.Realize mapsToF ![f, d, r] default ↔ _
  simp only [mapsToF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, functionOn, pairMem, realize_two, realize_three,
    realize_functionOnF, realize_pairMemF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, mapsToM]

private theorem realize_injectionF {M : Type} [LSet.Structure M] (f d r : M) :
    injectionF.Realize ![f, d, r] ↔ injM f d r := by
  change BoundedFormula.Realize injectionF ![f, d, r] default ↔ _
  simp only [injectionF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, mapsTo, pairMem, realize_three,
    realize_mapsToF, realize_pairMemF, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, injM]

private theorem realize_isPowerSetF {M : Type} [LSet.Structure M] (p a : M) :
    isPowerSetF.Realize ![p, a] ↔ powM p a := by
  change BoundedFormula.Realize isPowerSetF ![p, a] default ↔ _
  simp only [isPowerSetF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_mem, subset, realize_two, realize_subsetF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, powM]

private theorem realize_cardLtF {M : Type} [LSet.Structure M] (a b : M) :
    cardLtF.Realize ![a, b] ↔ cardLtM a b := by
  change BoundedFormula.Realize cardLtF ![a, b] default ↔ _
  simp only [cardLtF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, injection, realize_three, realize_injectionF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, cardLtM]

private theorem realize_choiceOnF {M : Type} [LSet.Structure M] (c A : M) :
    choiceOnF.Realize ![c, A] ↔ choiceOnM c A := by
  change BoundedFormula.Realize choiceOnF ![c, A] default ↔ _
  simp only [choiceOnF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    functionOn, pairMem, realize_two, realize_three,
    realize_functionOnF, realize_pairMemF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, choiceOnM]

private theorem mem_ext {M : Type} [LSet.Structure M] [M ⊨ ZF] {a b : M}
    (h : ∀ x : M, memM x a ↔ memM x b) : a = b := by
  have hax : BoundedFormula.Realize extensionality (default : Empty → M) default :=
    zf_ax IsZFAxiom.extensionality
  simp only [extensionality, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_mem, realize_equal,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, vcons_0, vcons_1, vcons_2] at hax
  exact hax a b h

private theorem exists_empty {M : Type} [LSet.Structure M] [M ⊨ ZF] :
    ∃ e : M, ∀ x : M, ¬ memM x e := by
  have hax : BoundedFormula.Realize emptySet (default : Empty → M) default :=
    zf_ax IsZFAxiom.emptySet
  simp only [emptySet, BoundedFormula.realize_ex, isEmpty, realize_one, realize_isEmptyF,
    bv, Sum.elim_inr, snoc_0, vcons_0] at hax
  exact hax

private theorem exists_pair {M : Type} [LSet.Structure M] [M ⊨ ZF] (x y : M) :
    ∃ p : M, upairM p x y := by
  have hax : BoundedFormula.Realize pairing (default : Empty → M) default :=
    zf_ax IsZFAxiom.pairing
  simp only [pairing, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    unorderedPair, realize_three, realize_unorderedPairF,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, vcons_0, vcons_1, vcons_2] at hax
  exact hax x y

private theorem exists_singleton {M : Type} [LSet.Structure M] [M ⊨ ZF] (x : M) :
    ∃ s : M, upairM s x x :=
  exists_pair x x

private theorem exists_kpair {M : Type} [LSet.Structure M] [M ⊨ ZF] (x y : M) :
    ∃ p : M, kpairM p x y := by
  obtain ⟨s₁, hs₁⟩ := exists_pair x x
  obtain ⟨s₂, hs₂⟩ := exists_pair x y
  obtain ⟨p, hp⟩ := exists_pair s₁ s₂
  exact ⟨p, s₁, s₂, ⟨hs₁, hs₂⟩, hp⟩

private theorem exists_sUnion {M : Type} [LSet.Structure M] [M ⊨ ZF] (A : M) :
    ∃ u : M, isUnionM u A := by
  have hax : BoundedFormula.Realize union (default : Empty → M) default :=
    zf_ax IsZFAxiom.union
  simp only [union, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_mem,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, snoc_3,
    vcons_0, vcons_1, vcons_2, vcons_3] at hax
  exact hax A

private theorem exists_binUnion {M : Type} [LSet.Structure M] [M ⊨ ZF] (a b : M) :
    ∃ u : M, ∀ z : M, memM z u ↔ memM z a ∨ memM z b := by
  obtain ⟨p, hp⟩ := exists_pair a b
  obtain ⟨u, hu⟩ := exists_sUnion p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨s, hs, hzs⟩
    rcases (hp s).mp hs with rfl | rfl
    · exact Or.inl hzs
    · exact Or.inr hzs
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

private theorem exists_insert {M : Type} [LSet.Structure M] [M ⊨ ZF] (f p : M) :
    ∃ g : M, ∀ z : M, memM z g ↔ memM z f ∨ z = p := by
  obtain ⟨s, hs⟩ := exists_singleton p
  obtain ⟨g, hg⟩ := exists_binUnion f s
  refine ⟨g, fun z => ?_⟩
  rw [hg, hs]
  simp only [or_self]

private theorem exists_pow {M : Type} [LSet.Structure M] [M ⊨ ZF] (a : M) :
    ∃ p : M, powM p a := by
  have hax : BoundedFormula.Realize powerSet (default : Empty → M) default :=
    zf_ax IsZFAxiom.powerSet
  simp only [powerSet, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    isPowerSet, realize_two, realize_isPowerSetF,
    bv, Sum.elim_inr, snoc_0, snoc_1, vcons_0, vcons_1] at hax
  exact hax a

private theorem ac_exists {M : Type} [LSet.Structure M] (hAC : M ⊨ AC) (A : M)
    (hne : ∀ s : M, memM s A → ∃ x : M, memM x s) :
    ∃ c : M, choiceOnM c A := by
  have hax : BoundedFormula.Realize AC (default : Empty → M) default := hAC
  simp only [AC, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, isNonempty, choiceOn, realize_one, realize_two,
    realize_isNonemptyF, realize_choiceOnF, realize_mem,
    bv, Sum.elim_inr, snoc_0, snoc_1, vcons_0, vcons_1] at hax
  exact hax A hne

private theorem sep_exists {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {n : ℕ} (φ : LSet.Formula (Fin (n + 1))) (ps : Fin n → M) (a : M) :
    ∃ b : M, ∀ x : M, memM x b ↔ memM x a ∧ φ.Realize (Fin.snoc ps x) := by
  have hax : BoundedFormula.Realize (separation φ) (default : Empty → M) default :=
    zf_ax (IsZFAxiom.separation φ)
  have h0 := realize_alls_apply _ ps hax
  rw [BoundedFormula.realize_all] at h0
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp (h0 a)
  refine ⟨b, fun x => ?_⟩
  have hx := BoundedFormula.realize_all.mp hb x
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_mem, realize_mem, realize_formula_relabel] at hx
  have hxs_x : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x (Fin.last (n + 2)) = x := by
    rw [Fin.snoc_last]
  have hxs_b : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x ((Fin.last (n + 1)).castSucc) = b := by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hxs_a : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x
      ((Fin.last n).castSucc.castSucc) = a := by
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hg : Sum.elim (default : Empty → M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x) ∘
      Fin.lastCases (bv (Fin.last (n + 2))) (fun i => bv (Fin.castAdd 3 i)) = Fin.snoc (α := fun _ => M) ps x := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Function.comp_apply, Fin.lastCases_last, Fin.snoc_last]
      exact hxs_x
    · intro i
      have hi : Fin.castAdd 3 i = i.castSucc.castSucc.castSucc := Fin.ext rfl
      rw [Function.comp_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc]
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x (Fin.castAdd 3 i) = ps i
      rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [bv, Sum.elim_inr] at hx
  rwa [hxs_x, hxs_b, hxs_a, hg] at hx

private theorem upairM_ext {M : Type} [LSet.Structure M] [M ⊨ ZF] {u u' x y : M}
    (h1 : upairM u x y) (h2 : upairM u' x y) : u = u' :=
  mem_ext fun z => (h1 z).trans (h2 z).symm

private theorem kpairM_inj {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {p x₁ y₁ x₂ y₂ : M} (h1 : kpairM p x₁ y₁) (h2 : kpairM p x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hp₁⟩ := h1
  obtain ⟨a₂, b₂, ⟨ha₂, hb₂⟩, hp₂⟩ := h2
  have ha₁_in : a₁ = a₂ ∨ a₁ = b₂ := (hp₂ a₁).mp ((hp₁ a₁).mpr (Or.inl rfl))
  have hb₁_in : b₁ = a₂ ∨ b₁ = b₂ := (hp₂ b₁).mp ((hp₁ b₁).mpr (Or.inr rfl))
  have hb₂_in : b₂ = a₁ ∨ b₂ = b₁ := (hp₁ b₂).mp ((hp₂ b₂).mpr (Or.inr rfl))
  have hx : x₁ = x₂ := by
    rcases ha₁_in with h | h
    · have := (ha₂ x₁).mp (h ▸ (ha₁ x₁).mpr (Or.inl rfl))
      rcases this with rfl | rfl <;> rfl
    · have := (ha₁ x₂).mp (h.symm ▸ (hb₂ x₂).mpr (Or.inl rfl))
      rcases this with rfl | rfl <;> rfl
  refine ⟨hx, ?_⟩
  subst hx
  have ha_eq : a₁ = a₂ := upairM_ext ha₁ ha₂
  subst ha_eq
  have hy_case : y₁ = x₁ → y₂ = x₁ := by
    intro hy₁
    have hb₁_eq : b₁ = a₁ := by
      apply mem_ext; intro z
      rw [hb₁, ha₁, hy₁]
    have hb₂_eq : b₂ = a₁ := by
      rcases hb₂_in with h | h
      · exact h
      · exact h.trans hb₁_eq
    have := (ha₁ y₂).mp (hb₂_eq ▸ (hb₂ y₂).mpr (Or.inr rfl))
    rcases this with rfl | rfl <;> rfl
  rcases hb₁_in with h | h
  · have := (ha₁ y₁).mp (h ▸ (hb₁ y₁).mpr (Or.inr rfl))
    have hy₁ : y₁ = x₁ := by rcases this with rfl | rfl <;> rfl
    exact hy₁.trans (hy_case hy₁).symm
  · have := (hb₂ y₁).mp (h ▸ (hb₁ y₁).mpr (Or.inr rfl))
    rcases this with hy₁ | hy
    · exact hy₁.trans (hy_case hy₁).symm
    · exact hy

private theorem kpairM_uniq {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {p₁ p₂ x y : M} (h1 : kpairM p₁ x y) (h2 : kpairM p₂ x y) : p₁ = p₂ := by
  obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hp₁⟩ := h1
  obtain ⟨a₂, b₂, ⟨ha₂, hb₂⟩, hp₂⟩ := h2
  have ha : a₁ = a₂ := upairM_ext ha₁ ha₂
  have hb : b₁ = b₂ := upairM_ext hb₁ hb₂
  subst ha; subst hb
  exact upairM_ext hp₁ hp₂

private def prodSepF : LSet.Formula (Fin 3) :=
  ∃' ∃' ((mem (bv 0) (fv 0) ⊓ mem (bv 1) (fv 1)) ⊓ orderedPair (fv 2) (bv 0) (bv 1))

private theorem exists_prod {M : Type} [LSet.Structure M] [M ⊨ ZF] (a b : M) :
    ∃ prod : M, ∀ p : M, memM p prod ↔ ∃ x y : M, (memM x a ∧ memM y b) ∧ kpairM p x y := by
  obtain ⟨u, hu⟩ := exists_binUnion a b
  obtain ⟨pu, hpu⟩ := exists_pow u
  obtain ⟨ppu, hppu⟩ := exists_pow pu
  obtain ⟨prod, hprod⟩ := sep_exists prodSepF ![a, b] ppu
  refine ⟨prod, fun p => ?_⟩
  rw [hprod, Formula.Realize]
  simp only [snoc_2, prodSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mem, orderedPair, realize_three, realize_orderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, y, ⟨hxa, hyb⟩, hk⟩
    refine ⟨?_, ⟨x, y, ⟨hxa, hyb⟩, hk⟩⟩
    obtain ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hp⟩ := hk
    rw [hppu]
    intro z hz
    rw [hpu]
    rcases (hp z).mp hz with rfl | rfl
    · intro w hw
      have hw' : w = x := by rcases (hs₁ w).mp hw with rfl | rfl <;> rfl
      exact (hu w).mpr (Or.inl (hw' ▸ hxa))
    · intro w hw
      rcases (hs₂ w).mp hw with rfl | rfl
      · exact (hu w).mpr (Or.inl hxa)
      · exact (hu w).mpr (Or.inr hyb)

private def imageSubF : LSet.Formula (Fin 3) :=
  ∃' (mem (bv 0) (fv 1) ⊓ pairMem (fv 0) (bv 0) (fv 2))

private def powMapSepF : LSet.Formula (Fin 2) :=
  ∃' ∃' (orderedPair (fv 1) (bv 0) (bv 1) ⊓
    ∀' (mem (bv 2) (bv 1) ⇔ ∃' (mem (bv 3) (bv 0) ⊓ pairMem (fv 0) (bv 3) (bv 2))))

/-- Power set monotonicity in ZF: an injection `n ↪ m` induces an injection `𝒫(n) ↪ 𝒫(m)`. -/
private theorem pow_mono {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {f n m pm pn : M} (hf : injM f n m) (hpm : powM pm m) (hpn : powM pn n) :
    ∃ g : M, injM g pn pm := by
  obtain ⟨prod, hprod⟩ := exists_prod pn pm
  obtain ⟨g, hg⟩ := sep_exists powMapSepF ![f] prod
  have hg_iff : ∀ p : M, memM p g ↔ memM p prod ∧
      ∃ s t : M, kpairM p s t ∧
        ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
    intro p
    rw [hg, Formula.Realize]
    simp only [snoc_1, powMapSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff,
      orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
      realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl,
      snoc_0, snoc_1, snoc_2, snoc_3, vcons_0, vcons_1, vcons_2, vcons_3]
  have hpair_iff : ∀ s t : M, pairMemM g s t ↔
      memM s pn ∧ memM t pm ∧ ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
    intro s t
    constructor
    · rintro ⟨p, hpg, hk⟩
      obtain ⟨hp_prod, s', t', hk', hdef⟩ := (hg_iff p).mp hpg
      obtain ⟨hs_eq, ht_eq⟩ := kpairM_inj hk hk'
      subst hs_eq; subst ht_eq
      obtain ⟨s'', t'', ⟨hs'', ht''⟩, hk''⟩ := (hprod p).mp hp_prod
      obtain ⟨hs_eq2, ht_eq2⟩ := kpairM_inj hk hk''
      subst hs_eq2; subst ht_eq2
      exact ⟨hs'', ht'', hdef⟩
    · rintro ⟨hs, ht, hdef⟩
      obtain ⟨p, hk⟩ := exists_kpair s t
      refine ⟨p, (hg_iff p).mpr ⟨(hprod p).mpr ⟨s, t, ⟨hs, ht⟩, hk⟩, s, t, hk, hdef⟩, hk⟩
  refine ⟨g, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro p hpg
    obtain ⟨hp_prod, s, t, hk, _⟩ := (hg_iff p).mp hpg
    obtain ⟨s', t', ⟨hs', _⟩, hk'⟩ := (hprod p).mp hp_prod
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact ⟨s, t, hs', hk⟩
  · intro s hs
    obtain ⟨t, ht⟩ := sep_exists imageSubF ![f, s] m
    have ht_def : ∀ y : M, memM y t ↔ memM y m ∧ ∃ x : M, memM x s ∧ pairMemM f x y := by
      intro y
      rw [ht, Formula.Realize]
      simp only [snoc_2, imageSubF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_mem, pairMem, realize_three, realize_pairMemF,
        bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2]
    have ht_pm : memM t pm := (hpm t).mpr fun y hy => ((ht_def y).mp hy).1
    have ht_img : ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
      intro y
      rw [ht_def]
      constructor
      · exact fun h => h.2
      · rintro ⟨x, hxs, hfx⟩
        have hxn : memM x n := ((hpn s).mp hs) x hxs
        exact ⟨hf.1.2 x y ⟨hxn, hfx⟩, ⟨x, hxs, hfx⟩⟩
    refine ⟨t, (hpair_iff s t).mpr ⟨hs, ht_pm, ht_img⟩, ?_⟩
    intro t' ht'
    exact mem_ext fun y => (((hpair_iff s t').mp ht').2.2 y).trans (ht_img y).symm
  · rintro s t ⟨_, hgst⟩
    exact ((hpair_iff s t).mp hgst).2.1
  · rintro s₁ s₂ t ⟨⟨⟨hs₁, hs₂⟩, hg₁⟩, hg₂⟩
    have hd₁ := ((hpair_iff s₁ t).mp hg₁).2.2
    have hd₂ := ((hpair_iff s₂ t).mp hg₂).2.2
    have hsub : ∀ a b : M, memM a pn →
        (∀ y : M, memM y t ↔ ∃ x : M, memM x a ∧ pairMemM f x y) →
        (∀ y : M, memM y t ↔ ∃ x : M, memM x b ∧ pairMemM f x y) →
        memM b pn → subM a b := by
      intro a b ha hda hdb hb x hxa
      have hxn : memM x n := ((hpn a).mp ha) x hxa
      obtain ⟨y, hfxy, _⟩ := hf.1.1.2 x hxn
      have hyt : memM y t := (hda y).mpr ⟨x, hxa, hfxy⟩
      obtain ⟨x', hx'b, hfx'y⟩ := (hdb y).mp hyt
      have hx'n : memM x' n := ((hpn b).mp hb) x' hx'b
      have heq : x = x' := hf.2 x x' y ⟨⟨⟨hxn, hx'n⟩, hfxy⟩, hfx'y⟩
      exact heq ▸ hx'b
    exact mem_ext fun x =>
      ⟨hsub s₁ s₂ hs₁ hd₁ hd₂ hs₂ x, hsub s₂ s₁ hs₂ hd₂ hd₁ hs₁ x⟩

private def isUnionF : LSet.Formula (Fin 2) :=
  ∀' (mem (bv 0) (fv 0) ⇔ ∃' (mem (bv 1) (fv 1) ⊓ mem (bv 0) (bv 1)))

private def isUnion {α : Type*} {k : ℕ} (u S : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![u, S] isUnionF

private theorem realize_isUnionF {M : Type} [LSet.Structure M] (u S : M) :
    isUnionF.Realize ![u, S] ↔ isUnionM u S := by
  change BoundedFormula.Realize isUnionF ![u, S] default ↔ _
  simp only [isUnionF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1, isUnionM]

private def diffDomM {M : Type} [LSet.Structure M] (m f d : M) : Prop :=
  ∀ x : M, memM x d ↔ memM x m ∧ ¬ ∃ y : M, pairMemM f x y

private def diffDomF : LSet.Formula (Fin 3) :=
  ∀' (mem (bv 0) (fv 2) ⇔ (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 1) (bv 0) (bv 1))))

private def diffDom {α : Type*} {k : ℕ} (m f d : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, f, d] diffDomF

private theorem realize_diffDomF {M : Type} [LSet.Structure M] (m f d : M) :
    diffDomF.Realize ![m, f, d] ↔ diffDomM m f d := by
  change BoundedFormula.Realize diffDomF ![m, f, d] default ↔ _
  simp only [diffDomF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, diffDomM]

private def diffRanM {M : Type} [LSet.Structure M] (n f r : M) : Prop :=
  ∀ y : M, memM y r ↔ memM y n ∧ ¬ ∃ x : M, pairMemM f x y

private def diffRanF : LSet.Formula (Fin 3) :=
  ∀' (mem (bv 0) (fv 2) ⇔ (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 1) (bv 1) (bv 0))))

private def diffRan {α : Type*} {k : ℕ} (n f r : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![n, f, r] diffRanF

private theorem realize_diffRanF {M : Type} [LSet.Structure M] (n f r : M) :
    diffRanF.Realize ![n, f, r] ↔ diffRanM n f r := by
  change BoundedFormula.Realize diffRanF ![n, f, r] default ↔ _
  simp only [diffRanF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, diffRanM]

private def activeM {M : Type} [LSet.Structure M] (m n f : M) : Prop :=
  (∃ x : M, memM x m ∧ ¬ ∃ y : M, pairMemM f x y) ∧
  (∃ y : M, memM y n ∧ ¬ ∃ x : M, pairMemM f x y)

private def activeF : LSet.Formula (Fin 3) :=
  (∃' (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 2) (bv 0) (bv 1)))) ⊓
  (∃' (mem (bv 0) (fv 1) ⊓ ∼(∃' pairMem (fv 2) (bv 1) (bv 0))))

private def active {α : Type*} {k : ℕ} (m n f : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, f] activeF

private theorem realize_activeF {M : Type} [LSet.Structure M] (m n f : M) :
    activeF.Realize ![m, n, f] ↔ activeM m n f := by
  change BoundedFormula.Realize activeF ![m, n, f] default ↔ _
  simp only [activeF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, activeM]

private def isStepM {M : Type} [LSet.Structure M] (m n cm cn f g : M) : Prop :=
  (activeM m n f →
    ∃ d r x y p : M,
      (((((diffDomM m f d ∧ diffRanM n f r) ∧ pairMemM cm d x) ∧
        pairMemM cn r y) ∧ kpairM p x y) ∧
       ∀ z : M, memM z g ↔ memM z f ∨ z = p)) ∧
  (¬ activeM m n f → g = f)

private def isStepF : LSet.Formula (Fin 6) :=
  (active (fv 0) (fv 1) (fv 4) ⟹
    ∃' ∃' ∃' ∃' ∃'
      (((((diffDom (fv 0) (fv 4) (bv 0) ⊓ diffRan (fv 1) (fv 4) (bv 1)) ⊓
          pairMem (fv 2) (bv 0) (bv 2)) ⊓
          pairMem (fv 3) (bv 1) (bv 3)) ⊓
          orderedPair (bv 4) (bv 2) (bv 3)) ⊓
        ∀' (mem (bv 5) (fv 5) ⇔ (mem (bv 5) (fv 4) ⊔ equal (bv 5) (bv 4))))) ⊓
  (∼(active (fv 0) (fv 1) (fv 4)) ⟹ equal (fv 5) (fv 4))

private def isStep {α : Type*} {k : ℕ} (m n cm cn f g : α ⊕ Fin k) :
    LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, cm, cn, f, g] isStepF

private theorem realize_isStepF {M : Type} [LSet.Structure M] (m n cm cn f g : M) :
    isStepF.Realize ![m, n, cm, cn, f, g] ↔ isStepM m n cm cn f g := by
  change BoundedFormula.Realize isStepF ![m, n, cm, cn, f, g] default ↔ _
  simp only [isStepF, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    active, diffDom, diffRan, pairMem, orderedPair, realize_three,
    realize_activeF, realize_diffDomF, realize_diffRanF,
    realize_pairMemF, realize_orderedPairF, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl,
    snoc_0, snoc_1, snoc_2, snoc_3, snoc_4, snoc_5,
    vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5, isStepM]

private def isTowerM {M : Type} [LSet.Structure M] (m n cm cn C : M) : Prop :=
  ((∃ e : M, (∀ z : M, ¬ memM z e) ∧ memM e C) ∧
   (∀ f g : M, (memM f C ∧ isStepM m n cm cn f g) → memM g C)) ∧
  (∀ S : M, subM S C → ∃ u : M, isUnionM u S ∧ memM u C)

private def isTowerF : LSet.Formula (Fin 5) :=
  ((∃' (isEmpty (bv 0) ⊓ mem (bv 0) (fv 4))) ⊓
   (∀' ∀' ((mem (bv 0) (fv 4) ⊓ isStep (fv 0) (fv 1) (fv 2) (fv 3) (bv 0) (bv 1)) ⟹
     mem (bv 1) (fv 4)))) ⊓
  (∀' (subset (bv 0) (fv 4) ⟹ ∃' (isUnion (bv 1) (bv 0) ⊓ mem (bv 1) (fv 4))))

private def isTower {α : Type*} {k : ℕ} (m n cm cn C : α ⊕ Fin k) :
    LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, cm, cn, C] isTowerF

private theorem realize_isTowerF {M : Type} [LSet.Structure M] (m n cm cn C : M) :
    isTowerF.Realize ![m, n, cm, cn, C] ↔ isTowerM m n cm cn C := by
  change BoundedFormula.Realize isTowerF ![m, n, cm, cn, C] default ↔ _
  simp only [isTowerF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    isEmpty, isStep, subset, isUnion, realize_one, realize_two, realize_six,
    realize_isEmptyF, realize_isStepF, realize_subsetF, realize_isUnionF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, isTowerM]

private def towerSepF : LSet.Formula (Fin 6) :=
  ∀' ((mem (bv 0) (fv 4) ⊓ isTower (fv 0) (fv 1) (fv 2) (fv 3) (bv 0)) ⟹ mem (fv 5) (bv 0))

private def normalSepF : LSet.Formula (Fin 6) :=
  ∀' ((mem (bv 0) (fv 4) ⊓ (subset (bv 0) (fv 5) ⊓ ∼(equal (bv 0) (fv 5)))) ⟹
    ∀' (isStep (fv 0) (fv 1) (fv 2) (fv 3) (bv 0) (bv 1) ⟹ subset (bv 1) (fv 5)))

private def uSepF : LSet.Formula (Fin 3) :=
  subset (fv 2) (fv 0) ⊔ subset (fv 1) (fv 2)

private def isPartialBijM {M : Type} [LSet.Structure M] (m n f : M) : Prop :=
  ((∀ p : M, memM p f → ∃ x y : M, (memM x m ∧ memM y n) ∧ kpairM p x y) ∧
   (∀ x y₁ y₂ : M, (pairMemM f x y₁ ∧ pairMemM f x y₂) → y₁ = y₂)) ∧
  (∀ x₁ x₂ y : M, (pairMemM f x₁ y ∧ pairMemM f x₂ y) → x₁ = x₂)

private def isPartialBijF : LSet.Formula (Fin 3) :=
  ((∀' (mem (bv 0) (fv 2) ⟹ ∃' ∃' ((mem (bv 1) (fv 0) ⊓ mem (bv 2) (fv 1)) ⊓
      orderedPair (bv 0) (bv 1) (bv 2)))) ⊓
   (∀' ∀' ∀' ((pairMem (fv 2) (bv 0) (bv 1) ⊓ pairMem (fv 2) (bv 0) (bv 2)) ⟹
      equal (bv 1) (bv 2)))) ⊓
  (∀' ∀' ∀' ((pairMem (fv 2) (bv 0) (bv 2) ⊓ pairMem (fv 2) (bv 1) (bv 2)) ⟹
      equal (bv 0) (bv 1)))

private theorem realize_isPartialBijF {M : Type} [LSet.Structure M] (m n f : M) :
    isPartialBijF.Realize ![m, n, f] ↔ isPartialBijM m n f := by
  change BoundedFormula.Realize isPartialBijF ![m, n, f] default ↔ _
  simp only [isPartialBijF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
    realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, isPartialBijM]

private def nonemptyPowSepF : LSet.Formula (Fin 1) :=
  isNonempty (fv 0)

private def notInDomF : LSet.Formula (Fin 2) :=
  ∼(∃' pairMem (fv 0) (fv 1) (bv 0))

private def notInRanF : LSet.Formula (Fin 2) :=
  ∼(∃' pairMem (fv 0) (bv 0) (fv 1))

private def invSepF : LSet.Formula (Fin 2) :=
  ∃' ∃' (orderedPair (fv 1) (bv 0) (bv 1) ⊓ pairMem (fv 0) (bv 1) (bv 0))

private theorem exists_nonempty_pow {M : Type} [LSet.Structure M] [M ⊨ ZF] (a : M) :
    ∃ A : M, ∀ s : M, memM s A ↔ subM s a ∧ ∃ x : M, memM x s := by
  obtain ⟨pa, hpa⟩ := exists_pow a
  obtain ⟨A, hA⟩ := sep_exists nonemptyPowSepF (default : Fin 0 → M) pa
  refine ⟨A, fun s => ?_⟩
  rw [hA, hpa, Formula.Realize]
  simp only [snoc_0, nonemptyPowSepF, isNonempty, realize_one, realize_isNonemptyF,
    fv, Sum.elim_inl, vcons_0]

private theorem exists_diff_dom {M : Type} [LSet.Structure M] [M ⊨ ZF] (m f : M) :
    ∃ d : M, diffDomM m f d := by
  obtain ⟨d, hd⟩ := sep_exists notInDomF ![f] m
  refine ⟨d, fun x => ?_⟩
  rw [hd, Formula.Realize]
  simp only [snoc_1, notInDomF, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1]

private theorem exists_diff_ran {M : Type} [LSet.Structure M] [M ⊨ ZF] (n f : M) :
    ∃ r : M, diffRanM n f r := by
  obtain ⟨r, hr⟩ := sep_exists notInRanF ![f] n
  refine ⟨r, fun y => ?_⟩
  rw [hr, Formula.Realize]
  simp only [snoc_1, notInRanF, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1]

private theorem isStep_exists {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An) (f : M) :
    ∃ g : M, isStepM m n cm cn f g := by
  by_cases ha : activeM m n f
  · obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    obtain ⟨d, hd⟩ := exists_diff_dom m f
    obtain ⟨r, hr⟩ := exists_diff_ran n f
    have hd_Am : memM d Am := (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r An := (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    obtain ⟨x, hcmx, _⟩ := hcm.2 d hd_Am
    obtain ⟨y, hcny, _⟩ := hcn.2 r hr_An
    obtain ⟨p, hk⟩ := exists_kpair x y
    obtain ⟨g, hg⟩ := exists_insert f p
    exact ⟨g, ⟨fun _ => ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩,
      fun hna => absurd ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ hna⟩⟩
  · exact ⟨f, ⟨fun h => absurd h ha, fun _ => rfl⟩⟩

private theorem isStep_uniq {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn f g₁ g₂ : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An)
    (h1 : isStepM m n cm cn f g₁) (h2 : isStepM m n cm cn f g₂) : g₁ = g₂ := by
  by_cases ha : activeM m n f
  · obtain ⟨d₁, r₁, x₁, y₁, p₁, ⟨⟨⟨⟨hd₁, hr₁⟩, hcmx₁⟩, hcny₁⟩, hk₁⟩, hg₁⟩ := h1.1 ha
    obtain ⟨d₂, r₂, x₂, y₂, p₂, ⟨⟨⟨⟨hd₂, hr₂⟩, hcmx₂⟩, hcny₂⟩, hk₂⟩, hg₂⟩ := h2.1 ha
    have hd_eq : d₁ = d₂ := mem_ext fun z => (hd₁ z).trans (hd₂ z).symm
    have hr_eq : r₁ = r₂ := mem_ext fun z => (hr₁ z).trans (hr₂ z).symm
    subst hd_eq; subst hr_eq
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    have hd_Am : memM d₁ Am := (hAm d₁).mpr ⟨fun z hz => ((hd₁ z).mp hz).1, ⟨x₀, (hd₁ x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r₁ An := (hAn r₁).mpr ⟨fun z hz => ((hr₁ z).mp hz).1, ⟨y₀, (hr₁ y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    obtain ⟨_, _, huniq_m⟩ := hcm.1.2 d₁ hd_Am
    obtain ⟨_, _, huniq_n⟩ := hcn.1.2 r₁ hr_An
    have hx_eq : x₁ = x₂ := (huniq_m x₁ hcmx₁).trans (huniq_m x₂ hcmx₂).symm
    have hy_eq : y₁ = y₂ := (huniq_n y₁ hcny₁).trans (huniq_n y₂ hcny₂).symm
    subst hx_eq; subst hy_eq
    have hp_eq : p₁ = p₂ := kpairM_uniq hk₁ hk₂
    subst hp_eq
    exact mem_ext fun z => (hg₁ z).trans (hg₂ z).symm
  · exact (h1.2 ha).trans (h2.2 ha).symm

private theorem isStep_sub {M : Type} [LSet.Structure M]
    {m n cm cn f g : M} (h : isStepM m n cm cn f g) : subM f g := by
  by_cases ha : activeM m n f
  · obtain ⟨_, _, _, _, _, _, hg⟩ := h.1 ha
    exact fun z hz => (hg z).mpr (Or.inl hz)
  · rw [h.2 ha]
    exact fun _ hz => hz

private theorem choice_mem_of_pair {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {A c s x : M} (hc : choiceOnM c A) (hs : memM s A) (hp : pairMemM c s x) :
    memM x s := by
  obtain ⟨y, hcy, hys⟩ := hc.2 s hs
  obtain ⟨_, _, huniq⟩ := hc.1.2 s hs
  have heq : x = y := (huniq x hp).trans (huniq y hcy).symm
  exact heq ▸ hys

private theorem isStep_sub_prod {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn prod f g : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An)
    (hprod : ∀ p : M, memM p prod ↔ ∃ x y : M, (memM x m ∧ memM y n) ∧ kpairM p x y)
    (hf : subM f prod) (hstep : isStepM m n cm cn f g) : subM g prod := by
  by_cases ha : activeM m n f
  · obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩ := hstep.1 ha
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    have hd_Am : memM d Am := (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r An := (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    have hxm : memM x m := ((hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)).1
    have hyn : memM y n := ((hr y).mp (choice_mem_of_pair hcn hr_An hcny)).1
    intro z hz
    rcases (hg z).mp hz with hzf | rfl
    · exact hf z hzf
    · exact (hprod z).mpr ⟨x, y, ⟨hxm, hyn⟩, hk⟩
  · rw [hstep.2 ha]
    exact hf

private theorem exists_inv_inj {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n F : M} (hB : isPartialBijM m n F)
    (htot : ∀ y : M, memM y n → ∃ x : M, pairMemM F x y) :
    ∃ G : M, injM G n m := by
  obtain ⟨prod, hprod⟩ := exists_prod n m
  obtain ⟨G, hG⟩ := sep_exists invSepF ![F] prod
  have hG_iff : ∀ p : M, memM p G ↔ memM p prod ∧ ∃ y x : M, kpairM p y x ∧ pairMemM F x y := by
    intro p
    rw [hG, Formula.Realize]
    simp only [snoc_1, invSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1]
  have hmem_dom : ∀ x y : M, pairMemM F x y → memM x m ∧ memM y n := by
    rintro x y ⟨p, hpF, hk⟩
    obtain ⟨x', y', hxy', hk'⟩ := hB.1.1 p hpF
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact hxy'
  have hpair_iff : ∀ y x : M, pairMemM G y x ↔ pairMemM F x y := by
    intro y x
    constructor
    · rintro ⟨p, hpG, hk⟩
      obtain ⟨_, y', x', hk', hF⟩ := (hG_iff p).mp hpG
      obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
      exact hF
    · intro hF
      obtain ⟨hxm, hyn⟩ := hmem_dom x y hF
      obtain ⟨p, hk⟩ := exists_kpair y x
      exact ⟨p, (hG_iff p).mpr ⟨(hprod p).mpr ⟨y, x, ⟨hyn, hxm⟩, hk⟩, y, x, hk, hF⟩, hk⟩
  refine ⟨G, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro p hpG
    obtain ⟨hp_prod, y, x, hk, _⟩ := (hG_iff p).mp hpG
    obtain ⟨y', x', ⟨hy'n, _⟩, hk'⟩ := (hprod p).mp hp_prod
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact ⟨y, x, hy'n, hk⟩
  · intro y hyn
    obtain ⟨x, hF⟩ := htot y hyn
    refine ⟨x, (hpair_iff y x).mpr hF, ?_⟩
    intro x' hx'
    exact hB.2 x' x y ⟨(hpair_iff y x').mp hx', hF⟩
  · rintro y x ⟨_, hG'⟩
    exact (hmem_dom x y ((hpair_iff y x).mp hG')).1
  · rintro y₁ y₂ x ⟨⟨⟨_, _⟩, h₁⟩, h₂⟩
    exact hB.1.2 x y₁ y₂ ⟨(hpair_iff y₁ x).mp h₁, (hpair_iff y₂ x).mp h₂⟩

private theorem ac_comparable {M : Type} [LSet.Structure M] [M ⊨ ZF]
    (hAC : M ⊨ AC) (m n : M) :
    (∃ f : M, injM f m n) ∨ (∃ f : M, injM f n m) := by
  obtain ⟨Am, hAm⟩ := exists_nonempty_pow m
  obtain ⟨An, hAn⟩ := exists_nonempty_pow n
  obtain ⟨cm, hcm⟩ := ac_exists hAC Am (fun s hs => ((hAm s).mp hs).2)
  obtain ⟨cn, hcn⟩ := ac_exists hAC An (fun s hs => ((hAn s).mp hs).2)
  obtain ⟨prod, hprod⟩ := exists_prod m n
  obtain ⟨pprod, hpprod⟩ := exists_pow prod
  obtain ⟨ppprod, hppprod⟩ := exists_pow pprod
  obtain ⟨W, hW_raw⟩ := sep_exists towerSepF ![m, n, cm, cn, ppprod] pprod
  have hW : ∀ f : M, memM f W ↔
      memM f pprod ∧ ∀ C : M, (memM C ppprod ∧ isTowerM m n cm cn C) → memM f C := by
    intro f
    rw [hW_raw, Formula.Realize]
    simp only [snoc_5, towerSepF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, isTower, realize_five, realize_isTowerF, realize_mem,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0,
      vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5]
  have hW_sub : subM W pprod := fun f hf => ((hW f).mp hf).1
  have hW_ind : ∀ D : M, subM D W → isTowerM m n cm cn D → subM W D := by
    intro D hDW hDT f hf
    have hD_pp : memM D ppprod := (hppprod D).mpr fun x hx => hW_sub x (hDW x hx)
    exact ((hW f).mp hf).2 D ⟨hD_pp, hDT⟩
  have hW_tower : isTowerM m n cm cn W := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he⟩ := exists_empty (M := M)
      have he_p : memM e pprod := (hpprod e).mpr fun z hz => absurd hz (he z)
      refine ⟨e, he, (hW e).mpr ⟨he_p, fun C hC => ?_⟩⟩
      obtain ⟨e', he', he'C⟩ := hC.2.1.1
      have heq : e = e' := mem_ext fun z =>
        ⟨fun hz => absurd hz (he z), fun hz => absurd hz (he' z)⟩
      exact heq ▸ he'C
    · rintro f g ⟨hfW, hstep⟩
      have hf_p : subM f prod := (hpprod f).mp (hW_sub f hfW)
      have hg_p : memM g pprod :=
        (hpprod g).mpr (isStep_sub_prod hAm hAn hcm hcn hprod hf_p hstep)
      exact (hW g).mpr ⟨hg_p, fun C hC => hC.2.1.2 f g ⟨((hW f).mp hfW).2 C hC, hstep⟩⟩
    · intro S hSW
      obtain ⟨u, hu⟩ := exists_sUnion S
      have hu_p : memM u pprod := (hpprod u).mpr fun z hz => by
        obtain ⟨f, hfS, hzf⟩ := (hu z).mp hz
        exact (hpprod f).mp (hW_sub f (hSW f hfS)) z hzf
      refine ⟨u, hu, (hW u).mpr ⟨hu_p, fun C hC => ?_⟩⟩
      have hSC : subM S C := fun f hfS => ((hW f).mp (hSW f hfS)).2 C hC
      obtain ⟨u', hu', hu'C⟩ := hC.2.2 S hSC
      have heq : u = u' := mem_ext fun z => (hu z).trans (hu' z).symm
      exact heq ▸ hu'C
  let normalM : M → Prop := fun f =>
    ∀ h : M, (memM h W ∧ (subM h f ∧ h ≠ f)) →
      ∀ g : M, isStepM m n cm cn h g → subM g f
  have hU_sub : ∀ f g₀ : M, memM f W → normalM f → isStepM m n cm cn f g₀ →
      ∀ h : M, memM h W → subM h f ∨ subM g₀ h := by
    intro f g₀ hfW hnf hfg₀
    obtain ⟨U, hU_raw⟩ := sep_exists uSepF ![f, g₀] W
    have hU : ∀ h : M, memM h U ↔ memM h W ∧ (subM h f ∨ subM g₀ h) := by
      intro h
      rw [hU_raw, Formula.Realize]
      simp only [snoc_2, uSepF, BoundedFormula.realize_sup, subset, realize_two,
        realize_subsetF, fv, Sum.elim_inl, vcons_0, vcons_1, vcons_2]
    have hU_tower : isTowerM m n cm cn U := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨e, he, heW⟩ := hW_tower.1.1
        exact ⟨e, he, (hU e).mpr ⟨heW, Or.inl fun z hz => absurd hz (he z)⟩⟩
      · rintro h h' ⟨hhU, hstep⟩
        obtain ⟨hhW, hcase⟩ := (hU h).mp hhU
        have hh'W : memM h' W := hW_tower.1.2 h h' ⟨hhW, hstep⟩
        refine (hU h').mpr ⟨hh'W, ?_⟩
        rcases hcase with hhf | hg₀h
        · by_cases heq : h = f
          · subst heq
            have hh' : g₀ = h' := isStep_uniq hAm hAn hcm hcn hfg₀ hstep
            rw [← hh']
            exact Or.inr fun _ hz => hz
          · exact Or.inl (hnf h ⟨hhW, ⟨hhf, heq⟩⟩ h' hstep)
        · exact Or.inr fun z hz => isStep_sub hstep z (hg₀h z hz)
      · intro S hSU
        have hSW : subM S W := fun h hh => ((hU h).mp (hSU h hh)).1
        obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
        refine ⟨u, hu, (hU u).mpr ⟨huW, ?_⟩⟩
        by_cases hex : ∃ h : M, memM h S ∧ subM g₀ h
        · obtain ⟨h, hhS, hg₀h⟩ := hex
          exact Or.inr fun z hz => (hu z).mpr ⟨h, hhS, hg₀h z hz⟩
        · refine Or.inl fun z hz => ?_
          obtain ⟨h, hhS, hzh⟩ := (hu z).mp hz
          rcases ((hU h).mp (hSU h hhS)).2 with hhf | hg₀h
          · exact hhf z hzh
          · exact absurd ⟨h, hhS, hg₀h⟩ hex
    have hWU : subM W U := hW_ind U (fun h hh => ((hU h).mp hh).1) hU_tower
    exact fun h hhW => ((hU h).mp (hWU h hhW)).2

  obtain ⟨N, hN_raw⟩ := sep_exists normalSepF ![m, n, cm, cn, W] W
  have hN : ∀ f : M, memM f N ↔ memM f W ∧ normalM f := by
    intro f
    rw [hN_raw, Formula.Realize]
    simp only [snoc_5, normalSepF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_not,
      subset, isStep, realize_two, realize_six,
      realize_subsetF, realize_isStepF, realize_mem, realize_equal,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
      vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5, normalM]
  have hN_tower : isTowerM m n cm cn N := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he, heW⟩ := hW_tower.1.1
      refine ⟨e, he, (hN e).mpr ⟨heW, ?_⟩⟩
      rintro h ⟨_, hhe, hne⟩ _ _
      exact absurd (mem_ext fun z =>
        ⟨fun hz => hhe z hz, fun hz => absurd hz (he z)⟩) hne
    · rintro f g₀ ⟨hfN, hfg₀⟩
      obtain ⟨hfW, hnf⟩ := (hN f).mp hfN
      refine (hN g₀).mpr ⟨hW_tower.1.2 f g₀ ⟨hfW, hfg₀⟩, ?_⟩
      rintro h ⟨hhW, hhg₀, hne⟩ h' hstep
      rcases hU_sub f g₀ hfW hnf hfg₀ h hhW with hhf | hg₀h
      · by_cases heq : h = f
        · subst heq
          have hh' : g₀ = h' := isStep_uniq hAm hAn hcm hcn hfg₀ hstep
          rw [← hh']
          exact fun _ hz => hz
        · exact fun z hz => isStep_sub hfg₀ z (hnf h ⟨hhW, ⟨hhf, heq⟩⟩ h' hstep z hz)
      · exact absurd (mem_ext fun z => ⟨fun hz => hhg₀ z hz, fun hz => hg₀h z hz⟩) hne
    · intro S hSN
      have hSW : subM S W := fun f hf => ((hN f).mp (hSN f hf)).1
      obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
      refine ⟨u, hu, (hN u).mpr ⟨huW, ?_⟩⟩
      rintro h ⟨hhW, hhu, hne⟩ h' hstep
      have hex : ∃ z : M, memM z u ∧ ¬ memM z h := by
        apply Classical.byContradiction
        intro hall
        apply hne
        apply mem_ext; intro z
        refine ⟨fun hz => hhu z hz, fun hz => ?_⟩
        apply Classical.byContradiction
        intro hnh
        exact hall ⟨z, hz, hnh⟩
      obtain ⟨z, hzu, hzh⟩ := hex
      obtain ⟨f, hfS, hzf⟩ := (hu z).mp hzu
      obtain ⟨hfW, hnf⟩ := (hN f).mp (hSN f hfS)
      obtain ⟨gf, hfgf⟩ := isStep_exists hAm hAn hcm hcn f
      rcases hU_sub f gf hfW hnf hfgf h hhW with hhf | hgfh
      · have hne_hf : h ≠ f := fun heq => hzh (heq.symm ▸ hzf)
        exact fun w hw => (hu w).mpr ⟨f, hfS, hnf h ⟨hhW, ⟨hhf, hne_hf⟩⟩ h' hstep w hw⟩
      · exact absurd (hgfh z (isStep_sub hfgf z hzf)) hzh
  have hWN : subM W N := hW_ind N (fun f hf => ((hN f).mp hf).1) hN_tower
  have hW_linear : ∀ f h : M, memM f W → memM h W → subM h f ∨ subM f h := by
    intro f h hfW hhW
    obtain ⟨g₀, hfg₀⟩ := isStep_exists hAm hAn hcm hcn f
    rcases hU_sub f g₀ hfW ((hN f).mp (hWN f hfW)).2 hfg₀ h hhW with hhf | hg₀h
    · exact Or.inl hhf
    · exact Or.inr fun z hz => hg₀h z (isStep_sub hfg₀ z hz)
  obtain ⟨B, hB_raw⟩ := sep_exists isPartialBijF ![m, n] W
  have hB : ∀ f : M, memM f B ↔ memM f W ∧ isPartialBijM m n f := by
    intro f
    rw [hB_raw, snoc_2, vcons_0, vcons_1, realize_isPartialBijF]
  have hB_tower : isTowerM m n cm cn B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he, heW⟩ := hW_tower.1.1
      refine ⟨e, he, (hB e).mpr ⟨heW, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
      · exact fun p hp => absurd hp (he p)
      · rintro _ _ _ ⟨⟨p, hp, _⟩, _⟩; exact absurd hp (he p)
      · rintro _ _ _ ⟨⟨p, hp, _⟩, _⟩; exact absurd hp (he p)
    · rintro f g ⟨hfB, hstep⟩
      obtain ⟨hfW, hfb⟩ := (hB f).mp hfB
      refine (hB g).mpr ⟨hW_tower.1.2 f g ⟨hfW, hstep⟩, ?_⟩
      by_cases ha : activeM m n f
      · obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩ := hstep.1 ha
        obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
        have hd_Am : memM d Am :=
          (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
        have hr_An : memM r An :=
          (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
        obtain ⟨hxm, hx_no⟩ := (hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)
        obtain ⟨hyn, hy_no⟩ := (hr y).mp (choice_mem_of_pair hcn hr_An hcny)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro q hqg
          rcases (hg q).mp hqg with hqf | rfl
          · exact hfb.1.1 q hqf
          · exact ⟨x, y, ⟨hxm, hyn⟩, hk⟩
        · rintro x' y₁ y₂ ⟨⟨p₁, hp₁g, hk₁⟩, ⟨p₂, hp₂g, hk₂⟩⟩
          rcases (hg p₁).mp hp₁g with hp₁f | rfl
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · exact hfb.1.2 x' y₁ y₂ ⟨⟨p₁, hp₁f, hk₁⟩, ⟨p₂, hp₂f, hk₂⟩⟩
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₂ hk
              exact absurd ⟨y₁, p₁, hp₁f, hk₁⟩ hx_no
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₁ hk
              exact absurd ⟨y₂, p₂, hp₂f, hk₂⟩ hx_no
            · exact (kpairM_inj hk₁ hk₂).2
        · rintro x₁ x₂ y' ⟨⟨p₁, hp₁g, hk₁⟩, ⟨p₂, hp₂g, hk₂⟩⟩
          rcases (hg p₁).mp hp₁g with hp₁f | rfl
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · exact hfb.2 x₁ x₂ y' ⟨⟨p₁, hp₁f, hk₁⟩, ⟨p₂, hp₂f, hk₂⟩⟩
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₂ hk
              exact absurd ⟨x₁, p₁, hp₁f, hk₁⟩ hy_no
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₁ hk
              exact absurd ⟨x₂, p₂, hp₂f, hk₂⟩ hy_no
            · exact (kpairM_inj hk₁ hk₂).1
      · rw [hstep.2 ha]
        exact hfb
    · intro S hSB
      have hSW : subM S W := fun f hf => ((hB f).mp (hSB f hf)).1
      obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
      refine ⟨u, hu, (hB u).mpr ⟨huW, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
      · intro p hpu
        obtain ⟨f, hfS, hpf⟩ := (hu p).mp hpu
        exact ((hB f).mp (hSB f hfS)).2.1.1 p hpf
      · rintro x y₁ y₂ ⟨⟨p₁, hp₁u, hk₁⟩, ⟨p₂, hp₂u, hk₂⟩⟩
        obtain ⟨f₁, hf₁S, hp₁⟩ := (hu p₁).mp hp₁u
        obtain ⟨f₂, hf₂S, hp₂⟩ := (hu p₂).mp hp₂u
        obtain ⟨hf₁W, hf₁b⟩ := (hB f₁).mp (hSB f₁ hf₁S)
        obtain ⟨hf₂W, hf₂b⟩ := (hB f₂).mp (hSB f₂ hf₂S)
        rcases hW_linear f₁ f₂ hf₁W hf₂W with h21 | h12
        · exact hf₁b.1.2 x y₁ y₂ ⟨⟨p₁, hp₁, hk₁⟩, ⟨p₂, h21 p₂ hp₂, hk₂⟩⟩
        · exact hf₂b.1.2 x y₁ y₂ ⟨⟨p₁, h12 p₁ hp₁, hk₁⟩, ⟨p₂, hp₂, hk₂⟩⟩
      · rintro x₁ x₂ y ⟨⟨p₁, hp₁u, hk₁⟩, ⟨p₂, hp₂u, hk₂⟩⟩
        obtain ⟨f₁, hf₁S, hp₁⟩ := (hu p₁).mp hp₁u
        obtain ⟨f₂, hf₂S, hp₂⟩ := (hu p₂).mp hp₂u
        obtain ⟨hf₁W, hf₁b⟩ := (hB f₁).mp (hSB f₁ hf₁S)
        obtain ⟨hf₂W, hf₂b⟩ := (hB f₂).mp (hSB f₂ hf₂S)
        rcases hW_linear f₁ f₂ hf₁W hf₂W with h21 | h12
        · exact hf₁b.2 x₁ x₂ y ⟨⟨p₁, hp₁, hk₁⟩, ⟨p₂, h21 p₂ hp₂, hk₂⟩⟩
        · exact hf₂b.2 x₁ x₂ y ⟨⟨p₁, h12 p₁ hp₁, hk₁⟩, ⟨p₂, hp₂, hk₂⟩⟩
  have hWB : subM W B := hW_ind B (fun f hf => ((hB f).mp hf).1) hB_tower
  obtain ⟨F, hF_u, hF_W⟩ := hW_tower.2 W (fun _ h => h)
  have hF_bij : isPartialBijM m n F := ((hB F).mp (hWB F hF_W)).2
  have hnot_act : ¬ activeM m n F := by
    intro ha
    obtain ⟨G, hFG⟩ := isStep_exists hAm hAn hcm hcn F
    have hG_W : memM G W := hW_tower.1.2 F G ⟨hF_W, hFG⟩
    obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, _⟩, hcmx⟩, _⟩, hk⟩, hG⟩ := hFG.1 ha
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, _⟩ := ha
    have hd_Am : memM d Am :=
      (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hx_no : ¬ ∃ y' : M, pairMemM F x y' :=
      ((hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)).2
    have hp_G : memM p G := (hG p).mpr (Or.inr rfl)
    have hp_F : memM p F := (hF_u p).mpr ⟨G, hG_W, hp_G⟩
    exact hx_no ⟨y, p, hp_F, hk⟩
  by_cases hdom : ∀ x : M, memM x m → ∃ y : M, pairMemM F x y
  · left
    refine ⟨F, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro p hpF
      obtain ⟨x, y, ⟨hxm, _⟩, hk⟩ := hF_bij.1.1 p hpF
      exact ⟨x, y, hxm, hk⟩
    · intro x hxm
      obtain ⟨y, hxy⟩ := hdom x hxm
      exact ⟨y, hxy, fun y' hy' => hF_bij.1.2 x y' y ⟨hy', hxy⟩⟩
    · rintro x y ⟨_, ⟨p, hpF, hk⟩⟩
      obtain ⟨x', y', ⟨_, hy'n⟩, hk'⟩ := hF_bij.1.1 p hpF
      obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
      exact hy'n
    · rintro x₁ x₂ y ⟨⟨_, h₁⟩, h₂⟩
      exact hF_bij.2 x₁ x₂ y ⟨h₁, h₂⟩
  · right
    have htot_n : ∀ y : M, memM y n → ∃ x : M, pairMemM F x y := by
      intro y hyn
      apply Classical.byContradiction
      intro hno
      apply hnot_act
      refine ⟨?_, ⟨y, hyn, hno⟩⟩
      apply Classical.byContradiction
      intro hno_x
      exact hdom fun x hxm => Classical.byContradiction fun hno_y => hno_x ⟨x, hxm, hno_y⟩
    exact exists_inv_inj hF_bij htot_n

end OMA.Mo401912H1Proof

theorem OMA.part_R1_H1 : OMA.R_mo_401912_R1.H1 := by
  intro M _ _ _ m n pm pn hcomp hpm hpn hlt
  have hpm' : OMA.Mo401912H1Proof.powM pm m :=
    (OMA.Mo401912H1Proof.realize_isPowerSetF pm m).mp hpm
  have hpn' : OMA.Mo401912H1Proof.powM pn n :=
    (OMA.Mo401912H1Proof.realize_isPowerSetF pn n).mp hpn
  have hlt' : OMA.Mo401912H1Proof.cardLtM pm pn :=
    (OMA.Mo401912H1Proof.realize_cardLtF pm pn).mp hlt
  have hno : ¬ ∃ f : M, OMA.Mo401912H1Proof.injM f n m := by
    rintro ⟨f, hf⟩
    exact hlt'.2 (OMA.Mo401912H1Proof.pow_mono hf hpm' hpn')
  have hyes : ∃ f : M, OMA.Mo401912H1Proof.injM f m n := by
    rcases hcomp with hAC | hmn | hnm
    · rcases OMA.Mo401912H1Proof.ac_comparable hAC m n with hmn | hnm
      · exact hmn
      · exact absurd hnm hno
    · obtain ⟨f, hf⟩ := hmn
      exact ⟨f, (OMA.Mo401912H1Proof.realize_injectionF f m n).mp hf⟩
    · obtain ⟨f, hf⟩ := hnm
      exact absurd ⟨f, (OMA.Mo401912H1Proof.realize_injectionF f n m).mp hf⟩ hno
  exact (OMA.Mo401912H1Proof.realize_cardLtF m n).mpr ⟨hyes, hno⟩

end

-- Part 3: the accepted proof of mo-401912.R1.H2 on main.
section

/-
Problem: mo-401912.R1.H2, the hard direction of https://mathoverflow.net/questions/401912
(step of the reduction mo-401912.R1 by @bigdegenenergy).

Credit: @nlhoahiep (this Lean proof).

Credit for the mathematics: the argument (coding a subset of `K × A` by the table of its distinct
rows and the ranks of its rows, then finding a whole slice of `A` inside the well-ordered part) is
due to @Cameron-Lyons, https://github.com/lefttosolve2/open-math-agents/pull/307882, who proved
it for sets as types. This file proves it for arbitrary models of first-order ZF.

Credit for the start of `Axioms`: `realize_relabel'`, `realize_mem`, `realize_alls_apply` and the
way of reading the axioms off the sentences follow
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-401912.R1.H1.lean

Outline. `Dfn P` says that `P` is first-order definable with parameters; it is proved by
following the shape of the expression. Given a family without a choice function let `A` be its
union, `D` the Hartogs number of `𝒫 A`, `K` that of `𝒫 (D × A)`, `K' = K ∪ H(𝒫 (K × A))`. The
exponents are `K × A` and `(D × A) ⊔ (K' × D)`.
-/

open FirstOrder FirstOrder.Language OMA.S_mo_401912

namespace OMA.Mo401912H2

/-! ## Definability toolkit -/

section Toolkit

variable {M : Type} [LSet.Structure M]

/-- Membership in a model of `LSet`. -/
def E (x y : M) : Prop := Structure.RelMap (L := LSet) memRel ![x, y]

instance memInst : Membership M M := ⟨fun a x => E x a⟩

theorem realize_relabel' {α β : Type} {k : ℕ} (φ : LSet.Formula α) (g : α → β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  change _ ↔ BoundedFormula.Realize φ _ default
  have hx : xs ∘ Fin.castAdd 0 = xs := by
    funext i
    exact congrArg xs (Fin.ext rfl)
  have hy : xs ∘ Fin.natAdd k = (default : Fin 0 → M) := funext fun i => Fin.elim0 i
  rw [hx, hy]

theorem realize_mem {α : Type} {k : ℕ} (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (mem a b).Realize v xs ↔ (Sum.elim v xs a) ∈ (Sum.elim v xs b) := by
  simp only [mem, Relations.boundedFormula₂, Relations.boundedFormula]
  change Structure.RelMap (L := LSet) memRel
    (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) ↔ _
  have h : (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) =
      ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i; fin_cases i <;> rfl
  exact (iff_of_eq (congrArg (Structure.RelMap (L := LSet) memRel) h)).trans Iff.rfl

theorem realize_equal {α : Type} {k : ℕ} (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (equal a b).Realize v xs ↔ Sum.elim v xs a = Sum.elim v xs b := by
  simp only [equal, BoundedFormula.realize_bdEqual, Term.realize_var]

/-- Contexts: nested products `((Unit × M) × M) × ...`. -/
class Ctx (M : Type) (Γ : Type) where
  ι : Type
  look : Γ → ι → M

/-- The newest variable, and the shift of older ones. -/
def vz {ι : Type} : M ⊕ Option ι := .inr none
def vs {ι : Type} : M ⊕ ι → M ⊕ Option ι := Sum.map id some

instance : Ctx M Unit := ⟨Empty, fun _ => Empty.elim⟩
instance {Γ : Type} [Ctx M Γ] : Ctx M (Γ × M) :=
  ⟨Option (Ctx.ι M Γ), fun v i => i.elim v.2 (Ctx.look v.1)⟩

/-- Value of a parameter or a variable. -/
def ev {Γ : Type} [Ctx M Γ] (v : Γ) : M ⊕ Ctx.ι M Γ → M := Sum.elim id (Ctx.look v)

variable {Γ Δ : Type} [Ctx M Γ] [Ctx M Δ]

/-- `P` is first-order definable with parameters from `M`. -/
def Dfn (P : Γ → Prop) : Prop :=
  ∃ φ : LSet.Formula (M ⊕ Ctx.ι M Γ), ∀ v, P v ↔ φ.Realize (ev v)

/-- `f` is a definable function. -/
def DF (f : Γ → M) : Prop := Dfn (M := M) (fun w : Γ × M => w.2 = f w.1)

theorem Dfn.congr {P Q : Γ → Prop} (h : Dfn (M := M) Q) (e : ∀ v, P v ↔ Q v) : Dfn (M := M) P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (e v).trans (hφ v)⟩

theorem Dfn.not {P : Γ → Prop} (h : Dfn (M := M) P) : Dfn (M := M) (fun v => ¬ P v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun v => (not_congr (hφ v)).trans Formula.realize_not.symm⟩

theorem Dfn.imp {P Q : Γ → Prop} (h : Dfn (M := M) P) (h' : Dfn (M := M) Q) :
    Dfn (M := M) (fun v => P v → Q v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.imp ψ, fun v => (imp_congr (hφ v) (hψ v)).trans Formula.realize_imp.symm⟩

theorem Dfn.and {P Q : Γ → Prop} (h : Dfn (M := M) P) (h' : Dfn (M := M) Q) :
    Dfn (M := M) (fun v => P v ∧ Q v) :=
  (h.imp h'.not).not.congr fun v => by tauto

theorem Dfn.or {P Q : Γ → Prop} (h : Dfn (M := M) P) (h' : Dfn (M := M) Q) :
    Dfn (M := M) (fun v => P v ∨ Q v) :=
  (h.not.imp h').congr fun v => by tauto

theorem Dfn.iff {P Q : Γ → Prop} (h : Dfn (M := M) P) (h' : Dfn (M := M) Q) :
    Dfn (M := M) (fun v => P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto

theorem Dfn.ex {P : Γ → M → Prop} (h : Dfn (M := M) (fun w : Γ × M => P w.1 w.2)) :
    Dfn (M := M) (fun v => ∃ x, P v x) := by
  obtain ⟨φ, hφ⟩ := h
  let g : M ⊕ Option (Ctx.ι M Γ) → (M ⊕ Ctx.ι M Γ) ⊕ Fin 1 :=
    Sum.elim (fun m => .inl (.inl m)) (fun o => o.elim (.inr 0) (fun i => .inl (.inr i)))
  refine ⟨(BoundedFormula.relabel g φ : LSet.BoundedFormula (M ⊕ Ctx.ι M Γ) 1).ex, fun v => ?_⟩
  change _ ↔ BoundedFormula.Realize _ (ev v) default
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  rw [realize_relabel']
  refine (hφ (v, x)).trans ?_
  have : (ev (v, x) : M ⊕ Option (Ctx.ι M Γ) → M) =
      Sum.elim (ev v) (Fin.snoc (α := fun _ => M) default x) ∘ g := by
    funext s
    rcases s with m | _ | i
    · rfl
    · exact (Fin.snoc_last (α := fun _ : Fin 1 => M) x default).symm
    · rfl
  exact iff_of_eq (congrArg φ.Realize this)

theorem Dfn.all {P : Γ → M → Prop} (h : Dfn (M := M) (fun w : Γ × M => P w.1 w.2)) :
    Dfn (M := M) (fun v => ∀ x, P v x) :=
  (Dfn.ex (P := fun v x => ¬ P v x) h.not).not.congr fun v => by simp only [not_exists, not_not]

theorem Dfn.reindex {P : Γ → Prop} (h : Dfn (M := M) P) (r : Δ → Γ)
    (ρ : Ctx.ι M Γ → M ⊕ Ctx.ι M Δ) (e : ∀ v i, Ctx.look (M := M) (r v) i = ev v (ρ i)) :
    Dfn (M := M) (fun v => P (r v)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel (Sum.elim Sum.inl ρ), fun v => ?_⟩
  rw [Formula.realize_relabel]
  refine (hφ (r v)).trans ?_
  have : ev (M := M) (r v) = ev v ∘ Sum.elim Sum.inl ρ := by
    funext s
    rcases s with m | i
    · rfl
    · exact e v i
  exact iff_of_eq (congrArg φ.Realize this)

theorem Dfn.evmem (s t : M ⊕ Ctx.ι M Γ) : Dfn (M := M) (fun v : Γ => ev v s ∈ ev v t) :=
  ⟨mem (.inl s) (.inl t), fun v => (realize_mem (.inl s) (.inl t) (ev v) default).symm⟩

theorem Dfn.eveq (s t : M ⊕ Ctx.ι M Γ) : Dfn (M := M) (fun v : Γ => ev v s = ev v t) :=
  ⟨equal (.inl s) (.inl t), fun v => (realize_equal (.inl s) (.inl t) (ev v) default).symm⟩

theorem Dfn.wk {P : Γ → Prop} (h : Dfn (M := M) P) : Dfn (M := M) (fun w : Γ × M => P w.1) :=
  h.reindex Prod.fst (fun i => vs (.inr i)) fun _ _ => rfl

theorem DF.v0 : DF (M := M) (fun w : Γ × M => w.2) :=
  Dfn.eveq (M := M) (Γ := (Γ × M) × M) vz (vs vz)

theorem DF.const (c : M) : DF (M := M) (fun _ : Γ => c) :=
  Dfn.eveq (M := M) (Γ := Γ × M) vz (.inl c)

theorem DF.wk {s : Γ → M} (h : DF s) : DF (fun w : Γ × M => s w.1) :=
  Dfn.reindex (Δ := (Γ × M) × M) h (fun w => (w.1.1, w.2))
    (fun o => o.elim vz fun i => vs (vs (.inr i))) fun v i => by cases i <;> rfl

theorem Dfn.mem {s t : Γ → M} (h : DF s) (h' : DF t) : Dfn (M := M) (fun v => s v ∈ t v) := by
  refine (Dfn.ex (P := fun v x => ∃ y, x = s v ∧ y = t v ∧ x ∈ y) (Dfn.ex
    (P := fun (w : Γ × M) y => w.2 = s w.1 ∧ y = t w.1 ∧ w.2 ∈ y) ?_)).congr fun v => by simp
  exact (Dfn.wk h).and (Dfn.and (DF.wk h')
    (Dfn.evmem (M := M) (Γ := (Γ × M) × M) (vs vz) vz))

theorem Dfn.eq {s t : Γ → M} (h : DF s) (h' : DF t) : Dfn (M := M) (fun v => s v = t v) :=
  (Dfn.ex (P := fun v x => x = s v ∧ x = t v) (Dfn.and h h')).congr fun v => by simp

/-- Definable predicates and functions of a fixed number of arguments. -/
def D1 (P : M → Prop) : Prop := Dfn (M := M) (fun v : Unit × M => P v.2)
def D2 (P : M → M → Prop) : Prop := Dfn (M := M) (fun v : (Unit × M) × M => P v.1.2 v.2)
def F1 (F : M → M) : Prop := DF (M := M) (fun v : Unit × M => F v.2)
def F2 (F : M → M → M) : Prop := DF (M := M) (fun v : (Unit × M) × M => F v.1.2 v.2)

theorem F1.app {F : M → M} (hF : F1 F) {s : Γ → M} (h : DF s) : DF (fun v => F (s v)) := by
  refine (Dfn.ex (P := fun (w : Γ × M) x => x = s w.1 ∧ w.2 = F x) (Dfn.and h.wk ?_)).congr
    fun v => by simp
  exact Dfn.reindex (Δ := (Γ × M) × M) hF (fun w => (((), w.2), w.1.2))
    (fun o => o.elim (vs vz) fun o => o.elim vz Empty.elim)
    fun v i => by rcases i with _ | _ | i <;> first | rfl | exact i.elim

theorem F2.app {F : M → M → M} (hF : F2 F) {s t : Γ → M} (h : DF s) (h' : DF t) :
    DF (fun v => F (s v) (t v)) := by
  refine (Dfn.ex (P := fun (w : Γ × M) x => ∃ y, x = s w.1 ∧ y = t w.1 ∧ w.2 = F x y)
    (Dfn.ex (P := fun (w : (Γ × M) × M) y => w.2 = s w.1.1 ∧ y = t w.1.1 ∧ w.1.2 = F w.2 y)
    (Dfn.and (Dfn.wk h.wk) (Dfn.and h'.wk.wk ?_)))).congr fun v => by simp
  exact Dfn.reindex (Δ := ((Γ × M) × M) × M) hF (fun w => ((((), w.1.2), w.2), w.1.1.2))
    (fun o => o.elim (vs (vs vz)) fun o => o.elim vz
      fun o => o.elim (vs vz) Empty.elim)
    fun v i => by rcases i with _ | _ | _ | i <;> first | rfl | exact i.elim

/-- Fixing the outer context turns its variables into parameters. -/
theorem Dfn.fix {P : Γ → M → Prop} (h : Dfn (M := M) (fun w : Γ × M => P w.1 w.2)) (v : Γ) :
    D1 (P v) :=
  Dfn.reindex (Δ := Unit × M) h (fun w => (v, w.2))
    (fun o => o.elim vz fun i => .inl (Ctx.look v i)) fun v i => by cases i <;> rfl

theorem DF.wk1 {s : Γ → M} (h : DF s) : DF (fun w : Γ × M => s w.1) := h.wk
theorem DF.wk2 {s : Γ → M} (h : DF s) : DF (fun w : (Γ × M) × M => s w.1.1) := h.wk.wk
theorem DF.wk3 {s : Γ → M} (h : DF s) : DF (fun w : ((Γ × M) × M) × M => s w.1.1.1) := h.wk.wk.wk
theorem DF.wk4 {s : Γ → M} (h : DF s) :
    DF (fun w : (((Γ × M) × M) × M) × M => s w.1.1.1.1) := h.wk.wk.wk.wk
theorem DF.wk5 {s : Γ → M} (h : DF s) :
    DF (fun w : ((((Γ × M) × M) × M) × M) × M => s w.1.1.1.1.1) := h.wk.wk.wk.wk.wk
theorem DF.v1 : DF (M := M) (fun w : (Γ × M) × M => w.1.2) := DF.v0.wk
theorem DF.v2 : DF (M := M) (fun w : ((Γ × M) × M) × M => w.1.1.2) := DF.v0.wk.wk
theorem DF.v3 : DF (M := M) (fun w : (((Γ × M) × M) × M) × M => w.1.1.1.2) := DF.v0.wk.wk.wk
theorem DF.v4 : DF (M := M) (fun w : ((((Γ × M) × M) × M) × M) × M => w.1.1.1.1.2) :=
  DF.v0.wk.wk.wk.wk
theorem DF.v5 : DF (M := M) (fun w : (((((Γ × M) × M) × M) × M) × M) × M => w.1.1.1.1.1.2) :=
  DF.v0.wk.wk.wk.wk.wk
theorem DF.v6 : DF (M := M)
    (fun w : ((((((Γ × M) × M) × M) × M) × M) × M) × M => w.1.1.1.1.1.1.2) :=
  DF.v0.wk.wk.wk.wk.wk.wk

/-- The set of all `x` with `P x`, if there is one. -/
noncomputable def comp [Nonempty M] (P : M → Prop) : M :=
  open Classical in
  if h : ∃ b : M, ∀ x, x ∈ b ↔ P x then h.choose
  else if h' : ∃ b : M, ∀ x, ¬ x ∈ b then h'.choose else Classical.arbitrary M

end Toolkit

/-! ## The axioms of ZF, semantically -/

section Axioms

variable {M : Type} [LSet.Structure M]

theorem zf_ax [hM : M ⊨ ZF] {φ : LSet.Sentence} (h : IsZFAxiom φ) : M ⊨ φ :=
  hM.realize_of_mem φ h

theorem realize_alls_apply : ∀ {n : ℕ} (φ : LSet.BoundedFormula Empty n) (xs : Fin n → M),
    φ.alls.Realize (default : Empty → M) → φ.Realize default xs
  | 0, φ, xs, h => by
    have hxs : xs = default := funext fun i => Fin.elim0 i
    subst hxs
    exact h
  | n + 1, φ, xs, h => by
    have h1 := realize_alls_apply φ.all (Fin.init xs) h
    have h2 := (BoundedFormula.realize_all.mp h1) (xs (Fin.last n))
    simpa only [Fin.snoc_init_self] using h2

theorem snoc_0 (xs : Fin 0 → M) (a : M) : Fin.snoc (α := fun _ : Fin 1 => M) xs a = ![a] := by
  funext i; fin_cases i
  exact Fin.snoc_last (α := fun _ : Fin 1 => M) a xs

theorem snoc_1 (a b : M) : Fin.snoc (α := fun _ : Fin 2 => M) ![a] b = ![a, b] := by
  funext i; fin_cases i <;> rfl

theorem snoc_2 (a b c : M) : Fin.snoc (α := fun _ : Fin 3 => M) ![a, b] c = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

theorem snoc_3 (a b c d : M) :
    Fin.snoc (α := fun _ : Fin 4 => M) ![a, b, c] d = ![a, b, c, d] := by
  funext i; fin_cases i <;> rfl

theorem realize_one {β : Type} {k : ℕ} (φ : LSet.Formula (Fin 1)) (a : β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a] φ).Realize v xs ↔ φ.Realize ![Sum.elim v xs a] := by
  rw [realize_relabel']
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext i; fin_cases i; rfl

theorem realize_two {β : Type} {k : ℕ} (φ : LSet.Formula (Fin 2)) (a b : β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [realize_relabel']
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext i; fin_cases i <;> rfl

theorem realize_three {β : Type} {k : ℕ} (φ : LSet.Formula (Fin 3)) (a b c : β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
  rw [realize_relabel']
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext i; fin_cases i <;> rfl

/-- `p` is the ordered pair `⟨x, y⟩`. -/
def KP (p x y : M) : Prop :=
  ∃ a b, ((∀ z, z ∈ a ↔ z = x ∨ z = x) ∧ (∀ z, z ∈ b ↔ z = x ∨ z = y)) ∧
    ∀ z, z ∈ p ↔ z = a ∨ z = b

/-- `⟨x, y⟩ ∈ f`. -/
def PM (f x y : M) : Prop := ∃ p, p ∈ f ∧ KP p x y

/-- `f` is a function with domain `d`. -/
def FO (f d : M) : Prop :=
  (∀ p, p ∈ f → ∃ x y, x ∈ d ∧ KP p x y) ∧
    ∀ x, x ∈ d → ∃ y, PM f x y ∧ ∀ y', PM f x y' → y' = y

/-- `f` is an injection from `d` into `r`. -/
def IJ (f d r : M) : Prop :=
  (FO f d ∧ ∀ x y, x ∈ d ∧ PM f x y → y ∈ r) ∧
    ∀ x x' y, ((x ∈ d ∧ x' ∈ d) ∧ PM f x y) ∧ PM f x' y → x = x'

theorem r_pair (p x y : M) :
    unorderedPairF.Realize ![p, x, y] ↔ ∀ z, z ∈ p ↔ z = x ∨ z = y := by
  change BoundedFormula.Realize unorderedPairF ![p, x, y] default ↔ _
  simp [-BoundedFormula.realize_relabel, unorderedPairF, realize_mem, realize_equal, snoc_0]

theorem r_kp (p x y : M) : orderedPairF.Realize ![p, x, y] ↔ KP p x y := by
  change BoundedFormula.Realize orderedPairF ![p, x, y] default ↔ _
  simp [-BoundedFormula.realize_relabel, orderedPairF, unorderedPair, realize_three, r_pair, snoc_0, snoc_1, KP]

theorem r_pm (f x y : M) : pairMemF.Realize ![f, x, y] ↔ PM f x y := by
  change BoundedFormula.Realize pairMemF ![f, x, y] default ↔ _
  simp [-BoundedFormula.realize_relabel, pairMemF, orderedPair, realize_mem, realize_three, r_kp, snoc_0, PM]

theorem r_fo (f d : M) : functionOnF.Realize ![f, d] ↔ FO f d := by
  change BoundedFormula.Realize functionOnF ![f, d] default ↔ _
  simp [-BoundedFormula.realize_relabel, functionOnF, orderedPair, pairMem, realize_mem, realize_equal, realize_three, r_kp, r_pm,
    snoc_0, snoc_1, snoc_2, FO]

theorem r_ij (f d r : M) : injectionF.Realize ![f, d, r] ↔ IJ f d r := by
  have h : mapsToF.Realize ![f, d, r] ↔ (FO f d ∧ ∀ x y, x ∈ d ∧ PM f x y → y ∈ r) := by
    change BoundedFormula.Realize mapsToF ![f, d, r] default ↔ _
    simp [-BoundedFormula.realize_relabel, mapsToF, functionOn, pairMem, realize_mem, realize_two, realize_three, r_fo, r_pm,
      snoc_0, snoc_1]
  change BoundedFormula.Realize injectionF ![f, d, r] default ↔ _
  simp [-BoundedFormula.realize_relabel, injectionF, mapsTo, pairMem, realize_mem, realize_equal, realize_three, h, r_pm,
    snoc_0, snoc_1, snoc_2, IJ]

theorem r_sub (a b : M) : subsetF.Realize ![a, b] ↔ ∀ x, x ∈ a → x ∈ b := by
  change BoundedFormula.Realize subsetF ![a, b] default ↔ _
  simp [-BoundedFormula.realize_relabel, subsetF, realize_mem, snoc_0]

theorem r_pow (p a : M) : isPowerSetF.Realize ![p, a] ↔ ∀ x, x ∈ p ↔ ∀ y, y ∈ x → y ∈ a := by
  change BoundedFormula.Realize isPowerSetF ![p, a] default ↔ _
  simp [-BoundedFormula.realize_relabel, isPowerSetF, subset, realize_mem, realize_two, r_sub, snoc_0]

theorem r_lt (a b : M) :
    cardLtF.Realize ![a, b] ↔ (∃ f, IJ f a b) ∧ ¬ ∃ f, IJ f b a := by
  change BoundedFormula.Realize cardLtF ![a, b] default ↔ _
  simp [-BoundedFormula.realize_relabel, cardLtF, injection, realize_three, r_ij, snoc_0]

theorem r_nonempty (a : M) : isNonemptyF.Realize ![a] ↔ ∃ x, x ∈ a := by
  change BoundedFormula.Realize isNonemptyF ![a] default ↔ _
  simp [-BoundedFormula.realize_relabel, isNonemptyF, realize_mem, snoc_0]

theorem r_ac : M ⊨ AC ↔ ∀ A : M, (∀ s, s ∈ A → ∃ x, x ∈ s) →
    ∃ c, FO c A ∧ ∀ s, s ∈ A → ∃ x, PM c s x ∧ x ∈ s := by
  have h (c A : M) : choiceOnF.Realize ![c, A] ↔
      FO c A ∧ ∀ s, s ∈ A → ∃ x, PM c s x ∧ x ∈ s := by
    change BoundedFormula.Realize choiceOnF ![c, A] default ↔ _
    simp [-BoundedFormula.realize_relabel, choiceOnF, functionOn, pairMem, realize_mem, realize_two, realize_three, r_fo, r_pm,
      snoc_0, snoc_1]
  change BoundedFormula.Realize AC (default : Empty → M) default ↔ _
  simp [-BoundedFormula.realize_relabel, AC, isNonempty, choiceOn, realize_mem, realize_one, realize_two, r_nonempty, h,
    snoc_0, snoc_1]

variable [M ⊨ ZF]

theorem ext {a b : M} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have hax : BoundedFormula.Realize extensionality (default : Empty → M) default :=
    zf_ax IsZFAxiom.extensionality
  simp [-BoundedFormula.realize_relabel, extensionality, realize_mem, realize_equal, snoc_0, snoc_1, snoc_2] at hax
  exact hax a b h

theorem ex_empty : ∃ e : M, ∀ x, ¬ x ∈ e := by
  have hax : BoundedFormula.Realize emptySet (default : Empty → M) default :=
    zf_ax IsZFAxiom.emptySet
  have h (a : M) : isEmptyF.Realize ![a] ↔ ∀ x, ¬ x ∈ a := by
    change BoundedFormula.Realize isEmptyF ![a] default ↔ _
    simp [-BoundedFormula.realize_relabel, isEmptyF, realize_mem, snoc_0]
  simpa [-BoundedFormula.realize_relabel, emptySet, isEmpty, realize_one, h, snoc_0] using hax

theorem ex_pair (x y : M) : ∃ p : M, ∀ z, z ∈ p ↔ z = x ∨ z = y := by
  have hax : BoundedFormula.Realize pairing (default : Empty → M) default :=
    zf_ax IsZFAxiom.pairing
  simp [-BoundedFormula.realize_relabel, pairing, unorderedPair, realize_three, r_pair, snoc_0, snoc_1, snoc_2] at hax
  exact hax x y

theorem ex_union (A : M) : ∃ u : M, ∀ z, z ∈ u ↔ ∃ a, a ∈ A ∧ z ∈ a := by
  have hax : BoundedFormula.Realize union (default : Empty → M) default :=
    zf_ax IsZFAxiom.union
  simp [-BoundedFormula.realize_relabel, union, realize_mem, snoc_0, snoc_1, snoc_2, snoc_3] at hax
  exact hax A

theorem ex_pow (a : M) : ∃ p : M, ∀ x, x ∈ p ↔ ∀ y, y ∈ x → y ∈ a := by
  have hax : BoundedFormula.Realize powerSet (default : Empty → M) default :=
    zf_ax IsZFAxiom.powerSet
  simp [-BoundedFormula.realize_relabel, powerSet, isPowerSet, realize_two, r_pow, snoc_0, snoc_1] at hax
  exact hax a

theorem found {s x : M} (h : x ∈ s) : ∃ y, y ∈ s ∧ ∀ z, z ∈ y → ¬ z ∈ s := by
  have hax : BoundedFormula.Realize foundation (default : Empty → M) default :=
    zf_ax IsZFAxiom.foundation
  simp [-BoundedFormula.realize_relabel, foundation, isNonempty, realize_one, r_nonempty, realize_mem, snoc_0, snoc_1, snoc_2] at hax
  exact hax s x h

theorem realize_appRel {n k : ℕ} (φ : LSet.Formula (Fin (n + 2))) (x y : Fin (n + k))
    (ps : Fin n → M) (xs : Fin (n + k) → M) (h : ∀ i, xs (Fin.castAdd k i) = ps i) :
    (appRel k φ x y).Realize default xs ↔
      φ.Realize (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps (xs x)) (xs y)) := by
  unfold appRel
  rw [realize_relabel']
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext j
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
  · simp
  · simp
  · simp [h]

theorem ex_repl_aux {n : ℕ} (φ : LSet.Formula (Fin (n + 2))) (ps : Fin n → M) (a : M)
    (R : M → M → Prop)
    (hR : ∀ x y, R x y ↔ φ.Realize (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps x) y))
    (hf : ∀ x y y', x ∈ a → R x y → R x y' → y = y') :
    ∃ b : M, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ R x y := by
  have hax : BoundedFormula.Realize (replacement φ) (default : Empty → M) default :=
    zf_ax (IsZFAxiom.replacement φ)
  have h0 := BoundedFormula.realize_all.mp (realize_alls_apply _ ps hax) a
  rw [BoundedFormula.realize_imp] at h0
  have key (u v w : M) (i : Fin n) : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M)
      (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) u) v) w (Fin.castAdd 4 i) = ps i := by
    have hi : Fin.castAdd 4 i = i.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    rw [hi]; simp only [Fin.snoc_castSucc]
  have h1 := h0 ?_
  · obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp h1
    refine ⟨b, fun y => ?_⟩
    have hy := BoundedFormula.realize_all.mp hb y
    rw [BoundedFormula.realize_iff, realize_mem, BoundedFormula.realize_ex] at hy
    simp only [bv, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hy
    refine hy.trans (exists_congr fun x => ?_)
    rw [BoundedFormula.realize_inf, realize_mem, realize_appRel _ _ _ ps _ (key b y x), hR]
    simp only [bv, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  · refine BoundedFormula.realize_all.mpr fun x => BoundedFormula.realize_all.mpr fun y =>
      BoundedFormula.realize_all.mpr fun y' => ?_
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      realize_mem, realize_equal, realize_appRel _ _ _ ps _ (key x y y'),
      realize_appRel _ _ _ ps _ (key x y y')]
    simp only [bv, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    rintro ⟨⟨hx, h2⟩, h3⟩
    exact hf x y y' hx ((hR _ _).mpr h2) ((hR _ _).mpr h3)

/-- Replacement for definable relations. -/
theorem ex_repl {R : M → M → Prop} (h : D2 R) (a : M)
    (hf : ∀ x y y', x ∈ a → R x y → R x y' → y = y') :
    ∃ b : M, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ R x y := by
  classical
  obtain ⟨φ, hφ⟩ := h
  let e := φ.freeVarFinset.equivFin
  let k := φ.freeVarFinset.card
  let f : φ.freeVarFinset → Fin (k + 2) := fun s =>
    match s.1 with
    | .inl _ => (e s).castSucc.castSucc
    | .inr none => Fin.last (k + 1)
    | .inr (some _) => (Fin.last k).castSucc
  let ps : Fin k → M := fun i =>
    match (e.symm i).1 with
    | .inl m => m
    | .inr _ => a
  refine ex_repl_aux (BoundedFormula.restrictFreeVar φ f) ps a R (fun x y => ?_) hf
  refine (hφ (((), x), y)).trans ?_
  refine (BoundedFormula.realize_restrictFreeVar _ (fun s => ?_)).symm
  obtain ⟨s, hs⟩ := s
  rcases s with m | _ | _ | i
  · simp only [f, Fin.snoc_castSucc, ps, Equiv.symm_apply_apply]; rfl
  · simp only [f]; exact Fin.snoc_last (α := fun _ => M) _ _
  · simp only [f, Fin.snoc_castSucc]; exact Fin.snoc_last (α := fun _ => M) _ _
  · exact i.elim

end Axioms

/-! ## Sets, functions and ordinals inside a model -/

section Sets

variable {M : Type} [LSet.Structure M] [Nonempty M] [M ⊨ ZF]
variable {Γ : Type} [Ctx M Γ]

theorem mem_comp {P : M → Prop} (h : ∃ b : M, ∀ x, x ∈ b ↔ P x) (x : M) :
    x ∈ comp P ↔ P x := by
  unfold comp
  rw [dif_pos h]
  exact h.choose_spec x

theorem Dfn.prop (p : Prop) : Dfn (M := M) (fun _ : Γ => p) := by
  obtain ⟨c⟩ := ‹Nonempty M›
  by_cases h : p
  · exact (Dfn.eq (DF.const c) (DF.const c)).congr fun _ => by simp [h]
  · exact (Dfn.eq (DF.const c) (DF.const c)).not.congr fun _ => by simp [h]

theorem df_comp {P : Γ → M → Prop} (h : Dfn (M := M) (fun w : Γ × M => P w.1 w.2)) :
    DF (fun v => comp (P v)) := by
  have h2 : Dfn (M := M) (fun w : (Γ × M) × M => P w.1.1 w.2) :=
    Dfn.reindex (Δ := (Γ × M) × M) h (fun w => (w.1.1, w.2))
      (fun o => o.elim vz fun i => vs (vs (.inr i))) fun v i => by cases i <;> rfl
  have h3 : Dfn (M := M) (fun w : ((Γ × M) × M) × M => P w.1.1.1 w.2) :=
    Dfn.reindex (Δ := ((Γ × M) × M) × M) h (fun w => (w.1.1.1, w.2))
      (fun o => o.elim vz fun i => vs (vs (vs (.inr i)))) fun v i => by cases i <;> rfl
  refine (Dfn.or (Dfn.all (P := fun (w : Γ × M) x => x ∈ w.2 ↔ P w.1 x)
      ((Dfn.mem DF.v0 DF.v0.wk).iff h2))
    (Dfn.and (Dfn.ex (P := fun (w : Γ × M) b => ∀ x, x ∈ b ↔ P w.1 x)
      (Dfn.all (P := fun (w : (Γ × M) × M) x => x ∈ w.2 ↔ P w.1.1 x)
        ((Dfn.mem DF.v0 DF.v0.wk).iff h3))).not
      (Dfn.all (P := fun (w : Γ × M) x => ¬ x ∈ w.2) (Dfn.mem DF.v0 DF.v0.wk).not))).congr ?_
  rintro ⟨v, y⟩
  change y = comp (P v) ↔ (∀ x, x ∈ y ↔ P v x) ∨ (¬ ∃ b, ∀ x, x ∈ b ↔ P v x) ∧ ∀ x, ¬ x ∈ y
  by_cases he : ∃ b : M, ∀ x, x ∈ b ↔ P v x
  · refine ⟨fun e => .inl fun x => by rw [e, mem_comp he], ?_⟩
    rintro (h | h)
    · exact ext fun x => (h x).trans (mem_comp he x).symm
    · exact absurd he h.1
  · have hc : ∀ x, ¬ x ∈ comp (P v) := by
      unfold comp
      rw [dif_neg he, dif_pos ex_empty]
      exact (ex_empty (M := M)).choose_spec
    refine ⟨fun e => .inr ⟨he, by rw [e]; exact hc⟩, ?_⟩
    rintro (h | h)
    · exact absurd ⟨y, h⟩ he
    · exact ext fun x => iff_of_false (h.2 x) (hc x)

theorem ex_sep {P : M → Prop} (h : D1 P) (a : M) : ∃ b : M, ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  obtain ⟨b, hb⟩ := ex_repl (R := fun x y => x = y ∧ P x)
    (Dfn.and (Dfn.eq DF.v1 DF.v0) (Dfn.wk h)) a
    (fun x y y' _ h h' => h.1.symm.trans h'.1)
  refine ⟨b, fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨y, h1, rfl, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, rfl, h2⟩

/-- A class contained in a set is a set. -/
theorem ex_sub {P : M → Prop} (h : D1 P) (a : M) (ha : ∀ x, P x → x ∈ a) :
    ∃ b : M, ∀ x, x ∈ b ↔ P x := by
  obtain ⟨b, hb⟩ := ex_sep h a
  exact ⟨b, fun x => (hb x).trans ⟨And.right, fun h => ⟨ha x h, h⟩⟩⟩

theorem ex_img {F : M → M} (h : F1 F) (a : M) : ∃ b : M, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ y = F x :=
  ex_repl (R := fun x y => y = F x) h a fun _ _ _ _ h h' => h.trans h'.symm

/-- The empty set, unordered pairs, unions, power sets, images. -/
noncomputable def emp : M := comp fun _ => False
noncomputable def upr (a b : M) : M := comp fun z => z = a ∨ z = b
noncomputable def op (a b : M) : M := upr (upr a a) (upr a b)
noncomputable def U (a : M) : M := comp fun z => ∃ x, x ∈ a ∧ z ∈ x
noncomputable def pow (a : M) : M := comp fun z => ∀ x, x ∈ z → x ∈ a
noncomputable def img (a : M) (F : M → M) : M := comp fun z => ∃ x, x ∈ a ∧ z = F x
noncomputable def cup (a b : M) : M := comp fun z => z ∈ a ∨ z ∈ b
noncomputable def prod (a b : M) : M := comp fun z => ∃ x, x ∈ a ∧ ∃ y, y ∈ b ∧ z = op x y

theorem mem_emp (x : M) : ¬ x ∈ (emp : M) := by
  rw [emp, mem_comp]
  · exact id
  · simpa using ex_empty (M := M)

theorem mem_upr {a b x : M} : x ∈ upr a b ↔ x = a ∨ x = b := mem_comp (ex_pair a b) x
theorem mem_U {a x : M} : x ∈ U a ↔ ∃ y, y ∈ a ∧ x ∈ y := mem_comp (ex_union a) x
theorem mem_pow {a x : M} : x ∈ pow a ↔ ∀ y, y ∈ x → y ∈ a := mem_comp (ex_pow a) x
theorem mem_img {a y : M} {F : M → M} (h : F1 F) : y ∈ img a F ↔ ∃ x, x ∈ a ∧ y = F x :=
  mem_comp (ex_img h a) y
theorem mem_cup {a b x : M} : x ∈ cup a b ↔ x ∈ a ∨ x ∈ b := by
  refine mem_comp ⟨U (upr a b), fun x => mem_U.trans ?_⟩ x
  constructor
  · rintro ⟨y, h, hx⟩
    rcases mem_upr.mp h with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (h | h)
    · exact ⟨a, mem_upr.mpr (.inl rfl), h⟩
    · exact ⟨b, mem_upr.mpr (.inr rfl), h⟩

theorem df_upr {s t : Γ → M} (hs : DF s) (ht : DF t) : DF (fun v => upr (s v) (t v)) := by
  unfold OMA.Mo401912H2.upr; repeat' with_reducible (first
      | exact DF.v0 | exact DF.wk1 (by assumption) | apply Dfn.or | apply Dfn.eq | apply df_comp)
theorem df_op {s t : Γ → M} (hs : DF s) (ht : DF t) : DF (fun v => op (s v) (t v)) := by
  unfold OMA.Mo401912H2.op; repeat' with_reducible (first
      | apply df_upr | assumption)
theorem df_U {s : Γ → M} (hs : DF s) : DF (fun v => U (s v)) := by
  unfold OMA.Mo401912H2.U; repeat' with_reducible (first
      | exact DF.v0 | exact DF.v1 | exact DF.wk2 (by assumption) | apply Dfn.and | apply Dfn.ex
      | apply Dfn.mem | apply df_comp)
theorem df_pow {s : Γ → M} (hs : DF s) : DF (fun v => pow (s v)) := by
  unfold OMA.Mo401912H2.pow; repeat' with_reducible (first
      | exact DF.v0 | exact DF.v1 | exact DF.wk2 (by assumption) | apply Dfn.mem | apply df_comp
      | apply Dfn.imp | apply Dfn.all)

theorem DF.shift {F : Γ → M → M} (h : DF (fun w : Γ × M => F w.1 w.2)) :
    DF (fun w : (Γ × M) × M => F w.1.1 w.2) :=
  Dfn.reindex (Δ := ((Γ × M) × M) × M) h (fun w => ((w.1.1.1, w.1.2), w.2))
    (fun o => o.elim vz fun o => o.elim (vs vz) fun i => vs (vs (vs (.inr i)))) fun v i => by
      rcases i with _ | _ | i <;> rfl

theorem df_img {s : Γ → M} {F : Γ → M → M} (hs : DF s) (h : DF (fun w : Γ × M => F w.1 w.2)) :
    DF (fun v => img (s v) (F v)) := by
  have h2 := h.shift
  unfold OMA.Mo401912H2.img
  refine df_comp (Dfn.ex (P := fun (w : Γ × M) x => x ∈ s w.1 ∧ w.2 = F w.1 x) ?_)
  repeat' with_reducible (first
      | assumption | exact DF.v0 | exact DF.v1 | exact DF.wk2 (by assumption) | apply Dfn.and
      | apply Dfn.mem | apply Dfn.eq)

theorem upr_inj {a b b' : M} (h : upr a b = upr a b') : b = b' := by
  have h1 : b ∈ upr a b' := h ▸ mem_upr.mpr (.inr rfl)
  have h2 : b' ∈ upr a b := h ▸ mem_upr.mpr (.inr rfl)
  rcases mem_upr.mp h1 with e | e
  · rcases mem_upr.mp h2 with e' | e'
    · exact e.trans e'.symm
    · exact e'.symm
  · exact e

theorem op_inj {a b a' b' : M} (h : op a b = op a' b') : a = a' ∧ b = b' := by
  have ha : a = a' := by
    have h1 : upr a a ∈ op a' b' := h ▸ mem_upr.mpr (.inl rfl)
    have h2 : a' ∈ upr a a := by
      rcases mem_upr.mp h1 with e | e <;> exact e ▸ mem_upr.mpr (.inl rfl)
    rcases mem_upr.mp h2 with e | e <;> exact e.symm
  subst ha
  exact ⟨rfl, upr_inj (upr_inj h)⟩

theorem op_eq {a b a' b' : M} : op a b = op a' b' ↔ a = a' ∧ b = b' :=
  ⟨op_inj, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem mem_prod {a b z : M} : z ∈ prod a b ↔ ∃ x, x ∈ a ∧ ∃ y, y ∈ b ∧ z = op x y := by
  have h1 (x : M) : F1 (fun y => op x y) := by unfold F1; repeat' with_reducible (first
      | apply df_op | exact DF.const _ | exact DF.v0)
  have h2 : F1 (fun x => img b fun y => op x y) := by unfold F1; repeat' with_reducible (first
      | apply df_img | apply df_op | exact DF.const _ | exact DF.v0 | exact DF.v1)
  refine mem_comp ⟨U (img a fun x => img b fun y => op x y), fun z => ?_⟩ z
  rw [mem_U]
  constructor
  · rintro ⟨y, h, hz⟩
    obtain ⟨x, hx, rfl⟩ := (mem_img h2).mp h
    exact ⟨x, hx, (mem_img (h1 x)).mp hz⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, (mem_img h2).mpr ⟨x, hx, rfl⟩, (mem_img (h1 x)).mpr h⟩

theorem op_mem_prod {a b x y : M} : op x y ∈ prod a b ↔ x ∈ a ∧ y ∈ b := by
  rw [mem_prod]
  constructor
  · rintro ⟨x', h, y', h', e⟩
    obtain ⟨rfl, rfl⟩ := op_inj e
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨x, h, y, h', rfl⟩

/-- Definite description. -/
noncomputable def the (P : M → Prop) : M := comp fun z => ∃ y, P y ∧ z ∈ y

theorem the_eq {P : M → Prop} {y : M} (h : P y) (hu : ∀ y', P y' → y' = y) : the P = y := by
  have (z : M) : z ∈ y ↔ ∃ y, P y ∧ z ∈ y :=
    ⟨fun hz => ⟨y, h, hz⟩, fun ⟨y', h', hz⟩ => hu y' h' ▸ hz⟩
  exact ext fun z => (mem_comp ⟨y, this⟩ z).trans (this z).symm

theorem df_the {P : Γ → M → Prop} (h : Dfn (M := M) (fun w : Γ × M => P w.1 w.2)) :
    DF (fun v => the (P v)) := by
  have h2 : Dfn (M := M) (fun w : (Γ × M) × M => P w.1.1 w.2) :=
    Dfn.reindex (Δ := (Γ × M) × M) h (fun w => (w.1.1, w.2))
      (fun o => o.elim vz fun i => vs (vs (.inr i))) fun v i => by cases i <;> rfl
  unfold OMA.Mo401912H2.the
  refine df_comp (Dfn.ex (P := fun (w : Γ × M) x => P w.1 x ∧ w.2 ∈ x) (h2.and ?_))
  repeat' with_reducible (first
      | exact DF.v0 | exact DF.v1 | apply Dfn.mem)

/-- Value of an internal function, and the internal graph of a definable function. -/
noncomputable def ap (f x : M) : M := the fun y => op x y ∈ f
noncomputable def fn (a : M) (F : M → M) : M := img a fun x => op x (F x)

theorem df_ap {s t : Γ → M} (hs : DF s) (ht : DF t) : DF (fun v => ap (s v) (t v)) := by
  unfold OMA.Mo401912H2.ap; repeat' with_reducible (first
      | apply df_the | apply df_op | exact DF.v0 | exact DF.wk1 (by assumption) | apply Dfn.mem)

theorem F1.graph {F : M → M} (h : F1 F) : F1 (fun x => op x (F x)) := by
  unfold F1 at *; repeat' with_reducible (first
      | apply df_op | assumption | exact DF.v0)

theorem op_mem_fn {a x y : M} {F : M → M} (h : F1 F) : op x y ∈ fn a F ↔ x ∈ a ∧ y = F x := by
  rw [fn, mem_img h.graph]
  constructor
  · rintro ⟨x', h, e⟩
    obtain ⟨rfl, rfl⟩ := op_inj e
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨x, h, rfl⟩

theorem ap_fn {a x : M} {F : M → M} (h : F1 F) (hx : x ∈ a) : ap (fn a F) x = F x :=
  the_eq ((op_mem_fn h).mpr ⟨hx, rfl⟩) fun _ hy => ((op_mem_fn h).mp hy).2

/-- `f` codes an injection from `a` to `b`. -/
def Inj (f a b : M) : Prop :=
  (∀ x, x ∈ a → ap f x ∈ b) ∧ ∀ x, x ∈ a → ∀ y, y ∈ a → ap f x = ap f y → x = y

def Le (a b : M) : Prop := ∃ f, Inj f a b

theorem dfn_Inj {r s t : Γ → M} (hr : DF r) (hs : DF s) (ht : DF t) :
    Dfn (M := M) (fun v => Inj (r v) (s v) (t v)) := by
  unfold OMA.Mo401912H2.Inj; repeat' with_reducible (first
      | apply df_ap | exact DF.v0 | exact DF.v1 | exact DF.wk1 (by assumption)
      | exact DF.wk2 (by assumption) | apply Dfn.and | apply Dfn.mem | apply Dfn.eq
      | apply Dfn.imp | apply Dfn.all)
theorem dfn_Le {s t : Γ → M} (hs : DF s) (ht : DF t) : Dfn (M := M) (fun v => Le (s v) (t v)) := by
  unfold OMA.Mo401912H2.Le; repeat' with_reducible (first
      | apply dfn_Inj | exact DF.v0 | exact DF.wk1 (by assumption) | apply Dfn.ex)

theorem f1_ap (f : M) : F1 (ap f) := by unfold F1; repeat' with_reducible (first
    | apply df_ap | exact DF.const _ | exact DF.v0)

theorem le_of {a b : M} {F : M → M} (h : F1 F) (h1 : ∀ x, x ∈ a → F x ∈ b)
    (h2 : ∀ x, x ∈ a → ∀ y, y ∈ a → F x = F y → x = y) : Le a b :=
  ⟨fn a F, fun x hx => by rw [ap_fn h hx]; exact h1 x hx, fun x hx y hy e => by
    rw [ap_fn h hx, ap_fn h hy] at e; exact h2 x hx y hy e⟩

theorem Le.trans {a b c : M} : Le a b → Le b c → Le a c := by
  rintro ⟨f, h1, h2⟩ ⟨g, h3, h4⟩
  refine le_of (F := fun x => ap g (ap f x)) (by unfold F1; repeat' with_reducible (first
      | apply df_ap | exact DF.const _ | exact DF.v0)) (fun x hx => h3 _ (h1 x hx)) ?_
  exact fun x hx y hy e => h2 x hx y hy (h4 _ (h1 x hx) _ (h1 y hy) e)

theorem le_sub {a b : M} (h : ∀ x, x ∈ a → x ∈ b) : Le a b :=
  le_of (F := fun x => x) (by unfold F1; repeat' with_reducible (first
      | exact DF.v0)) h fun _ _ _ _ e => e

theorem img_sub {a b : M} {F : M → M} (hF : F1 F) (h : ∀ x, x ∈ a → x ∈ b) :
    ∀ y, y ∈ img a F → y ∈ img b F := by
  intro y hy
  obtain ⟨x, hx, e⟩ := (mem_img hF).mp hy
  exact (mem_img hF).mpr ⟨x, h x hx, e⟩

theorem img_congr {a : M} {F G : M → M} (h : ∀ x, x ∈ a → F x = G x) : img a F = img a G := by
  unfold img
  congr 1
  funext z
  exact propext (exists_congr fun x => and_congr_right fun hx => by rw [h x hx])

theorem le_pow {a b : M} : Le a b → Le (pow a) (pow b) := by
  rintro ⟨f, h1, h2⟩
  have hf := f1_ap f
  refine le_of (F := fun s => img s (ap f)) (by unfold F1; repeat' with_reducible (first
      | apply df_img | apply df_ap | exact DF.const _ | exact DF.v0)) ?_ ?_
  · intro s hs
    refine mem_pow.mpr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_img hf).mp hy
    exact h1 x (mem_pow.mp hs x hx)
  · have key (s t : M) (hs : s ∈ pow a) (ht : t ∈ pow a) (e : img s (ap f) = img t (ap f)) (x : M)
        (hx : x ∈ s) : x ∈ t := by
      have : ap f x ∈ img t (ap f) := e ▸ (mem_img hf).mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e'⟩ := (mem_img hf).mp this
      exact h2 x (mem_pow.mp hs x hx) y (mem_pow.mp ht y hy) e' ▸ hy
    exact fun s hs t ht e => ext fun x => ⟨key s t hs ht e x, key t s ht hs e.symm x⟩

theorem KP_iff {p x y : M} : KP p x y ↔ p = op x y := by
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hp⟩
    have ea : a = upr x x := ext fun z => (ha z).trans mem_upr.symm
    have eb : b = upr x y := ext fun z => (hb z).trans mem_upr.symm
    subst ea eb
    exact ext fun z => (hp z).trans mem_upr.symm
  · rintro rfl
    exact ⟨_, _, ⟨fun z => mem_upr, fun z => mem_upr⟩, fun z => mem_upr⟩

theorem PM_iff {f x y : M} : PM f x y ↔ op x y ∈ f := by simp [PM, KP_iff]

theorem FO_fn {a : M} {F : M → M} (h : F1 F) : FO (fn a F) a := by
  refine ⟨fun p hp => ?_, fun x hx => ⟨F x, PM_iff.mpr ((op_mem_fn h).mpr ⟨hx, rfl⟩),
    fun y hy => ((op_mem_fn h).mp (PM_iff.mp hy)).2⟩⟩
  obtain ⟨x, hx, e⟩ := (mem_img h.graph).mp hp
  exact ⟨x, F x, hx, KP_iff.mpr e⟩

theorem IJ_iff {a b : M} : (∃ f, IJ f a b) ↔ Le a b := by
  constructor
  · rintro ⟨f, ⟨⟨_, h1⟩, h2⟩, h3⟩
    have key (x : M) (hx : x ∈ a) : op x (ap f x) ∈ f := by
      obtain ⟨y, hy, hu⟩ := h1 x hx
      have : ap f x = y := the_eq (PM_iff.mp hy) fun y' h' => hu y' (PM_iff.mpr h')
      exact this ▸ PM_iff.mp hy
    exact ⟨f, fun x hx => h2 x _ ⟨hx, PM_iff.mpr (key x hx)⟩, fun x hx y hy e =>
      h3 x y _ ⟨⟨⟨hx, hy⟩, PM_iff.mpr (key x hx)⟩, PM_iff.mpr (e ▸ key y hy)⟩⟩
  · rintro ⟨f, h1, h2⟩
    have hf := f1_ap f
    refine ⟨fn a (ap f), ⟨FO_fn hf, ?_⟩, ?_⟩
    · rintro x y ⟨hx, h⟩
      rw [((op_mem_fn hf).mp (PM_iff.mp h)).2]
      exact h1 x hx
    · rintro x x' y ⟨⟨⟨hx, hx'⟩, h⟩, h'⟩
      exact h2 x hx x' hx' (((op_mem_fn hf).mp (PM_iff.mp h)).2.symm.trans
        ((op_mem_fn hf).mp (PM_iff.mp h')).2)

/-! ### Ordinals -/

theorem irrefl (x : M) : ¬ x ∈ x := by
  obtain ⟨y, hy, h⟩ := found (mem_upr.mpr (.inl rfl) : x ∈ upr x x)
  have : y = x := (mem_upr.mp hy).elim id id
  subst this
  exact fun hx => h y hx (mem_upr.mpr (.inl rfl))

def Ord (a : M) : Prop :=
  (∀ x, x ∈ a → ∀ y, y ∈ x → y ∈ a) ∧ ∀ x, x ∈ a → ∀ y, y ∈ x → ∀ z, z ∈ y → z ∈ x

theorem dfn_Ord {s : Γ → M} (hs : DF s) : Dfn (M := M) (fun v => Ord (s v)) := by
  unfold OMA.Mo401912H2.Ord; repeat' with_reducible (first
      | exact DF.v0 | exact DF.v1 | exact DF.v2 | exact DF.wk1 (by assumption)
      | exact DF.wk2 (by assumption) | apply Dfn.and | apply Dfn.mem | apply Dfn.imp
      | apply Dfn.all)

theorem Ord.mem {a x : M} (h : Ord a) (hx : x ∈ a) : Ord x :=
  ⟨h.2 x hx, fun y hy => h.2 y (h.1 x hx y hy)⟩

theorem ord_ind {P : M → Prop} (hP : D1 P)
    (h : ∀ a, Ord a → (∀ x, x ∈ a → P x) → P a) : ∀ a, Ord a → P a := by
  intro a ha
  refine h a ha fun x hx => ?_
  by_contra hn
  obtain ⟨s, hs⟩ := ex_sep (P := fun x => ¬ P x) hP.not a
  obtain ⟨m, hm, hmin⟩ := found ((hs x).mpr ⟨hx, hn⟩)
  have hma := ((hs m).mp hm).1
  refine ((hs m).mp hm).2 (h m (ha.mem hma) fun y hy => ?_)
  by_contra hy'
  exact hmin y hy ((hs y).mpr ⟨ha.1 m hma y hy, hy'⟩)

theorem Ord.tri {a b : M} (ha : Ord a) (hb : Ord b) : a ∈ b ∨ a = b ∨ b ∈ a := by
  refine ord_ind (P := fun a => ∀ b, Ord b → a ∈ b ∨ a = b ∨ b ∈ a) (by unfold D1; repeat' with_reducible (first
      | apply dfn_Ord | exact DF.v0 | exact DF.v1 | apply Dfn.or | apply Dfn.mem | apply Dfn.eq
      | apply Dfn.imp | apply Dfn.all))
    ?_ a ha b hb
  clear ha hb a b
  intro a ha iha
  refine ord_ind (P := fun b => a ∈ b ∨ a = b ∨ b ∈ a) (by unfold D1; repeat' with_reducible (first
      | exact DF.const _ | exact DF.v0 | apply Dfn.or | apply Dfn.mem | apply Dfn.eq)) ?_
  intro b hb ihb
  by_contra hn
  push Not at hn
  refine hn.2.1 (ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · rcases iha x hx b hb with h | h | h
    · exact h
    · exact absurd (h ▸ hx) hn.2.2
    · exact absurd (ha.1 x hx b h) hn.2.2
  · rcases ihb x hx with h | h | h
    · exact absurd (hb.1 x hx a h) hn.1
    · exact absurd (h ▸ hx) hn.1
    · exact h

theorem ord_least {P : M → Prop} (hP : D1 P) {a : M} (ha : Ord a) (h : P a) :
    ∃ b, Ord b ∧ P b ∧ ∀ c, Ord c → P c → b = c ∨ b ∈ c := by
  by_contra hn
  refine ord_ind (P := fun a => ¬ P a) hP.not ?_ a ha h
  intro b hb hlt hPb
  refine hn ⟨b, hb, hPb, fun c hc hPc => ?_⟩
  rcases hb.tri hc with h | h | h
  · exact .inr h
  · exact .inl h
  · exact absurd hPc (hlt c h)

theorem ord_antisymm {a b : M} (ha : Ord a) (h : a = b ∨ a ∈ b) (h' : b = a ∨ b ∈ a) : a = b := by
  rcases h with h | h
  · exact h
  rcases h' with h' | h'
  · exact h'.symm
  · exact absurd (ha.1 b h' a h) (irrefl a)

end Sets

/-! ## Hartogs numbers and recursion along ordinals -/

section Hartogs

variable {M : Type} [LSet.Structure M] [Nonempty M] [M ⊨ ZF]
variable {Γ : Type} [Ctx M Γ]

theorem img_lt {a T f x y : M} (h : Inj f a T) (ha : Ord a) (hx : x ∈ a) (hy : y ∈ a)
    (hs : ∀ z, z ∈ img x (ap f) → z ∈ img y (ap f)) : ¬ y ∈ x := by
  intro hyx
  obtain ⟨z, hz, e⟩ := (mem_img (f1_ap f)).mp (hs _ ((mem_img (f1_ap f)).mpr ⟨y, hyx, rfl⟩))
  exact irrefl y (h.2 y hy z (ha.1 y hy z hz) e ▸ hz)

/-- An ordinal is determined by the images of its initial segments under an injection. -/
theorem code_uniq {a a' T T' f f' : M} (h : Inj f a T) (h' : Inj f' a' T') (ha : Ord a)
    (ha' : Ord a') (e : img a (fun x => img x (ap f)) = img a' (fun x => img x (ap f'))) :
    ¬ a' ∈ a := by
  intro hlt
  have hF (f : M) : F1 (fun x => img x (ap f)) := by unfold F1; repeat' with_reducible (first
      | apply df_img | apply df_ap | exact DF.const _ | exact DF.v0)
  let P (x y : M) : Prop := y ∈ a' ∧ img x (ap f) = img y (ap f')
  let H (x : M) : M := the (P x)
  have hH : F1 H := by unfold F1; simp only [H, P]; repeat' with_reducible (first
      | apply df_the | apply df_img | apply df_ap | exact DF.const _ | exact DF.v0 | exact DF.v1
      | apply Dfn.and | apply Dfn.mem | apply Dfn.eq)
  have hHs (x : M) (hx : x ∈ a) : P x (H x) := by
    have : img x (ap f) ∈ img a' (fun x => img x (ap f')) := e ▸ (mem_img (hF f)).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (mem_img (hF f')).mp this
    have hu (y' : M) (hy' : P x y') : y' = y := by
      have e' : img y (ap f') = img y' (ap f') := hxy.symm.trans hy'.2
      rcases (ha'.mem hy).tri (ha'.mem hy'.1) with h1 | h1 | h1
      · exact absurd h1 (img_lt h' ha' hy'.1 hy fun z hz => e' ▸ hz)
      · exact h1.symm
      · exact absurd h1 (img_lt h' ha' hy hy'.1 fun z hz => e' ▸ hz)
    have : H x = y := the_eq (P := P x) ⟨hy, hxy⟩ hu
    exact this ▸ ⟨hy, hxy⟩
  have mono (x y : M) (hy : y ∈ a) (hxy : x ∈ y) : H x ∈ H y := by
    have hx := ha.1 y hy x hxy
    have hsub := img_sub (f1_ap f) ((ha.mem hy).1 x hxy)
    rcases (ha'.mem (hHs x hx).1).tri (ha'.mem (hHs y hy).1) with h1 | h1 | h1
    · exact h1
    · have e1 : img y (ap f) = img x (ap f) := by rw [(hHs y hy).2, (hHs x hx).2, h1]
      exact absurd hxy (img_lt h ha hy hx fun z hz => e1 ▸ hz)
    · have h2 := img_sub (f1_ap f') ((ha'.mem (hHs x hx).1).1 _ h1)
      rw [← (hHs y hy).2, ← (hHs x hx).2] at h2
      exact absurd hxy (img_lt h ha hy hx h2)
  have key : ∀ x, Ord x → x ∈ a → ¬ H x ∈ x := by
    refine ord_ind (P := fun x => x ∈ a → ¬ H x ∈ x) (by unfold D1; repeat' (first | refine hH.app ?_ | with_reducible first
        | exact DF.const _ | exact DF.v0 | apply Dfn.not | apply Dfn.mem | apply Dfn.imp)) ?_
    intro x _ ih hx hlt'
    exact ih _ hlt' (ha.1 x hx _ hlt') (mono _ _ hx hlt')
  exact key a' ha' hlt (hHs a' hlt).1

/-- The Hartogs number of `T`: the ordinals that inject into `T`. -/
noncomputable def Hart (T : M) : M := comp fun a => Ord a ∧ Le a T

theorem df_Hart {s : Γ → M} (hs : DF s) : DF (fun v => Hart (s v)) := by
  unfold OMA.Mo401912H2.Hart; repeat' with_reducible (first
      | apply dfn_Ord | apply dfn_Le | exact DF.v0 | exact DF.wk1 (by assumption) | apply Dfn.and
      | apply df_comp)

theorem mem_Hart {T a : M} : a ∈ Hart T ↔ Ord a ∧ Le a T := by
  have hF (f : M) : F1 (fun x => img x (ap f)) := by unfold F1; repeat' with_reducible (first
      | apply df_img | apply df_ap | exact DF.const _ | exact DF.v0)
  refine mem_comp ?_ a
  obtain ⟨b, hb⟩ := ex_repl
    (R := fun C a => Ord a ∧ ∃ f, Inj f a T ∧ C = img a fun x => img x (ap f))
    (by unfold D2; repeat' with_reducible (first
        | apply dfn_Ord | apply dfn_Inj | apply df_img | apply df_ap | exact DF.const _
        | exact DF.v0 | exact DF.v1 | exact DF.v2 | apply Dfn.and | apply Dfn.ex | apply Dfn.eq)) (pow (pow T)) (by
      rintro C a a' _ ⟨ha, f, hf, e⟩ ⟨ha', f', hf', e'⟩
      rcases ha.tri ha' with h | h | h
      · exact absurd h (code_uniq hf' hf ha' ha (e'.symm.trans e))
      · exact h
      · exact absurd h (code_uniq hf hf' ha ha' (e.symm.trans e')))
  refine ⟨b, fun a => (hb a).trans ⟨fun ⟨_, _, ha, f, hf, _⟩ => ⟨ha, f, hf⟩, ?_⟩⟩
  rintro ⟨ha, f, hf⟩
  refine ⟨_, ?_, ha, f, hf, rfl⟩
  refine mem_pow.mpr fun y hy => mem_pow.mpr fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := (mem_img (hF f)).mp hy
  obtain ⟨w, hw, rfl⟩ := (mem_img (f1_ap f)).mp hz
  exact hf.1 w (ha.1 x hx w hw)

theorem ord_Hart (T : M) : Ord (Hart T) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => (mem_Hart.mp hx).1.1⟩
  obtain ⟨h1, h2⟩ := mem_Hart.mp hx
  exact mem_Hart.mpr ⟨h1.mem hy, (le_sub (h1.1 y hy)).trans h2⟩

theorem not_Hart_le (T : M) : ¬ Le (Hart T) T := fun h =>
  irrefl _ (mem_Hart.mpr ⟨ord_Hart T, h⟩)

theorem emp_mem_Hart (T : M) : emp ∈ Hart T :=
  mem_Hart.mpr ⟨⟨fun x hx => absurd hx (mem_emp x), fun x hx => absurd hx (mem_emp x)⟩,
    le_sub fun x hx => absurd hx (mem_emp x)⟩

theorem Ord.cup {a b : M} (ha : Ord a) (hb : Ord b) : Ord (cup a b) := by
  constructor
  · intro x hx y hy
    exact mem_cup.mpr ((mem_cup.mp hx).imp (fun h => ha.1 x h y hy) fun h => hb.1 x h y hy)
  · intro x hx
    exact (mem_cup.mp hx).elim (ha.2 x) (hb.2 x)

/-- Recursion: `F p x = {F p y | y ∈ θ p x}`, where `θ p x ⊆ x`. -/
theorem exists_rec {θ : M → M → M} (hθ : F2 θ) (hsub : ∀ p x, Ord x → ∀ y, y ∈ θ p x → y ∈ x) :
    ∃ F : M → M → M, F2 F ∧ ∀ p x, Ord x → F p x = img (θ p x) (F p) := by
  let G (p x g : M) : Prop := ∀ y, y ∈ x → ap g y = img (θ p y) (ap g)
  have uniq (p g g' x x' : M) (hx : Ord x) (hx' : Ord x') (h : G p x g) (h' : G p x' g') :
      ∀ y, Ord y → y ∈ x → y ∈ x' → ap g y = ap g' y := by
    refine ord_ind (P := fun y => y ∈ x → y ∈ x' → ap g y = ap g' y) (by unfold D1; repeat' with_reducible (first
        | apply df_ap | exact DF.const _ | exact DF.v0 | apply Dfn.mem | apply Dfn.eq
        | apply Dfn.imp)) ?_
    intro y hy ih h1 h2
    rw [h y h1, h' y h2]
    refine img_congr fun z hz => ?_
    have hz' := hsub p y hy z hz
    exact ih z hz' (hx.1 y h1 z hz') (hx'.1 y h2 z hz')
  let P (p x y : M) : Prop := ∃ g, G p x g ∧ y = img (θ p x) (ap g)
  let F (p x : M) : M := the (P p x)
  have hF : F2 F := by unfold F2; simp only [F, P, G]; repeat' (first | refine hθ.app ?_ ?_ | with_reducible first
      | apply df_the | apply df_ap | apply df_img | exact DF.v0 | exact DF.v1 | exact DF.v2
      | exact DF.v3 | exact DF.v4 | apply Dfn.and | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq
      | apply Dfn.imp | apply Dfn.all)
  have hG1 (p : M) : F1 (F p) := by unfold F1; repeat' (first | refine hF.app ?_ ?_ | with_reducible first
      | exact DF.const _ | exact DF.v0)
  have Feq (p x g : M) (hx : Ord x) (h : G p x g) : F p x = img (θ p x) (ap g) := by
    refine the_eq (P := P p x) ⟨g, h, rfl⟩ ?_
    rintro y ⟨g', h', rfl⟩
    refine img_congr fun z hz => ?_
    have hz' := hsub p x hx z hz
    exact uniq p g' g x x hx hx h' h z (hx.mem hz') hz' hz'
  have Fap (p x g : M) (hx : Ord x) (h : G p x g) (y : M) (hy : y ∈ x) : ap g y = F p y := by
    rw [h y hy, Feq p y g (hx.mem hy) fun z hz => h z (hx.1 y hy z hz)]
  have ex (p : M) : ∀ x, Ord x → ∃ g, G p x g := by
    refine ord_ind (P := fun x => ∃ g, G p x g) (by unfold D1; simp only [G]; repeat' (first | refine hθ.app ?_ ?_ | with_reducible first
        | apply df_ap | apply df_img | exact DF.const _ | exact DF.v0 | exact DF.v1 | exact DF.v2
        | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq | apply Dfn.imp | apply Dfn.all)) ?_
    intro x hx ih
    refine ⟨fn x (F p), fun y hy => ?_⟩
    obtain ⟨g, hg⟩ := ih y hy
    rw [ap_fn (hG1 p) hy, Feq p y g (hx.mem hy) hg]
    refine img_congr fun z hz => ?_
    have hz' := hsub p y (hx.mem hy) z hz
    rw [ap_fn (hG1 p) (hx.1 y hy z hz'), Fap p y g (hx.mem hy) hg z hz']
  refine ⟨F, hF, fun p x hx => ?_⟩
  obtain ⟨g, hg⟩ := ex p x hx
  rw [Feq p x g hx hg]
  exact img_congr fun z hz => Fap p x g hx hg z (hsub p x hx z hz)

end Hartogs

/-! ## The table of rows -/

section Table

variable {M : Type} [LSet.Structure M] [Nonempty M] [M ⊨ ZF]
variable {Γ : Type} [Ctx M Γ]

/-- The rows `i` and `j` of `S` agree. -/
def SR (S i j : M) : Prop := ∀ a, op i a ∈ S ↔ op j a ∈ S

theorem dfn_SR {r s t : Γ → M} (hr : DF r) (hs : DF s) (ht : DF t) :
    Dfn (M := M) (fun v => SR (r v) (s v) (t v)) := by
  unfold OMA.Mo401912H2.SR; repeat' with_reducible (first
      | apply df_op | exact DF.v0 | exact DF.wk1 (by assumption) | apply Dfn.iff | apply Dfn.mem
      | apply Dfn.all)

theorem SR.symm {S i j : M} (h : SR S i j) : SR S j i := fun a => (h a).symm
theorem SR.trans {S i j k : M} (h : SR S i j) (h' : SR S j k) : SR S i k :=
  fun a => (h a).trans (h' a)

/-- `k` is the first index of the row `i`. -/
def IsFst (S i k : M) : Prop := Ord k ∧ SR S k i ∧ ∀ j, Ord j → SR S j i → k = j ∨ k ∈ j

noncomputable def fst (S i : M) : M := the (IsFst S i)

theorem F2.fst : F2 (M := M) fst := by unfold F2 OMA.Mo401912H2.fst IsFst; repeat' with_reducible (first
    | apply df_the | apply dfn_Ord | apply dfn_SR | exact DF.v0 | exact DF.v1 | exact DF.v2
    | exact DF.v3 | apply Dfn.and | apply Dfn.or | apply Dfn.mem | apply Dfn.eq | apply Dfn.imp
    | apply Dfn.all)

theorem fst_eq {S i k : M} (h : IsFst S i k) : fst S i = k :=
  the_eq h fun _ h' => ord_antisymm h'.1 (h'.2.2 k h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem fst_spec {S i : M} (hi : Ord i) : IsFst S i (fst S i) := by
  obtain ⟨k, h1, h2, h3⟩ := ord_least (P := fun k => SR S k i) (by unfold D1; repeat' with_reducible (first
      | apply dfn_SR | exact DF.const _ | exact DF.v0)) hi fun _ => .rfl
  have h : IsFst S i k := ⟨h1, h2, h3⟩
  exact fst_eq h ▸ h

theorem fst_congr {S i j : M} (hi : Ord i) (h : SR S i j) : fst S i = fst S j := by
  obtain ⟨h1, h2, h3⟩ := fst_spec (S := S) hi
  exact (fst_eq ⟨h1, h2.trans h, fun k hk hkj => h3 k hk (hkj.trans h.symm)⟩).symm

theorem fst_sub {S i : M} (hi : Ord i) : ∀ y, y ∈ fst S i → y ∈ i := by
  intro y hy
  rcases (fst_spec (S := S) hi).2.2 i hi fun _ => .rfl with h | h
  · exact h ▸ hy
  · exact hi.1 _ h y hy

/-- `b S i` is the rank of the row `i` among the distinct rows of `S`. -/
theorem exists_rank : ∃ b : M → M → M, F2 b ∧
    (∀ S i j : M, Ord i → Ord j → (b S i = b S j ↔ SR S i j)) ∧
    ∀ K A S i : M, Ord K → i ∈ K → (∀ z, z ∈ S → z ∈ prod K A) → b S i ∈ Hart (pow A) := by
  obtain ⟨b, hb, hrec⟩ := exists_rec (F2.fst (M := M)) fun p x hx => fst_sub hx
  have hb1 (S : M) : F1 (b S) := by unfold F1; repeat' (first | refine hb.app ?_ ?_ | with_reducible first
      | exact DF.const _ | exact DF.v0)
  have mem_b {S i y : M} (hi : Ord i) : y ∈ b S i ↔ ∃ k, k ∈ fst S i ∧ y = b S k := by
    rw [hrec S i hi]; exact mem_img (hb1 S)
  have same {S i j : M} (hi : Ord i) (hj : Ord j) (h : SR S i j) : b S i = b S j := by
    rw [hrec S i hi, hrec S j hj, fst_congr hi h]
  have ne {S i j : M} (hi : Ord i) (hj : Ord j) (h : fst S i ∈ fst S j) : b S i ≠ b S j := by
    intro e
    have h1 := fst_spec (S := S) hi
    have : b S (fst S i) ∈ b S j := (mem_b hj).mpr ⟨_, h, rfl⟩
    rw [same h1.1 hi h1.2.1, e] at this
    exact irrefl _ this
  have iff (S i j : M) (hi : Ord i) (hj : Ord j) : b S i = b S j ↔ SR S i j := by
    refine ⟨fun e => ?_, same hi hj⟩
    have h1 := fst_spec (S := S) hi
    have h2 := fst_spec (S := S) hj
    rcases h1.1.tri h2.1 with h | h | h
    · exact absurd e (ne hi hj h)
    · exact h1.2.1.symm.trans (h ▸ h2.2.1)
    · exact absurd e.symm (ne hj hi h)
  have tr {S i : M} (hi : Ord i) : ∀ y : M, y ∈ b S i → ∀ z : M, z ∈ y → z ∈ b S i := by
    intro y hy z hz
    obtain ⟨k, hk, rfl⟩ := (mem_b hi).mp hy
    have hk' := hi.mem (fst_sub hi k hk)
    obtain ⟨l, hl, rfl⟩ := (mem_b hk').mp hz
    exact (mem_b hi).mpr ⟨l, (fst_spec (S := S) hi).1.1 k hk l (fst_sub hk' l hl), rfl⟩
  have ord {S i : M} (hi : Ord i) : Ord (b S i) := by
    refine ⟨tr hi, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (mem_b hi).mp hy
    exact tr (hi.mem (fst_sub hi k hk))
  refine ⟨b, hb, iff, fun K A S i hK hi hS => mem_Hart.mpr ⟨ord (hK.mem hi), ?_⟩⟩
  have hio := hK.mem hi
  let G (y : M) : M := comp fun a => a ∈ A ∧ ∃ k, k ∈ i ∧ b S k = y ∧ op k a ∈ S
  have hG : F1 G := by unfold F1; simp only [G]; repeat' (first | refine hb.app ?_ ?_ | with_reducible first
      | apply df_op | exact DF.const _ | exact DF.v0 | exact DF.v1 | exact DF.v2 | apply Dfn.and
      | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq | apply df_comp)
  have mG (y a : M) : a ∈ G y ↔ a ∈ A ∧ ∃ k, k ∈ i ∧ b S k = y ∧ op k a ∈ S :=
    mem_comp (ex_sep (by unfold D1; repeat' (first | refine hb.app ?_ ?_ | with_reducible first
        | apply df_op | exact DF.const _ | exact DF.v0 | exact DF.v1 | apply Dfn.and
        | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq)) A) a
  refine le_of hG (fun y _ => mem_pow.mpr fun a ha => ((mG y a).mp ha).1) ?_
  intro y hy y' hy' e
  obtain ⟨k, hk, rfl⟩ := (mem_b hio).mp hy
  obtain ⟨k', hk', rfl⟩ := (mem_b hio).mp hy'
  have hk1 := fst_sub hio k hk
  have hk1' := fst_sub hio k' hk'
  have row (k a : M) (hk : k ∈ i) : a ∈ G (b S k) ↔ op k a ∈ S := by
    rw [mG]
    constructor
    · rintro ⟨_, l, hl, e, h⟩
      exact ((iff S l k (hio.mem hl) (hio.mem hk)).mp e a).mp h
    · intro h
      exact ⟨(op_mem_prod.mp (hS _ h)).2, k, hk, rfl, h⟩
  exact (iff S k k' (hio.mem hk1) (hio.mem hk1')).mpr fun a =>
    (row k a hk1).symm.trans ((iff_of_eq (congrArg (fun s => a ∈ s) e)).trans (row k' a hk1'))

end Table

/-! ## The two exponents -/

section Main

variable {M : Type} [LSet.Structure M] [Nonempty M] [M ⊨ ZF]

/-- The second exponent: a tagged copy of `D × A` and a tagged copy of `K' × D`. -/
noncomputable def ZZ (D A K : M) : M :=
  cup (img (prod D A) fun t => op emp t) (img (prod K D) fun w => op (upr emp emp) w)

theorem tag_ne {x y : M} : op emp x ≠ op (upr emp emp) y := by
  intro h
  exact mem_emp emp ((op_inj h).1 ▸ mem_upr.mpr (.inl rfl))

theorem tag1 (c : M) : F1 (fun t : M => op c t) := by unfold F1; repeat' with_reducible (first
    | apply df_op | exact DF.const _ | exact DF.v0)

theorem mem_ZZ {D A K z : M} : z ∈ ZZ D A K ↔
    (∃ d a, d ∈ D ∧ a ∈ A ∧ z = op emp (op d a)) ∨
    ∃ k d, k ∈ K ∧ d ∈ D ∧ z = op (upr emp emp) (op k d) := by
  rw [ZZ, mem_cup, mem_img (tag1 _), mem_img (tag1 _)]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp ht
    · exact .inl ⟨x, y, hx, hy, rfl⟩
    · exact .inr ⟨x, y, hx, hy, rfl⟩
  · rintro (⟨x, y, hx, hy, rfl⟩ | ⟨x, y, hx, hy, rfl⟩)
    · exact .inl ⟨_, op_mem_prod.mpr ⟨hx, hy⟩, rfl⟩
    · exact .inr ⟨_, op_mem_prod.mpr ⟨hx, hy⟩, rfl⟩

/-- The table: a subset of `K × A` is coded by its distinct rows and the rank of each row. -/
theorem table {K K' A : M} (hK : Ord K) (hKK : ∀ x, x ∈ K → x ∈ K') :
    Le (pow (prod K A)) (pow (ZZ (Hart (pow A)) A K')) := by
  obtain ⟨b, hb, hiff, hD⟩ := exists_rank (M := M)
  let P (S z : M) : Prop := (∃ i a, i ∈ K ∧ op i a ∈ S ∧ z = op emp (op (b S i) a)) ∨
    ∃ i, i ∈ K ∧ z = op (upr emp emp) (op i (b S i))
  have hP (S : M) : D1 (P S) := by unfold D1; simp only [P]; repeat' (first | refine hb.app ?_ ?_ | with_reducible first
      | apply df_op | apply df_upr | exact DF.const _ | exact DF.v0 | exact DF.v1 | exact DF.v2
      | apply Dfn.and | apply Dfn.or | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq)
  have sub (S : M) (hS : S ∈ pow (prod K A)) (z : M) (hz : P S z) :
      z ∈ ZZ (Hart (pow A)) A K' := by
    rcases hz with ⟨i, a, hi, ha, rfl⟩ | ⟨i, hi, rfl⟩
    · exact mem_ZZ.mpr (.inl ⟨_, _, hD K A S i hK hi (mem_pow.mp hS),
        (op_mem_prod.mp (mem_pow.mp hS _ ha)).2, rfl⟩)
    · exact mem_ZZ.mpr (.inr ⟨_, _, hKK i hi, hD K A S i hK hi (mem_pow.mp hS), rfl⟩)
  have mc (S : M) (hS : S ∈ pow (prod K A)) (z : M) : z ∈ comp (P S) ↔ P S z :=
    mem_comp (ex_sub (hP S) _ (sub S hS)) z
  have key (S S' : M) (hS : S ∈ pow (prod K A)) (hS' : S' ∈ pow (prod K A))
      (e : comp (P S) = comp (P S')) (z : M) (hz : z ∈ S) : z ∈ S' := by
    obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod.mp (mem_pow.mp hS z hz)
    have h1 : P S' (op (upr emp emp) (op i (b S i))) :=
      (mc S' hS' _).mp (e ▸ (mc S hS _).mpr (.inr ⟨i, hi, rfl⟩))
    have h2 : P S' (op emp (op (b S i) a)) :=
      (mc S' hS' _).mp (e ▸ (mc S hS _).mpr (.inl ⟨i, a, hi, hz, rfl⟩))
    have e1 : b S i = b S' i := by
      rcases h1 with ⟨_, _, _, _, h⟩ | ⟨j, hj, h⟩
      · exact absurd h.symm tag_ne
      · obtain ⟨h3, h4⟩ := op_inj (op_inj h).2
        exact h4.trans (h3 ▸ rfl)
    rcases h2 with ⟨j, a', hj, h, h'⟩ | ⟨_, _, h⟩
    · obtain ⟨h3, h4⟩ := op_inj (op_inj h').2
      subst h4
      exact ((hiff S' i j (hK.mem hi) (hK.mem hj)).mp (e1.symm.trans h3) a).mpr h
    · exact absurd h tag_ne
  refine le_of (F := fun S => comp (P S)) (by unfold F1; simp only [P]; repeat' (first | refine hb.app ?_ ?_ | with_reducible first
      | apply df_op | apply df_upr | exact DF.const _ | exact DF.v0 | exact DF.v1 | exact DF.v2
      | exact DF.v3 | apply Dfn.and | apply Dfn.or | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq
      | apply df_comp)) ?_ ?_
  · exact fun S hS => mem_pow.mpr fun z hz => sub S hS z ((mc S hS z).mp hz)
  · exact fun S hS S' hS' e => ext fun z => ⟨key S S' hS hS' e z, key S' S hS' hS e.symm z⟩

/-- If `K × A` injects into the second exponent and `K` is long, then some slice of `A`
lands in the well-ordered part. -/
theorem slice {D A K K' f : M} (hK : ¬ Le K (pow (prod D A)))
    (h : Inj f (prod K A) (ZZ D A K')) :
    ∃ i, i ∈ K ∧ ∀ a, a ∈ A → ∃ k d, k ∈ K' ∧ d ∈ D ∧
      ap f (op i a) = op (upr emp emp) (op k d) := by
  by_contra hn
  push Not at hn
  let P (i t : M) : Prop := ∃ a, a ∈ A ∧ ap f (op i a) = op emp t
  have hP (i : M) : D1 (P i) := by unfold D1; simp only [P]; repeat' with_reducible (first
      | apply df_ap | apply df_op | exact DF.const _ | exact DF.v0 | exact DF.v1 | apply Dfn.and
      | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq)
  have sub (i : M) (hi : i ∈ K) (t : M) (ht : P i t) : t ∈ prod D A := by
    obtain ⟨a, ha, e⟩ := ht
    rcases mem_ZZ.mp (h.1 _ (op_mem_prod.mpr ⟨hi, ha⟩)) with ⟨d, a', hd, ha', e'⟩ | ⟨_, _, _, _, e'⟩
    · rw [(op_inj (e.symm.trans e')).2]
      exact op_mem_prod.mpr ⟨hd, ha'⟩
    · exact absurd (e.symm.trans e') tag_ne
  have mc (i : M) (hi : i ∈ K) (t : M) : t ∈ comp (P i) ↔ P i t :=
    mem_comp (ex_sub (hP i) _ (sub i hi)) t
  refine hK (le_of (F := fun i => comp (P i)) (by unfold F1; simp only [P]; repeat' with_reducible (first
      | apply df_ap | apply df_op | exact DF.const _ | exact DF.v0 | exact DF.v1 | exact DF.v2
      | apply Dfn.and | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq | apply df_comp))
    (fun i hi => mem_pow.mpr fun t ht => sub i hi t ((mc i hi t).mp ht)) ?_)
  intro i hi j hj e
  obtain ⟨a, ha, hno⟩ := hn i hi
  rcases mem_ZZ.mp (h.1 _ (op_mem_prod.mpr ⟨hi, ha⟩)) with ⟨d, a', hd, ha', e'⟩ | ⟨k, d, hk, hd, e'⟩
  · have h1 : P i (op d a') := ⟨a, ha, e'⟩
    obtain ⟨a2, ha2, e2⟩ := (mc j hj _).mp (e ▸ (mc i hi _).mpr h1)
    exact (op_inj (h.2 _ (op_mem_prod.mpr ⟨hi, ha⟩) _ (op_mem_prod.mpr ⟨hj, ha2⟩)
      (e'.trans e2.symm))).1
  · exact absurd e' (hno k d hk hd)

/-- A definable choice function for the nonempty subsets of `A`. -/
theorem choice_of_slice {A K D f i : M} (hK : Ord K) (hD : Ord D)
    (hinj : ∀ a, a ∈ A → ∀ a', a' ∈ A → ap f (op i a) = ap f (op i a') → a = a')
    (h : ∀ a, a ∈ A → ∃ k d, k ∈ K ∧ d ∈ D ∧ ap f (op i a) = op (upr emp emp) (op k d)) :
    ∃ c : M → M, F1 c ∧ ∀ s : M, (∃ x, x ∈ s) → (∀ x, x ∈ s → x ∈ A) → c s ∈ s := by
  let V (a k d : M) : Prop := ap f (op i a) = op (upr emp emp) (op k d)
  let P (s a : M) : Prop := a ∈ s ∧ ∃ k d, V a k d ∧ Ord k ∧ Ord d ∧
    ∀ a', a' ∈ s → ∀ k' d', Ord k' → Ord d' → V a' k' d' →
      (k = k' ∨ k ∈ k') ∧ (k = k' → d = d' ∨ d ∈ d')
  refine ⟨fun s => the (P s), by unfold F1; simp only [P, V]; repeat' with_reducible (first
      | apply df_the | apply df_ap | apply df_op | apply df_upr | apply dfn_Ord | exact DF.const _
      | exact DF.v0 | exact DF.v1 | exact DF.v2 | exact DF.v3 | exact DF.v4 | apply Dfn.and
      | apply Dfn.or | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq | apply Dfn.imp | apply Dfn.all), ?_⟩
  rintro s ⟨x, hx⟩ hs
  obtain ⟨k0, d0, hk0, hd0, e0⟩ := h x (hs x hx)
  obtain ⟨k, hk, ⟨a1, d1, ha1, hd1, e1⟩, hkm⟩ := ord_least
    (P := fun k => ∃ a d, a ∈ s ∧ Ord d ∧ V a k d) (by unfold D1; simp only [V]; repeat' with_reducible (first
        | apply dfn_Ord | apply df_ap | apply df_op | apply df_upr | exact DF.const _
        | exact DF.v0 | exact DF.v1 | exact DF.v2 | apply Dfn.and | apply Dfn.ex | apply Dfn.mem
        | apply Dfn.eq))
    (hK.mem hk0) ⟨x, d0, hx, hD.mem hd0, e0⟩
  obtain ⟨d, hd, ⟨a, ha, e⟩, hdm⟩ := ord_least
    (P := fun d => ∃ a, a ∈ s ∧ V a k d) (by unfold D1; simp only [V]; repeat' with_reducible (first
        | apply df_ap | apply df_op | apply df_upr | exact DF.const _ | exact DF.v0 | exact DF.v1
        | apply Dfn.and | apply Dfn.ex | apply Dfn.mem | apply Dfn.eq)) hd1 ⟨a1, ha1, e1⟩
  have hPa : P s a := by
    refine ⟨ha, k, d, e, hk, hd, fun a' ha' k' d' hk' hd' e' =>
      ⟨hkm k' hk' ⟨a', d', ha', hd', e'⟩, ?_⟩⟩
    rintro rfl
    exact hdm d' hd' ⟨a', ha', e'⟩
  have : the (P s) = a := by
    refine the_eq hPa ?_
    rintro a' ⟨ha', k', d', e', hk', hd', hm⟩
    have h1 := hm a ha k d hk hd e
    have ek : k' = k := ord_antisymm hk' h1.1 (hkm k' hk' ⟨a', d', ha', hd', e'⟩)
    subst ek
    have ed : d' = d := ord_antisymm hd' (h1.2 rfl) (hdm d' hd' ⟨a', ha', e'⟩)
    subst ed
    exact hinj a' (hs a' ha') a (hs a ha) (Eq.trans e' (Eq.symm e))
  change the (P s) ∈ s
  rw [this]
  exact ha

/-- Without choice there are incomparable sets whose power sets are strictly ordered. -/
theorem core (hac : ¬ (M ⊨ AC)) :
    ∃ m n : M, Le (pow m) (pow n) ∧ ¬ Le (pow n) (pow m) ∧ ¬ Le m n ∧ ¬ Le n m := by
  rw [r_ac] at hac
  push Not at hac
  obtain ⟨X, hne, hX⟩ := hac
  let A := U X
  let D := Hart (pow A)
  let K := Hart (pow (prod D A))
  let K' := cup K (Hart (pow (prod K A)))
  have hK : Ord K := ord_Hart _
  have hK' : Ord K' := hK.cup (ord_Hart _)
  have h2 : ¬ Le (pow (ZZ D A K')) (pow (prod K A)) := by
    intro h
    refine not_Hart_le _ (Le.trans ?_ h)
    refine le_of (F := fun k => upr (op (upr emp emp) (op k emp)) (op (upr emp emp) (op k emp)))
      (by unfold F1; repeat' with_reducible (first
          | apply df_upr | apply df_op | exact DF.const _ | exact DF.v0)) ?_ ?_
    · refine fun k hk => mem_pow.mpr fun z hz => mem_ZZ.mpr (.inr ⟨k, emp, mem_cup.mpr (.inr hk),
        emp_mem_Hart _, ?_⟩)
      exact (mem_upr.mp hz).elim id id
    · intro k _ k' _ e
      have h3 : op (upr emp emp) (op k emp) ∈
          upr (op (upr emp emp) (op k' emp)) (op (upr emp emp) (op k' emp)) :=
        e ▸ mem_upr.mpr (.inl rfl)
      exact (op_inj (op_inj ((mem_upr.mp h3).elim id id)).2).1
  refine ⟨prod K A, ZZ D A K', table hK fun x hx => mem_cup.mpr (.inl hx), h2, ?_,
    fun h => h2 (le_pow h)⟩
  rintro ⟨f, hf⟩
  obtain ⟨i, hi, hs⟩ := slice (not_Hart_le _) hf
  obtain ⟨c, hc, hcs⟩ := choice_of_slice hK' (ord_Hart _) (fun a ha a' ha' e =>
    (op_inj (hf.2 _ (op_mem_prod.mpr ⟨hi, ha⟩) _ (op_mem_prod.mpr ⟨hi, ha'⟩) e)).2) hs
  obtain ⟨s, hsX, hbad⟩ := hX (fn X c) (FO_fn hc)
  exact hbad (c s) (PM_iff.mpr ((op_mem_fn hc).mpr ⟨hsX, rfl⟩))
    (hcs s (hne s hsX) fun x hx => mem_U.mpr ⟨s, hsX, hx⟩)

end Main

end OMA.Mo401912H2

theorem OMA.part_R1_H2 : OMA.R_mo_401912_R1.H2 := by
  intro M _ _ _ hac
  obtain ⟨m, n, h1, h2, h3, h4⟩ := OMA.Mo401912H2.core hac
  refine ⟨m, n, OMA.Mo401912H2.pow m, OMA.Mo401912H2.pow n,
    (OMA.Mo401912H2.r_pow _ _).mpr fun _ => OMA.Mo401912H2.mem_pow,
    (OMA.Mo401912H2.r_pow _ _).mpr fun _ => OMA.Mo401912H2.mem_pow,
    (OMA.Mo401912H2.r_lt _ _).mpr ⟨OMA.Mo401912H2.IJ_iff.mpr h1,
      fun h => h2 (OMA.Mo401912H2.IJ_iff.mp h)⟩, ?_, ?_⟩
  · simpa only [OMA.Mo401912H2.r_ij, OMA.Mo401912H2.IJ_iff] using h3
  · simpa only [OMA.Mo401912H2.r_ij, OMA.Mo401912H2.IJ_iff] using h4

end

-- End of the accepted files. The new part follows.
/-- The main statement, by the reduction R1 and the accepted proofs of its two hypotheses. -/
theorem OMA.solution : type_of% @OMA.S_mo_401912.main :=
  OMA.R_mo_401912_R1.main OMA.part_R1_H1 OMA.part_R1_H2
