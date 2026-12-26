import OMAReductions.R_mo_506354_R2

-- Reduction mo-506354.R2.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_mo_506354_R2_H2_R1

open Set OMA.S_mo_506354

/-- Point-countable families of finite rows admit an uncountable matching.
This is purely combinatorial: take a maximal disjoint family and count
the rows meeting its union if the family were countable. -/
def H1 : Prop :=
  ∀ (X : Type) (n : ℕ) (T : Set (Fin n → X)), ¬ T.Countable →
    (∀ i x, {f ∈ T | f i = x}.Countable) →
    ∃ U ⊆ T, ¬ U.Countable ∧
      ∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j

/-- The geometric selection problem only for rows with mutually disjoint
ranges. No shared pairs, even in different columns, need to be considered. -/
def H2 : Prop := MartinsAxiomAlephOne → ∀ A B : Set Plane,
    IsAlephOneDense A → IsAlephOneDense B →
    ∃ R ⊆ A ×ˢ B, (∀ x ∈ A, Dense {y | (x,y) ∈ R}) ∧
      (∀ y ∈ B, Dense {x | (x,y) ∈ R}) ∧
      ∀ (n : ℕ) (U : Set (Fin n → Plane × Plane)), ¬ U.Countable →
        (∀ f ∈ U, ∀ i, f i ∈ R) →
        (∀ f ∈ U, ∀ i j, i ≠ j → ((f i).2 ≠ (f j).2 ∧
          ∀ k, 2 * |(f i).2 k - (f j).2 k| < dist (f i).1 (f j).1)) →
        (∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j) →
        ∃ f ∈ U, ∃ g ∈ U, f ≠ g ∧ ∀ i, (f i).2 ≠ (g i).2 ∧
          ∀ j, 2 * |(f i).2 j - (g i).2 j| < dist (f i).1 (g i).1

/-- Deleting one fixed column preserves the obstruction on each fiber. -/
lemma lift_rows (thin : H1) {X : Type} (R : Set X) (V : X → X → Prop)
    (pair : ∀ (n : ℕ) (U : Set (Fin n → X)), ¬ U.Countable →
      (∀ f ∈ U, ∀ i, f i ∈ R) →
      (∀ f ∈ U, ∀ i j, i ≠ j → V (f i) (f j)) →
      (∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j) →
      ∃ f ∈ U, ∃ g ∈ U, f ≠ g ∧ ∀ i, V (f i) (g i))
    (n : ℕ) (T : Set (Fin n → X))
    (mem : ∀ f ∈ T, ∀ i, f i ∈ R)
    (good : ∀ f ∈ T, ∀ i j, i ≠ j → V (f i) (f j))
    (bad : ∀ f ∈ T, ∀ g ∈ T, (∀ i, f i = g i ∨ V (f i) (g i)) → f = g) :
    T.Countable := by
  induction n with
  | zero => exact Set.to_countable T
  | succ n ih =>
    have fibers (i : Fin (n+1)) (x : X) : {f ∈ T | f i = x}.Countable := by
      let F := {f ∈ T | f i = x}
      let del : (Fin (n+1) → X) → Fin n → X := fun f j => f (i.succAbove j)
      have inj : InjOn del F := by
        intro f hf g hg he
        funext j
        exact Fin.succAboveCases i (hf.2.trans hg.2.symm) (fun k => congrFun he k) j
      apply MapsTo.countable_of_injOn (mapsTo_image del F) inj
      apply ih
      · rintro _ ⟨f, hf, rfl⟩ j
        exact mem f hf.1 _
      · rintro _ ⟨f, hf, rfl⟩ j k hjk
        exact good f hf.1 _ _ (fun e => hjk (Fin.succAbove_right_inj.mp e))
      · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ diag
        apply congrArg del
        apply bad f hf.1 g hg.1
        intro j
        exact Fin.succAboveCases i (Or.inl (hf.2.trans hg.2.symm)) (fun k => diag k) j
    by_contra hu
    obtain ⟨U, sub, hU, sep⟩ := thin X (n+1) T hu fibers
    obtain ⟨f, hf, g, hg, ne, compat⟩ := pair (n+1) U hU
      (fun r hr => mem r (sub hr)) (fun r hr => good r (sub hr)) sep
    exact ne (bad f (sub hf) g (sub hg) (fun j => Or.inr (compat j)))

theorem main : H1 → H2 → OMA.R_mo_506354_R2.H2 := by
  intro thin geom ma A B ha hb
  obtain ⟨R, sub, rows, cols, pair⟩ := geom ma A B ha hb
  exact ⟨R, sub, rows, cols, lift_rows thin R (fun p q => p.2 ≠ q.2 ∧
    ∀ j, 2 * |p.2 j - q.2 j| < dist p.1 q.1) pair⟩

end OMA.R_mo_506354_R2_H2_R1
