import OMAStatements.S_oeis_a344728
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Reduction oeis-a344728.R1 of statement oeis-a344728
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a344728_R1

open TypeDTilting.Cross

/-- Truncating `o` above `f + 1` preserves the Euler matrix `D f o`. -/
private lemma D_eq_of_eq_on {f : ℕ} {o₁ o₂ : ℕ → Bool}
    (heq : ∀ i : ℕ, i ≤ f + 1 → o₁ i = o₂ i) (i j : Fin (f + 2)) :
    D f o₁ i j = D f o₂ i j := by
  have hf : o₁ f = o₂ f := heq f (by omega)
  have hl : o₁ (f + 1) = o₂ (f + 1) := heq (f + 1) (by omega)
  have hiso : TypeDTilting.Axis.isolated f (f + 1) o₁ = TypeDTilting.Axis.isolated f (f + 1) o₂ := by
    simp only [TypeDTilting.Axis.isolated, hf, hl]
  have hedge : ∀ k : ℕ, k ≤ f + 1 →
      TypeDTilting.Axis.edgeSign f (f + 1) o₁ k = TypeDTilting.Axis.edgeSign f (f + 1) o₂ k := by
    intro k hk
    simp only [TypeDTilting.Axis.edgeSign, TypeDTilting.Axis.alpha]
    split_ifs with hlt
    · rw [heq k (by omega)]
    · rw [hl]
  simp only [D, TypeDTilting.Axis.entry, hiso, hedge i.val (by omega), hedge j.val (by omega)]

/-- Truncating `o` above `f + 1` preserves the Euler form `eul`. -/
private lemma eul_eq_of_eq_on {f : ℕ} {o₁ o₂ : ℕ → Bool}
    (heq : ∀ i : ℕ, i ≤ f + 1 → o₁ i = o₂ i) (x y : RootD f) :
    eul o₁ x y = eul o₂ x y := by
  simp only [eul, form, against, D_eq_of_eq_on heq]

/-- Truncating `o` above `f + 1` preserves `Nat.card (LinearIntervals (f := f) o)`. -/
private lemma card_linearIntervals_eq_of_eq_on {f : ℕ} {o₁ o₂ : ℕ → Bool}
    (heq : ∀ i : ℕ, i ≤ f + 1 → o₁ i = o₂ i) :
    Nat.card (LinearIntervals (f := f) o₁) = Nat.card (LinearIntervals (f := f) o₂) := by
  have heul : ∀ x y : RootD f, eul o₁ x y = eul o₂ x y := eul_eq_of_eq_on heq
  have hgen : ∀ M : Finset (RootD f), generated o₁ M = generated o₂ M := by
    intro M
    ext y
    simp only [generated, Set.mem_ofPred_eq, heul]
  have histilt : ∀ M : Finset (RootD f), isTilt o₁ M ↔ isTilt o₂ M := by
    intro M
    simp only [isTilt, heul]
  let eT : ActualTilt (f := f) o₁ ≃ ActualTilt (f := f) o₂ :=
    { toFun := fun M => ⟨M.val, (histilt M.val).mp M.property⟩
      invFun := fun M => ⟨M.val, (histilt M.val).mpr M.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hbelow : ∀ M N : ActualTilt (f := f) o₁,
      tiltBelow o₁ M N ↔ tiltBelow o₂ (eT M) (eT N) := by
    intro M N
    simp only [tiltBelow, hgen]; rfl
  have hlin : ∀ M N : ActualTilt (f := f) o₁,
      linearTilt o₁ M N ↔ linearTilt o₂ (eT M) (eT N) := by
    intro M N
    constructor
    · rintro ⟨hMN, htot⟩
      refine ⟨(hbelow M N).mp hMN, fun X hX Y hY => ?_⟩
      have hX' : eT.symm X ∈ tiltSegment o₁ M N := by
        rcases hX with ⟨h1, h2⟩
        exact ⟨(hbelow M (eT.symm X)).mpr (by simpa using h1),
               (hbelow (eT.symm X) N).mpr (by simpa using h2)⟩
      have hY' : eT.symm Y ∈ tiltSegment o₁ M N := by
        rcases hY with ⟨h1, h2⟩
        exact ⟨(hbelow M (eT.symm Y)).mpr (by simpa using h1),
               (hbelow (eT.symm Y) N).mpr (by simpa using h2)⟩
      rcases htot (eT.symm X) hX' (eT.symm Y) hY' with hXY | hYX
      · exact Or.inl (by simpa using (hbelow (eT.symm X) (eT.symm Y)).mp hXY)
      · exact Or.inr (by simpa using (hbelow (eT.symm Y) (eT.symm X)).mp hYX)
    · rintro ⟨hMN, htot⟩
      refine ⟨(hbelow M N).mpr hMN, fun X hX Y hY => ?_⟩
      have hX' : eT X ∈ tiltSegment o₂ (eT M) (eT N) := by
        rcases hX with ⟨h1, h2⟩
        exact ⟨(hbelow M X).mp h1, (hbelow X N).mp h2⟩
      have hY' : eT Y ∈ tiltSegment o₂ (eT M) (eT N) := by
        rcases hY with ⟨h1, h2⟩
        exact ⟨(hbelow M Y).mp h1, (hbelow Y N).mp h2⟩
      rcases htot (eT X) hX' (eT Y) hY' with hXY | hYX
      · exact Or.inl ((hbelow X Y).mpr hXY)
      · exact Or.inr ((hbelow Y X).mpr hYX)
  refine Nat.card_congr
    { toFun := fun v => ⟨(eT v.val.1, eT v.val.2), (hlin v.val.1 v.val.2).mp v.property⟩
      invFun := fun v => ⟨(eT.symm v.val.1, eT.symm v.val.2),
        (hlin (eT.symm v.val.1) (eT.symm v.val.2)).mpr (by simpa using v.property)⟩
      left_inv := fun v => by cases v; rfl
      right_inv := fun v => by cases v; rfl }

/-- Exact rational-to-natural reduction of Chapoton's formula for `n = f + 2`, `f > 0`. -/
private lemma rat_formula_of_nat_eq {f c : ℕ}
    (hnat : 2 * (2 * f + 1) * (f + 2) * (f + 3) * c =
      Nat.centralBinom (f + 1) * (f * (9 * f ^ 3 + 42 * f ^ 2 + 62 * f + 31))) :
    let n := f + 2
    (c : ℚ) = (Nat.centralBinom (n - 1) : ℚ) *
      (9 * (n : ℚ) / 4 - 51 / 8 - 5 / (16 * (n : ℚ) - 24) + 1 / (n : ℚ) + 6 / ((n : ℚ) + 1)) := by
  dsimp only
  have hsub : f + 2 - 1 = f + 1 := by omega
  rw [hsub]
  have hq : (2 * (2 * (f : ℚ) + 1) * ((f : ℚ) + 2) * ((f : ℚ) + 3)) * (c : ℚ) =
      (Nat.centralBinom (f + 1) : ℚ) *
        ((f : ℚ) * (9 * (f : ℚ) ^ 3 + 42 * (f : ℚ) ^ 2 + 62 * (f : ℚ) + 31)) := by
    exact_mod_cast hnat
  have h1 : (2 * (f : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((f : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((f : ℚ) + 3) ≠ 0 := by positivity
  have hdenom : (2 * (2 * (f : ℚ) + 1) * ((f : ℚ) + 2) * ((f : ℚ) + 3)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hdenom
  rw [hq]
  have hcast : ((f + 2 : ℕ) : ℚ) = (f : ℚ) + 2 := by push_cast; ring
  have h16 : 16 * ((f : ℚ) + 2) - 24 = 8 * (2 * (f : ℚ) + 1) := by ring
  have hadd1 : ((f : ℚ) + 2) + 1 = (f : ℚ) + 3 := by ring
  rw [hcast, h16, hadd1]
  field_simp [h1, h2, h3]
  ring

/-- Aligned-fork orientations (`o f = o (f + 1)`, so vertex `f + 1` is isolated),
with Chapoton's rational formula cleared to an exact positive-coefficient `ℕ` polynomial identity. -/
def H1 : Prop :=
  ∀ (f : ℕ), 0 < f → ∀ o : ℕ → Bool, o f = o (f + 1) →
    (∀ i : ℕ, f + 1 < i → o i = false) →
    2 * (2 * f + 1) * (f + 2) * (f + 3) * Nat.card (LinearIntervals (f := f) o) =
      Nat.centralBinom (f + 1) * (f * (9 * f ^ 3 + 42 * f ^ 2 + 62 * f + 31))

/-- Opposed-fork orientations (`o f ≠ o (f + 1)`, so vertex `f` is isolated),
with Chapoton's rational formula cleared to an exact positive-coefficient `ℕ` polynomial identity. -/
def H2 : Prop :=
  ∀ (f : ℕ), 0 < f → ∀ o : ℕ → Bool, o f ≠ o (f + 1) →
    (∀ i : ℕ, f + 1 < i → o i = false) →
    2 * (2 * f + 1) * (f + 2) * (f + 3) * Nat.card (LinearIntervals (f := f) o) =
      Nat.centralBinom (f + 1) * (f * (9 * f ^ 3 + 42 * f ^ 2 + 62 * f + 31))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344728.main := by
  intro h1 h2 f hf o
  let o' : ℕ → Bool := fun i => if i ≤ f + 1 then o i else false
  have heq_on : ∀ i : ℕ, i ≤ f + 1 → o i = o' i := by
    intro i hi
    simp only [o', if_pos hi]
  have hzero : ∀ i : ℕ, f + 1 < i → o' i = false := by
    intro i hi
    simp only [o', if_neg (Nat.not_le.mpr hi)]
  have hcard : Nat.card (LinearIntervals (f := f) o) = Nat.card (LinearIntervals (f := f) o') :=
    card_linearIntervals_eq_of_eq_on heq_on
  rw [hcard]
  apply rat_formula_of_nat_eq
  by_cases hfork : o' f = o' (f + 1)
  · exact h1 f hf o' hfork hzero
  · exact h2 f hf o' hfork hzero

end OMA.R_oeis_a344728_R1
