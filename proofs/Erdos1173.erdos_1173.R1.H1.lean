import OMAReductions.R_Erdos1173_erdos_1173_R1

/-
# Proof of `Erdos1173.erdos_1173.R1.H1`

Proves the regular small-image case of Hajnal's set mapping theorem on `ω_{ω+1}`:
if `f : (ω_{ω+1}).ToType → Set (ω_{ω+1}).ToType` has `#{α | #(f α) < ℵ_ω} = ℵ_{ω+1}`,
then there exists an `f`-free set `Y` of cardinality `ℵ_{ω+1}`.

Proof outline, with `κ = ℵ_{ω+1}` (a regular cardinal) and `S = {α | #(f α) < ℵ_ω}`, `#S = κ`:
1. By transfinite recursion (`WellFounded.fix`) on `ξ : (ω_{ω+1}).ToType`, pick `y ξ ∈ S`
   outside `⋃_{η<ξ} insert (y η) (f (y η))`. By regularity of `κ` this union has size `< κ`
   (`#(Iio ξ) < κ` and every piece has size `< κ`), so such a point exists. Hence `y` is
   injective and `y ξ ∉ f (y η)` for all `η < ξ`.
2. By a second recursion on `ξ`, greedily color `y ξ` with colors from `(ℵ_ω).out` so that
   `c η ≠ c ξ` whenever `η < ξ` and `y η ∈ f (y ξ)`: as `y` is injective, at most
   `#(f (y ξ)) < ℵ_ω` colors are forbidden.
3. Every color class `y '' (c ⁻¹' {γ})` is `f`-free, and since `ℵ_ω < κ = cof κ`, the infinite
   pigeonhole principle gives a color class of cardinality `κ`.
-/

namespace OMA.P_Erdos1173_erdos_1173_R1_H1

open Cardinal Ordinal Set
open scoped Cardinal Ordinal

private abbrev T := (ω_ (ω + 1 : Ordinal.{0})).ToType

theorem main : OMA.R_Erdos1173_erdos_1173_R1.H1 := by
  intro f hS
  have R := isRegular_aleph_add_one (ω : Ordinal.{0})
  let S := {α : T | #(f α) < ℵ_ ω}
  -- Step 1: an injective sequence in `S` with no forward edges
  have hy : ∀ (ξ : T) (rec : ∀ η < ξ, S), ∃ z : S, ∀ η h, z.1 ∉ insert (rec η h).1 (f (rec η h)) := by
    intro ξ rec
    have : #(⋃ η : Iio ξ, insert (rec η η.2).1 (f (rec η η.2))) < ℵ_ (ω + 1) :=
      (card_iUnion_lt_iff_forall_of_isRegular R (by simpa using mk_Iio_lt ξ)).2 fun η =>
        mk_insert_le.trans_lt (add_one_lt_of_lt R.1 ((rec η η.2).2.trans (by simp)))
    obtain ⟨z, hz, hz'⟩ := not_subset.1 fun h => ((mk_le_mk_of_subset h).trans_lt this).ne hS
    exact ⟨⟨z, hz⟩, fun η h h' => hz' (mem_iUnion_of_mem ⟨η, h⟩ h')⟩
  let y := wellFounded_lt.fix fun ξ rec => Classical.choose (hy ξ rec)
  have hy' : ∀ η ξ, η < ξ → (y ξ).1 ∉ insert (y η).1 (f (y η)) := fun η ξ h => by
    rw [show y ξ = _ from wellFounded_lt.fix_eq _ ξ]
    exact Classical.choose_spec (hy ξ _) η h
  have hinj : Function.Injective fun ξ => (y ξ).1 :=
    .of_lt_imp_ne fun η ξ h e => hy' η ξ h (Or.inl e.symm)
  -- Step 2: greedy coloring with `ℵ_ω` colors to remove backward edges
  have hc : ∀ ξ (rec : ∀ η < ξ, (ℵ_ ω).out),
      ∃ γ, ∀ η : {η // η < ξ ∧ (y η).1 ∈ f (y ξ)}, rec η η.2.1 ≠ γ := by
    intro ξ rec
    by_contra! H
    exact (mk_le_of_surjective H).not_gt (((mk_le_mk_of_subset (inter_subset_right (s := Iio ξ))).trans
      (mk_preimage_of_injective _ _ hinj)).trans_lt ((y ξ).2.trans_eq (mk_out _).symm))
  let c := wellFounded_lt.fix fun ξ rec => Classical.choose (hc ξ rec)
  have hc' : ∀ η ξ, η < ξ → (y η).1 ∈ f (y ξ) → c η ≠ c ξ := fun η ξ h h' => by
    rw [show c ξ = _ from wellFounded_lt.fix_eq _ ξ]
    exact Classical.choose_spec (hc ξ fun η _ => c η) ⟨η, h, h'⟩
  -- Step 3: a color class of cardinality `ℵ_{ω+1}`
  obtain ⟨γ, hγ⟩ := infinite_pigeonhole c (by simp) (by simp)
  refine ⟨(fun ξ => (y ξ).1) '' (c ⁻¹' {γ}), ?_, by simp [mk_image_eq hinj, hγ]⟩
  rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ hne h'
  rcases lt_trichotomy ξ η with h | rfl | h
  exacts [hy' ξ η h (Or.inr h'), hne rfl, hc' η ξ h h' (hη.trans hξ.symm)]

end OMA.P_Erdos1173_erdos_1173_R1_H1

theorem OMA.solution : OMA.R_Erdos1173_erdos_1173_R1.H1 :=
  OMA.P_Erdos1173_erdos_1173_R1_H1.main
