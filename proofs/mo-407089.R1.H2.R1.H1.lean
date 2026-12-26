import OMAReductions.R_mo_407089_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. If some subfamily has too few neighbors, replacing
those neighbors enlarges the maximum zero-free set. Apply finite Hall.
-/

open Finset
open scoped Classical

namespace OMA.ZeroExchange

lemma expansion {k : ℕ} {V : Type} (c : Sym2 V → Fin (k+1)) (U S : Finset V)
    (inside : S ⊆ U) (good : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0)
    (largest : ∀ A ⊆ U, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0) → A.card ≤ S.card)
    (T : Finset V) (sub : T ⊆ U) (apart : Disjoint T S)
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) ≠ 0) (W : Finset T) :
    W.card ≤ (W.biUnion (fun v => S.filter (fun u => c s(v.val,u) = 0))).card := by
  let N := W.biUnion (fun v => S.filter (fun u => c s(v.val,u) = 0))
  let A := W.image (fun v => v.val)
  have old : N ⊆ S := by
    intro x hx
    obtain ⟨v, _, hit⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hit).1
  have new : A ⊆ T := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact w.property
  have cross (v) (hv : v ∈ A) (u) (hu : u ∈ S \ N) : c s(v,u) ≠ 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    intro eq
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr
      ⟨(mem_sdiff.mp hu).1, eq⟩⟩)
  have fits : A ∪ (S \ N) ⊆ U :=
    union_subset (Subset.trans new sub) (Subset.trans sdiff_subset inside)
  have compare : (A ∪ (S \ N)).card ≤ S.card := by
    apply largest _ fits
    intro v hv u hu ne
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hu with hu | hu
    · exact free v (new hv) u (new hu) ne
    · exact cross v hv u hu
    · rw [Sym2.eq_swap]
      exact cross u hu v hv
    · exact good v (mem_sdiff.mp hv).1 u (mem_sdiff.mp hu).1 ne
  have disjoint : Disjoint A (S \ N) := apart.mono new sdiff_subset
  have exactSize : A.card = W.card :=
    card_image_of_injective _ (fun _ _ h => Subtype.ext h)
  rw [card_union_of_disjoint disjoint, exactSize] at compare
  have count := card_sdiff_add_card_eq_card old
  change W.card ≤ N.card
  omega

/-- After any a₀−2 zero-free layers have been removed, the remaining
vertices outnumber all the available slots if color i is allowed aᵢ−2
slots. No maximality assumption on the layers is needed here. -/
lemma remaining_large {k : ℕ} {V : Type} (a : Fin (k+2) → ℕ) (ha : ∀ i, 2 ≤ a i)
    (c : Sym2 V → Fin (k+2))
    (extn : ∀ g : V → Fin (k+2), ∃ (i : Fin (k+2)) (T : Finset V),
      T.card = a i-1 ∧ (∀ x ∈ T, g x = i) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i)
    (B : Fin (a 0-2) → Finset V)
    (free : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, x ≠ y → c s(x,y) ≠ 0)
    (R : Finset V) (cover : ∀ v, (∀ j, v ∉ B j) → v ∈ R) :
    (∑ j : Fin (k+1), (a j.succ - 2)) < R.card := by
  by_contra! small
  let Slots := Σ j : Fin (k+1), Fin (a j.succ - 2)
  have enough : Fintype.card R ≤ Fintype.card Slots := by
    simpa only [Slots, Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] using small
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  let f := fun v => if h : v ∈ R then (e ⟨v,h⟩).1.succ else (0 : Fin (k+1)).succ
  have nz (v : V) : f v ≠ 0 := by
    unfold f
    split <;> exact Fin.succ_ne_zero _
  obtain ⟨i, _, T, sz, _, out, same⟩ :=
    OMA.R_mo_407089_R1_H2_R1.force a (ha 0) c extn B free f nz
  have mem (x : T) : x.val ∈ R :=
    cover x.val (fun j => disjoint_left.mp (out j) x.property)
  let slot := fun x : T => e ⟨x.val,mem x⟩
  have color (x : T) : (slot x).1.succ = i := by
    have h := same _ x.property
    unfold f at h
    rw [dif_pos (mem x)] at h
    exact h
  have fits (x : T) : (slot x).2.val < a i - 2 := by
    exact lt_of_lt_of_eq (slot x).2.isLt (congrArg (fun j => a j - 2) (color x))
  have eqSlot (x y : Slots) (h : x.1.succ = y.1.succ) (eq : x.2.val = y.2.val) :
      x = y := by
    rcases x with ⟨j,s⟩
    rcases y with ⟨l,t⟩
    have e' : j = l := Fin.succ_injective _ h
    subst l
    exact congrArg (fun z : Fin (a j.succ-2) => (⟨j,z⟩ : Slots)) (Fin.ext eq)
  let g := fun x : T => (⟨(slot x).2.val, fits x⟩ : Fin (a i-2))
  have inj : Function.Injective g := by
    intro x y eq
    have h := eqSlot (slot x) (slot y) ((color x).trans (color y).symm)
      (congrArg Fin.val eq)
    exact Subtype.ext (congrArg (fun z : R => z.val) (e.injective h))
  have h := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe, Fintype.card_fin] at h
  have := ha i
  omega

end OMA.ZeroExchange

theorem OMA.solution : OMA.R_mo_407089_R1_H2_R1.H1 := by
  intro k V c U S
  dsimp only
  intro inside good largest T sub apart free
  let N := fun v : T => S.filter (fun u => c s(v.val,u) = 0)
  obtain ⟨f, inj, hits⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp
    (OMA.ZeroExchange.expansion c U S inside good largest T sub apart free)
  exact ⟨f, inj, fun v => mem_filter.mp (hits v)⟩
