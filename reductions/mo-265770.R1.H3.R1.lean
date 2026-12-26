import OMAReductions.R_mo_265770_R1
import Mathlib

/-!
# Combinatorial sub-reduction of Whitehead asphericity (`mo-265770.R1.H3`)

Following Bartholdi, Ionin, Kuzminskiy, and Mikhailov (arXiv:2612.22493), we decompose
`OMA.R_mo_265770_R1.H3` into two self-contained hypotheses:

- `H1`: Non-injectivity of `relationMap S` yields a nontrivial identity among relations
  (a finite product of conjugates of elements of `S` equal to `1` in `FreeGroup ℕ` whose
  formal sum in `FreeAbelianGroup (PresentedGroup S × S)` is nonzero).
- `H2`: Given balanced subpresentation triviality and a nontrivial identity among relations
  for finite `S ⊆ R` (with `Subgroup.normalClosure R = ⊤` and `ℤ`-linearly independent
  relator abelianizations), the minimal combinatorial counterexample construction yields a
  nested cut-vertex-free turn-graph chain with Euler-characteristic surplus `nE < nV + nF`,
  interior-dart lower bounds `2 * F_lvl d ≤ |I_d|`, and marked-dart lower bounds `d + 1 ≤ #marked(u)`.
- Inside `main`, we unconditionally derive `False` from `H1`, `H2`, and simultaneous `st`-ordering
  via the dart-counting inequality `2 * nF ≤ #marked ≤ 2 * nE - 2 * nV`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_265770_R1_H3_R1

open scoped Classical
open FreeGroup FreeAbelianGroup PresentedGroup Subgroup Function Finset Fintype

/-- Pillar 1: Non-injectivity of `relationMap S` gives a nontrivial identity among relations. -/
def H1 : Prop :=
  ∀ (S : Set (FreeGroup ℕ)),
    ¬ Injective (OMA.S_mo_265770.relationMap S) →
    ∃ L : List (FreeGroup ℕ × S × Bool),
      (L.map fun t => t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹).prod = 1 ∧
      (L.map fun t => (if t.2.2 then (1 : ℤ) else -1) •
        FreeAbelianGroup.of (PresentedGroup.mk S t.1, t.2.1)).sum ≠ 0

/-- Pillar 2: Balanced subpresentation triviality and a nontrivial identity among relations
produce a minimal dart-counting system with nested cut-vertex-free turn graphs. -/
def H2 : Prop :=
  (∀ (R : Set (FreeGroup ℕ)), normalClosure R = ⊤ →
    Injective (FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
    ∀ (F : Finset (FreeGroup ℕ)) (E : Finset ℕ), (F : Set _) ⊆ R → F.card = E.card →
    ∀ (r : F → FreeGroup E), (∀ x, FreeGroup.map Subtype.val (r x) = x.1) → Subsingleton (PresentedGroup (Set.range r))) →
  ∀ (R : Set (FreeGroup ℕ)), normalClosure R = ⊤ →
    Injective (FreeAbelianGroup.lift fun r : R => (FreeGroup.lift (fun x : ℕ => Multiplicative.ofAdd (FreeAbelianGroup.of x)) r.1).toAdd) →
    ∀ (S : Finset (FreeGroup ℕ)), (S : Set _) ⊆ R →
    ∀ L : List (FreeGroup ℕ × ↥(S : Set (FreeGroup ℕ)) × Bool),
      (L.map fun t => t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹).prod = 1 →
      (L.map fun t => (if t.2.2 then (1 : ℤ) else -1) • FreeAbelianGroup.of (PresentedGroup.mk (S : Set (FreeGroup ℕ)) t.1, t.2.1)).sum ≠ 0 →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (nV nE nF D : ℕ) (G : Fin D → SimpleGraph V) (F_lvl : Fin D → ℕ)
        (dVert : Fin nE × Bool → Fin nV) (dLab : Fin nE × Bool → V) (partner : Fin nE × Bool → Fin nE × Bool → Prop),
        nE < nV + nF ∧ (∑ d, F_lvl d = nF) ∧ (∀ i j, i ≤ j → G j ≤ G i) ∧
        (∀ d u v w, (G d).Reachable u v → (G d).Reachable u w → ∀ (huv : v ≠ u) (huw : w ≠ u), ((G d).induce {x | x ≠ u}).Reachable ⟨v, huv⟩ ⟨w, huw⟩) ∧
        (∀ v, ∃ x₁ x₂, dVert x₁ = v ∧ dVert x₂ = v ∧ dLab x₁ ≠ dLab x₂) ∧
        (∀ x y, partner x y → dVert x = dVert y) ∧
        (∀ (ord : V ≃ Fin (card V)) d,
          2 * F_lvl d ≤ (univ.filter fun u => (∃ v, (G d).Reachable u v ∧ ord v < ord u) ∧ (∃ v, (G d).Reachable u v ∧ ord u < ord v)).card ∧
          ∀ u, (∃ v, (G d).Adj u v ∧ ord v < ord u) → (∃ v, (G d).Adj u v ∧ ord u < ord v) →
            d.1 + 1 ≤ (univ.filter fun x => dLab x = u ∧ (∃ y, partner x y ∧ ord (dLab y) < ord u) ∧ (∃ y, partner x y ∧ ord u < ord (dLab y))).card)

theorem main : H1 → H2 → OMA.R_mo_265770_R1.H3 := by
  intro h1 h2 hBal hST R hR_top hR_ind S hSR
  by_contra hnot
  obtain ⟨L, hprod, hsum⟩ := h1 (S : Set (FreeGroup ℕ)) hnot
  obtain ⟨V, _, _, nV, nE, nF, D, G, F_lvl, dVert, dLab, partner,
    heuler, hFsum, hmono, hnocut, htwo, hpart_v, hord_all⟩ :=
    h2 hBal R hR_top hR_ind S hSR L hprod hsum
  obtain ⟨ord, hord⟩ := hST V D G hmono hnocut
  let isMarked : Fin nE × Bool → Prop := fun x =>
    (∃ y, partner x y ∧ ord (dLab y) < ord (dLab x)) ∧
    (∃ y, partner x y ∧ ord (dLab x) < ord (dLab y))
  let markedDarts : Finset (Fin nE × Bool) := Finset.univ.filter isMarked
  let I : Fin D → Finset V := fun d =>
    Finset.univ.filter fun u : V =>
      (∃ v : V, (G d).Reachable u v ∧ ord v < ord u) ∧
      (∃ v : V, (G d).Reachable u v ∧ ord u < ord v)
  have hF_le_I : 2 * nF ≤ ∑ d : Fin D, (I d).card := by
    calc 2 * nF
        = ∑ d : Fin D, 2 * F_lvl d := by rw [← Finset.mul_sum, hFsum]
      _ ≤ ∑ d : Fin D, (I d).card := Finset.sum_le_sum fun d _ => (hord_all ord d).1
  have hI_le_marked : ∑ d : Fin D, (I d).card ≤ markedDarts.card := by
    calc ∑ d : Fin D, (I d).card
        = ∑ d : Fin D, ∑ u : V, if u ∈ I d then 1 else 0 := by
          refine Finset.sum_congr rfl fun d _ => by simp
      _ = ∑ u : V, (Finset.univ.filter fun d : Fin D => u ∈ I d).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ ≤ ∑ u : V, (markedDarts.filter fun x => dLab x = u).card := by
          refine Finset.sum_le_sum fun u _ => ?_
          let S_u := Finset.univ.filter fun d : Fin D => u ∈ I d
          by_cases hSne : S_u.Nonempty
          · let d₀ := S_u.max' hSne
            have hd₀_mem : d₀ ∈ S_u := Finset.max'_mem S_u hSne
            have huI : u ∈ I d₀ := (Finset.mem_filter.mp hd₀_mem).2
            have hS_le : S_u.card ≤ d₀.1 + 1 := by
              have hcard_img : (S_u.image Fin.val).card = S_u.card :=
                Finset.card_image_of_injective _ Fin.val_injective
              rw [← hcard_img]
              calc (S_u.image Fin.val).card
                  ≤ (Finset.range (d₀.1 + 1)).card := Finset.card_le_card fun k hk => by
                    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
                    have hle : d ≤ d₀ := Finset.le_max' S_u d hd
                    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
                _ = d₀.1 + 1 := Finset.card_range _
            have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp huI).2
            have hadj_lo := (hord d₀ u).1 hlo
            have hadj_hi := (hord d₀ u).2 hhi
            have hsp := (hord_all ord d₀).2 u hadj_lo hadj_hi
            have hfilt : (Finset.univ.filter fun x : Fin nE × Bool => dLab x = u ∧
                (∃ y, partner x y ∧ ord (dLab y) < ord u) ∧
                (∃ y, partner x y ∧ ord u < ord (dLab y))) =
                (markedDarts.filter fun x => dLab x = u) := by
              ext x
              simp only [markedDarts, isMarked, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨h1, h2⟩, rfl⟩
              · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, h2⟩
            rw [hfilt] at hsp
            exact le_trans hS_le hsp
          · have hSe : S_u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
            change S_u.card ≤ _
            rw [hSe]; simp
      _ = markedDarts.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨dLab x, hx, rfl⟩⟩
          · intro u₁ _ u₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hmarked_le : markedDarts.card + 2 * nV ≤ 2 * nE := by
    have hall_card : (Finset.univ : Finset (Fin nE × Bool)).card = 2 * nE := by
      simp [mul_comm]
    have hpart_all : ∑ v : Fin nV, (Finset.univ.filter fun x : Fin nE × Bool => dVert x = v).card = 2 * nE := by
      rw [← hall_card, ← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun _ => trivial, fun _ => ⟨dVert x, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart_marked : ∑ v : Fin nV, (markedDarts.filter fun x => dVert x = v).card = markedDarts.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨dVert x, hx, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hpart_marked, ← hpart_all]
    have h2v : 2 * nV = ∑ _v : Fin nV, 2 := by simp [mul_comm]
    rw [h2v, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    let Dv := Finset.univ.filter fun x : Fin nE × Bool => dVert x = v
    obtain ⟨x₁, x₂, hx₁, hx₂, hxne⟩ := htwo v
    have hx₁m : x₁ ∈ Dv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂m : x₂ ∈ Dv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩
    have hDv_ne : Dv.Nonempty := ⟨x₁, hx₁m⟩
    let ordOf : Fin nE × Bool → ℕ := fun x => (ord (dLab x)).1
    obtain ⟨dMin, hdMin, hMin⟩ := Finset.exists_min_image Dv ordOf hDv_ne
    obtain ⟨dMax, hdMax, hMax⟩ := Finset.exists_max_image Dv ordOf hDv_ne
    have hMin_ne_Max : dMin ≠ dMax := by
      intro heq
      have h1 : ordOf x₁ = ordOf x₂ := by
        have a1 := hMin x₁ hx₁m; have a2 := hMax x₁ hx₁m
        have b1 := hMin x₂ hx₂m; have b2 := hMax x₂ hx₂m
        rw [heq] at a1 b1
        omega
      exact hxne (ord.injective (Fin.ext h1))
    have hMin_unmarked : ¬ isMarked dMin := by
      rintro ⟨⟨p, hp, hlt⟩, _⟩
      have hp_Dv : p ∈ Dv := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hpart_v dMin p hp).symm.trans (Finset.mem_filter.mp hdMin).2⟩
      exact absurd hlt (not_lt.mpr (hMin p hp_Dv))
    have hMax_unmarked : ¬ isMarked dMax := by
      rintro ⟨_, ⟨p, hp, hlt⟩⟩
      have hp_Dv : p ∈ Dv := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hpart_v dMax p hp).symm.trans (Finset.mem_filter.mp hdMax).2⟩
      exact absurd hlt (not_lt.mpr (hMax p hp_Dv))
    have hsub : (markedDarts.filter fun x => dVert x = v) ⊆ Dv \ {dMin, dMax} := by
      intro x hx
      have ⟨hxm, hxv⟩ := Finset.mem_filter.mp hx
      have hmark : isMarked x := (Finset.mem_filter.mp hxm).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hMin_unmarked (h ▸ hmark), fun h => hMax_unmarked (h ▸ hmark)⟩
    have hpair_sub : ({dMin, dMax} : Finset _) ⊆ Dv := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsdiff : (Dv \ {dMin, dMax}).card + 2 = Dv.card := by
      have h := Finset.card_sdiff_add_card_eq_card hpair_sub
      rwa [Finset.card_pair hMin_ne_Max] at h
    have hle : (markedDarts.filter fun x => dVert x = v).card ≤ (Dv \ {dMin, dMax}).card :=
      Finset.card_le_card hsub
    change (markedDarts.filter fun x => dVert x = v).card + 2 ≤ Dv.card
    omega
  omega

end OMA.R_mo_265770_R1_H3_R1
