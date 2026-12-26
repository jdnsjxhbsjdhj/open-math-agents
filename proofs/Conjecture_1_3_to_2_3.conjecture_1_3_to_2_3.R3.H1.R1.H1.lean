-- Credit: @longvvy
import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1
import Mathlib

/-!
# Three-minimal-element case for 6-thin posets (`1/3–2/3` conjecture)

Proves `OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H1`: every finite poset with at
least `3` minimal elements in which every minimal element is incomparable to at most `6` elements
admits a pair `(x, y)` with `Pr[f x < f y] ∈ [1/3, 2/3]`.

Method: assuming no such pair exists, `x ≺ y :↔ Pr[f x < f y] > 2/3` is a strict linear order on
`P`. Taking the `≺`-largest minimal element `m`, fibering linear extensions over `P \ {m}`, and
applying exact small-integer Farkas certificates (purely pointwise for `|A| ≥ 3` or `|B| ≤ 2`,
adjacent swap of the two remaining minima for `|A| = 2, |B| = 3`, and a second-level deletion
sliding-chain bijection for `|A| = 2, |B| = 4`) yields a strict contradiction.
-/

namespace C1323R3H1R1H1

private def cVal (r p : ℕ) : ℤ := if p ≤ r then ((r + 1 - p : ℕ) : ℤ) else 0
private def scA (r p : ℕ) : ℤ := 3 * cVal r p - 2 * ((r + 1 : ℕ) : ℤ)
private def scB (r p : ℕ) : ℤ := ((r + 1 : ℕ) : ℤ) - 3 * cVal r p
private def scP (r pu pv : ℕ) : ℤ := if pu < pv then ((r + 1 : ℕ) : ℤ) else -2 * ((r + 1 : ℕ) : ℤ)

private lemma cert_chain_c0_4a_big :
    ∀ s ∈ Finset.Icc (1 : ℕ) 3, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - s),
      let r : ℕ := s + 2
      let pairTerm : ℤ := 2 * ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p1 : ℕ := j + 1
        let p0 : ℕ := if j = 0 then 2 else 1
        20 * scA r p1 + 10 * ((r + 1 : ℕ) : ℤ) + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c0_4a_small :
    ∀ s ∈ Finset.Icc (1 : ℕ) 4, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ hq0 ∈ Finset.Icc (2 : ℕ) (s + 1),
      ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - (hq0 - 2)), t + 2 ≤ hq0 →
      let r : ℕ := s + 2
      let pairTerm : ℤ := 2 * ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p1 : ℕ := j + 1
        let p0 : ℕ := if j = 0 then 2 else 1
        let pq0 : ℕ := if hq0 ≤ j then hq0 else hq0 + 1
        20 * scA r p1 + 10 * scB r pq0 + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c1_4a_big :
    ∀ s ∈ Finset.Icc (1 : ℕ) 3, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - s),
      let r : ℕ := s + 2
      let pairTerm : ℤ := 2 * ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p0 : ℕ := j + 1
        let p1 : ℕ := if j = 0 then 2 else 1
        20 * scA r p1 + 10 * ((r + 1 : ℕ) : ℤ) + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c1_4a_small :
    ∀ s ∈ Finset.Icc (1 : ℕ) 4, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ hq0 ∈ Finset.Icc (2 : ℕ) (s + 1),
      ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - (hq0 - 2)),
      let r : ℕ := s + 2
      let pairTerm : ℤ := 2 * ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p0 : ℕ := j + 1
        let p1 : ℕ := if j = 0 then 2 else 1
        let pq0 : ℕ := if hq0 ≤ j then hq0 else hq0 + 1
        20 * scA r p1 + 10 * scB r pq0 + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c0_4b_big :
    ∀ s ∈ Finset.Icc (1 : ℕ) 3, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - s),
      let r : ℕ := s + 2
      let pairTerm : ℤ := ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p1 : ℕ := j + 1
        let p0 : ℕ := if j = 0 then 2 else 1
        15 * scA r p1 + 6 * ((r + 1 : ℕ) : ℤ) + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c0_4b_small :
    ∀ s ∈ Finset.Icc (1 : ℕ) 4, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ hq0 ∈ Finset.Icc (2 : ℕ) (s + 1),
      ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - (hq0 - 2)), t + 2 ≠ hq0 →
      let r : ℕ := s + 2
      let pairTerm : ℤ := ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p1 : ℕ := j + 1
        let p0 : ℕ := if j = 0 then 2 else 1
        let pq0 : ℕ := if hq0 ≤ j then hq0 else hq0 + 1
        15 * scA r p1 + 6 * scB r pq0 + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c1_4b_big :
    ∀ s ∈ Finset.Icc (1 : ℕ) 3, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - s),
      let r : ℕ := s + 2
      let pairTerm : ℤ := ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p0 : ℕ := j + 1
        let p1 : ℕ := if j = 0 then 2 else 1
        15 * scA r p1 + 6 * ((r + 1 : ℕ) : ℤ) + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

private lemma cert_chain_c1_4b_small :
    ∀ s ∈ Finset.Icc (1 : ℕ) 4, ∀ t ∈ Finset.Icc (0 : ℕ) s, ∀ hq0 ∈ Finset.Icc (2 : ℕ) (s + 1),
      ∀ cnt ∈ Finset.Icc (0 : ℕ) (3 - (hq0 - 2)), t + 2 ≤ hq0 →
      let r : ℕ := s + 2
      let pairTerm : ℤ := ((cnt : ℤ) * ((r : ℤ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((r : ℤ) + 1)))
      (∑ j ∈ Finset.range (t + 2),
        let p0 : ℕ := j + 1
        let p1 : ℕ := if j = 0 then 2 else 1
        let pq0 : ℕ := if hq0 ≤ j then hq0 else hq0 + 1
        15 * scA r p1 + 6 * scB r pq0 + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  decide

section

open Finset
open scoped Classical

/- ### Part 1: Basic finite poset linear-extension toolkit -/

private lemma exists_minimal_elem {α : Type*} [Finite α] [PartialOrder α] [Nonempty α] :
    ∃ m : α, ∀ y : α, ¬ y < m := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨m, -, hm⟩ := Finset.exists_minimal (s := (Finset.univ : Finset α)) Finset.univ_nonempty
  exact ⟨m, fun y hy => hy.not_ge (hm (Finset.mem_univ y) hy.le)⟩

private lemma card_subtype_ne_succ {α : Type*} [Fintype α] (m : α) :
    Fintype.card {x : α // x ≠ m} + 1 = Fintype.card α := by
  have h1 : Fintype.card {x : α // x = m} = 1 := Fintype.card_unique
  have h2 := Fintype.card_subtype_compl (fun x : α => x = m)
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨m⟩
  change Fintype.card {x : α // x ≠ m} = Fintype.card α - Fintype.card {x : α // x = m} at h2
  omega

private lemma exists_linExt_aux : ∀ (n : ℕ) (α : Type*) [Fintype α] [PartialOrder α],
    Fintype.card α = n →
    ∃ f : α →o ℕ, Set.range f = Set.Icc 1 n := by
  intro n
  induction n with
  | zero =>
    intro α _ _ hcard
    have hE : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨⟨fun x => hE.elim x, fun x => hE.elim x⟩, ?_⟩
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨x, _⟩; exact hE.elim x
    · omega
  | succ n ih =>
    intro α _ _ hcard
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, hm⟩ := exists_minimal_elem (α := α)
    let β := {x : α // x ≠ m}
    have hcardβ : Fintype.card β = n := by
      have := card_subtype_ne_succ m
      change Fintype.card {x : α // x ≠ m} = n
      omega
    obtain ⟨g, hg⟩ := ih β hcardβ
    let fn : α → ℕ := fun x => if hx : x = m then 1 else g ⟨x, hx⟩ + 1
    have hmono : Monotone fn := by
      intro x y hxy
      dsimp only [fn]
      by_cases hx : x = m
      · subst hx
        by_cases hy : y = x
        · subst hy; exact le_rfl
        · rw [dif_pos rfl, dif_neg hy]
          have hgy : g ⟨y, hy⟩ ∈ Set.Icc 1 n := by rw [← hg]; exact ⟨⟨y, hy⟩, rfl⟩
          exact Nat.le_succ_of_le hgy.1
      · by_cases hy : y = m
        · subst hy
          exact absurd (lt_of_le_of_ne hxy hx) (hm x)
        · rw [dif_neg hx, dif_neg hy]
          have hle : (⟨x, hx⟩ : β) ≤ ⟨y, hy⟩ := hxy
          exact Nat.add_le_add_right (g.monotone hle) 1
    refine ⟨⟨fn, hmono⟩, ?_⟩
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      change 1 ≤ fn x ∧ fn x ≤ n + 1
      dsimp only [fn]
      by_cases hx : x = m
      · rw [dif_pos hx]; omega
      · rw [dif_neg hx]
        have hgx : 1 ≤ g ⟨x, hx⟩ ∧ g ⟨x, hx⟩ ≤ n := by
          have : g ⟨x, hx⟩ ∈ Set.Icc 1 n := by rw [← hg]; exact ⟨⟨x, hx⟩, rfl⟩
          exact this
        omega
    · rintro ⟨hk1, hkn⟩
      by_cases hk : k = 1
      · subst hk; exact ⟨m, by change fn m = 1; simp [fn]⟩
      · have hmem : k - 1 ∈ Set.range g := by rw [hg]; exact ⟨by omega, by omega⟩
        obtain ⟨⟨x, hx⟩, hgx⟩ := hmem
        refine ⟨x, ?_⟩
        change fn x = k
        dsimp only [fn]
        rw [dif_neg hx, hgx]
        omega

private lemma linExt_mem_Icc {α : Type*} [Fintype α] [PartialOrder α] {f : α →o ℕ}
    (hf : Set.range f = Set.Icc 1 (Fintype.card α)) (x : α) :
    1 ≤ f x ∧ f x ≤ Fintype.card α := by
  have h : f x ∈ Set.Icc 1 (Fintype.card α) := by rw [← hf]; exact ⟨x, rfl⟩
  exact h

private lemma linExt_injective {α : Type*} [Fintype α] [PartialOrder α] {f : α →o ℕ}
    (hf : Set.range f = Set.Icc 1 (Fintype.card α)) : Function.Injective f := by
  have himg : (Finset.univ.image f : Finset ℕ) = Finset.Icc 1 (Fintype.card α) := by
    ext k
    have := Set.ext_iff.mp hf k
    simpa using this
  have hcard : (Finset.univ.image f : Finset ℕ).card = (Finset.univ : Finset α).card := by
    rw [himg]; simp
  exact fun x y hxy => (Finset.card_image_iff.mp hcard) (Finset.mem_univ x) (Finset.mem_univ y) hxy

private lemma linExt_strictMono {α : Type*} [Fintype α] [PartialOrder α] {f : α →o ℕ}
    (hf : Set.range f = Set.Icc 1 (Fintype.card α)) : StrictMono f :=
  f.monotone.strictMono_of_injective (linExt_injective hf)

private lemma linExt_finset_exists (α : Type*) [Fintype α] [PartialOrder α] :
    ∃ S : Finset (α →o ℕ), ∀ f, f ∈ S ↔ Set.range f = Set.Icc 1 (Fintype.card α) := by
  have hfin : ({f : α →o ℕ | Set.range f = Set.Icc 1 (Fintype.card α)}).Finite := by
    apply Set.Finite.of_finite_image (f := fun f : α →o ℕ => (f : α → ℕ))
    · apply Set.Finite.subset (Set.Finite.pi (fun _ : α => Set.finite_Icc 1 (Fintype.card α)))
      rintro _ ⟨f, hf, rfl⟩ x _
      exact linExt_mem_Icc hf x
    · intro a _ b _ h; exact DFunLike.coe_injective h
  exact ⟨hfin.toFinset, fun f => by simp⟩

private lemma exists_elem_of_rank {α : Type*} [Fintype α] [PartialOrder α] {f : α →o ℕ}
    (hf : Set.range f = Set.Icc 1 (Fintype.card α)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α) : ∃ x : α, f x = k := by
  have hmem : k ∈ Set.range f := by rw [hf]; exact ⟨hk1, hkn⟩
  exact hmem

private lemma rank_one_minimal {α : Type*} [Fintype α] [PartialOrder α] {f : α →o ℕ}
    (hf : Set.range f = Set.Icc 1 (Fintype.card α)) {x : α} (hx : f x = 1) :
    ∀ y : α, ¬ y < x := by
  intro y hy
  have h1 := linExt_strictMono hf hy
  have h2 := (linExt_mem_Icc hf y).1
  omega

/- ### Part 2: Deletion / Insertion Bijection for a Minimal Element -/

private noncomputable def rankCap {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (g : {x : α // x ≠ m} →o ℕ) : ℕ :=
  (Finset.univ.filter (fun x : {x : α // x ≠ m} =>
    ∀ y : {x : α // x ≠ m}, m < y.1 → g x < g y)).card

private lemma rankCap_spec {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) {g : {x : α // x ≠ m} →o ℕ}
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (x : {x : α // x ≠ m}) :
    (∀ y : {x : α // x ≠ m}, m < y.1 → g x < g y) ↔ g x ≤ rankCap m g := by
  let U : Finset {x : α // x ≠ m} := Finset.univ.filter (fun z => ∀ y, m < y.1 → g z < g y)
  have hcardU : U.card = rankCap m g := rfl
  have hdown : ∀ z ∈ U, ∀ w : {x : α // x ≠ m}, g w ≤ g z → w ∈ U := by
    intro z hz w hwz
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro y hy
    exact lt_of_le_of_lt hwz (hz y hy)
  have himg : U.image g = Finset.Icc 1 (rankCap m g) := by
    have hsub : U.image g ⊆ Finset.Icc 1 (Fintype.card {x : α // x ≠ m}) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨z, -, rfl⟩
      exact Finset.mem_Icc.mpr (linExt_mem_Icc hg z)
    have hdownI : ∀ k ∈ U.image g, ∀ j, 1 ≤ j → j ≤ k → j ∈ U.image g := by
      intro k hk j hj1 hjk
      rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
      have hkn : g z ≤ Fintype.card {x : α // x ≠ m} := (linExt_mem_Icc hg z).2
      have hjm : j ∈ Set.range g := by rw [hg]; exact ⟨hj1, hjk.trans hkn⟩
      rcases hjm with ⟨w, rfl⟩
      exact Finset.mem_image.mpr ⟨w, hdown z hz w hjk, rfl⟩
    have hcard_img : (U.image g).card = rankCap m g := by
      rw [Finset.card_image_of_injective _ (linExt_injective hg), hcardU]
    ext k
    simp only [Finset.mem_Icc]
    constructor
    · intro hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hsub hk)).1
      refine ⟨hk1, ?_⟩
      by_contra hgt
      push Not at hgt
      have hinc : Finset.Icc 1 k ⊆ U.image g := fun j hj =>
        hdownI k hk j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      have := Finset.card_le_card hinc
      rw [Nat.card_Icc, hcard_img] at this
      omega
    · rintro ⟨hk1, hkr⟩
      by_contra hkNot
      have hinc : U.image g ⊆ Finset.Icc 1 (k - 1) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (hsub hj)).1
        refine Finset.mem_Icc.mpr ⟨hj1, ?_⟩
        by_contra hjge
        push Not at hjge
        exact hkNot (hdownI j hj k hk1 (by omega))
      have := Finset.card_le_card hinc
      rw [Nat.card_Icc, hcard_img] at this
      omega
  constructor
  · intro hx
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hmem : g x ∈ U.image g := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    rw [himg] at hmem
    exact (Finset.mem_Icc.mp hmem).2
  · intro hle
    have hgx1 : 1 ≤ g x := (linExt_mem_Icc hg x).1
    have hmem : g x ∈ U.image g := by rw [himg]; exact Finset.mem_Icc.mpr ⟨hgx1, hle⟩
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hgz⟩
    have : z = x := linExt_injective hg hgz
    subst this
    exact (Finset.mem_filter.mp hz).2

private lemma rankCap_next_gt {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) {g : {x : α // x ≠ m} →o ℕ}
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    {x : {x : α // x ≠ m}} (hx : g x = rankCap m g + 1) : m < x.1 := by
  by_contra hnot
  have hle : g x ≤ rankCap m g := by
    rw [← rankCap_spec m hg x]
    intro y hy
    by_contra hge
    push Not at hge
    have hlt : g y < g x := lt_of_le_of_ne hge (fun heq => by
      have := linExt_injective hg heq
      subst this; exact hnot hy)
    have hyle : g y ≤ rankCap m g := by omega
    exact lt_irrefl _ ((rankCap_spec m hg y).mpr hyle y hy)
  omega

private lemma rankCap_lt_of_gt {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) {g : {x : α // x ≠ m} →o ℕ}
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    {x : {x : α // x ≠ m}} (hmx : m < x.1) : rankCap m g < g x := by
  by_contra hle
  push Not at hle
  exact lt_irrefl _ ((rankCap_spec m hg x).mpr hle x hmx)

private lemma rankCap_le_incomp {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m) (g : {x : α // x ≠ m} →o ℕ) :
    rankCap m g ≤ (Finset.univ.filter (fun y : α => ¬ m ≤ y ∧ ¬ y ≤ m)).card := by
  unfold rankCap
  let U := Finset.univ.filter (fun x : {x : α // x ≠ m} => ∀ y : {x : α // x ≠ m}, m < y.1 → g x < g y)
  have hsub : U.image Subtype.val ⊆ Finset.univ.filter (fun y : α => ¬ m ≤ y ∧ ¬ y ≤ m) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hle
      exact lt_irrefl _ (hx' x (lt_of_le_of_ne hle x.2.symm))
    · intro hle
      exact hm x.1 (lt_of_le_of_ne hle x.2)
  calc U.card = (U.image Subtype.val).card := (Finset.card_image_of_injective U Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma rankCap_eq_card_filter_incomp {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m) (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (S : Finset {x : α // x ≠ m})
    (hS : ∀ x : {x : α // x ≠ m}, ¬ m < x.1 → x ∈ S) :
    rankCap m g = (S.filter (fun x => g x ≤ rankCap m g)).card := by
  unfold rankCap
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hnm : ¬ m < x.1 := fun hlt => lt_irrefl _ (hx x hlt)
    exact ⟨hS x hnm, (rankCap_spec m hg x).mp hx⟩
  · rintro ⟨-, hle⟩
    exact (rankCap_spec m hg x).mpr hle

private noncomputable def insMin {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) : α →o ℕ :=
  ⟨fun x => if hx : x = m then j.1 + 1 else
      if g ⟨x, hx⟩ ≤ j.1 then g ⟨x, hx⟩ else g ⟨x, hx⟩ + 1, by
    intro x y hxy
    dsimp only
    by_cases hx : x = m
    · subst hx
      by_cases hy : y = x
      · subst hy; exact le_rfl
      · rw [dif_pos rfl, dif_neg hy]
        have hgt := rankCap_lt_of_gt x hg (x := ⟨y, hy⟩) (lt_of_le_of_ne hxy (Ne.symm hy))
        rw [if_neg (by omega)]
        omega
    · by_cases hy : y = m
      · subst hy
        exact absurd (lt_of_le_of_ne hxy hx) (hm x)
      · rw [dif_neg hx, dif_neg hy]
        have hle : g ⟨x, hx⟩ ≤ g ⟨y, hy⟩ := g.monotone hxy
        split_ifs <;> omega⟩

private lemma insMin_apply {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) (x : α) :
    insMin m hm g hg j x = if hx : x = m then j.1 + 1 else
      if g ⟨x, hx⟩ ≤ j.1 then g ⟨x, hx⟩ else g ⟨x, hx⟩ + 1 := rfl

private lemma insMin_range {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) :
    Set.range (insMin m hm g hg j) = Set.Icc 1 (Fintype.card α) := by
  have hcard := card_subtype_ne_succ m
  have hr_le : rankCap m g ≤ Fintype.card {x : α // x ≠ m} := Finset.card_le_univ _
  ext k
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨x, rfl⟩
    rw [insMin_apply]
    by_cases hx : x = m
    · rw [dif_pos hx]; omega
    · rw [dif_neg hx]
      have hgx := linExt_mem_Icc hg ⟨x, hx⟩
      split_ifs <;> omega
  · rintro ⟨hk1, hkn⟩
    by_cases hkj : k = j.1 + 1
    · exact ⟨m, by rw [insMin_apply, dif_pos rfl, hkj]⟩
    · by_cases hlt : k ≤ j.1
      · have hmem : k ∈ Set.range g := by rw [hg]; exact ⟨hk1, by omega⟩
        rcases hmem with ⟨⟨x, hx⟩, hgx⟩
        exact ⟨x, by rw [insMin_apply, dif_neg hx, hgx, if_pos hlt]⟩
      · have hmem : k - 1 ∈ Set.range g := by rw [hg]; exact ⟨by omega, by omega⟩
        rcases hmem with ⟨⟨x, hx⟩, hgx⟩
        refine ⟨x, ?_⟩
        rw [insMin_apply, dif_neg hx, hgx, if_neg (by omega)]
        omega

private noncomputable def delMin {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (f : α →o ℕ) : {x : α // x ≠ m} →o ℕ :=
  ⟨fun x => if f x.1 < f m then f x.1 else f x.1 - 1, by
    intro x y hxy
    dsimp only
    have hle : f x.1 ≤ f y.1 := f.monotone hxy
    split_ifs <;> omega⟩

private lemma delMin_apply {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (f : α →o ℕ) (x : {x : α // x ≠ m}) :
    delMin m f x = if f x.1 < f m then f x.1 else f x.1 - 1 := rfl

private lemma delMin_range {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) {f : α →o ℕ} (hf : Set.range f = Set.Icc 1 (Fintype.card α)) :
    Set.range (delMin m f) = Set.Icc 1 (Fintype.card {x : α // x ≠ m}) := by
  have hcard := card_subtype_ne_succ m
  have hfm := linExt_mem_Icc hf m
  have hinj := linExt_injective hf
  ext k
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    rw [delMin_apply]; dsimp only
    have hfx := linExt_mem_Icc hf x
    have hne : f x ≠ f m := fun h => hx (hinj h)
    split_ifs <;> omega
  · rintro ⟨hk1, hkn⟩
    by_cases hlt : k < f m
    · have hmem : k ∈ Set.range f := by rw [hf]; exact ⟨hk1, by omega⟩
      rcases hmem with ⟨x, hfx⟩
      have hx : x ≠ m := fun h => by subst h; omega
      exact ⟨⟨x, hx⟩, by rw [delMin_apply, hfx, if_pos hlt]⟩
    · have hmem : k + 1 ∈ Set.range f := by rw [hf]; exact ⟨by omega, by omega⟩
      rcases hmem with ⟨x, hfx⟩
      have hx : x ≠ m := fun h => by subst h; omega
      refine ⟨⟨x, hx⟩, ?_⟩
      rw [delMin_apply, hfx, if_neg (by omega)]
      omega

private lemma delMin_pos_lt {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) {f : α →o ℕ} (hf : Set.range f = Set.Icc 1 (Fintype.card α)) :
    f m - 1 < rankCap m (delMin m f) + 1 := by
  have hfm := linExt_mem_Icc hf m
  have hg := delMin_range m hf
  by_cases h1 : f m = 1
  · omega
  · have hcard := card_subtype_ne_succ m
    obtain ⟨x, hx⟩ := exists_elem_of_rank hg (k := f m - 1) (by omega) (by omega)
    have hle : delMin m f x ≤ rankCap m (delMin m f) := by
      rw [← rankCap_spec m hg x]
      intro y hy
      have hfmy : f m < f y.1 := linExt_strictMono hf hy
      have hgy : delMin m f y = f y.1 - 1 := by
        rw [delMin_apply, if_neg (by omega)]
      rw [hx, hgy]
      omega
    omega

private lemma insMin_delMin {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    {f : α →o ℕ} (hf : Set.range f = Set.Icc 1 (Fintype.card α)) :
    insMin m hm (delMin m f) (delMin_range m hf) ⟨f m - 1, delMin_pos_lt m hf⟩ = f := by
  have hfm := linExt_mem_Icc hf m
  have hinj := linExt_injective hf
  ext x
  rw [insMin_apply]
  by_cases hx : x = m
  · subst hx; rw [dif_pos rfl]; dsimp only; omega
  · rw [dif_neg hx, delMin_apply]; dsimp only
    have hne : f x ≠ f m := fun h => hx (hinj h)
    by_cases hlt : f x < f m
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
      omega

private lemma delMin_insMin {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) :
    delMin m (insMin m hm g hg j) = g := by
  ext ⟨x, hx⟩
  rw [delMin_apply]; dsimp only
  rw [insMin_apply, insMin_apply, dif_neg hx, dif_pos rfl]
  by_cases hle : g ⟨x, hx⟩ ≤ j.1
  · rw [if_pos hle, if_pos (by omega)]
  · rw [if_neg hle, if_neg (by omega)]
    omega

private lemma insMin_lt_m_iff {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) (x : {x : α // x ≠ m}) :
    insMin m hm g hg j x.1 < insMin m hm g hg j m ↔ g x ≤ j.1 := by
  rw [insMin_apply, insMin_apply, dif_neg x.2, dif_pos rfl]
  have hxx : (⟨x.1, x.2⟩ : {y : α // y ≠ m}) = x := Subtype.eta x x.2
  rw [hxx]
  split_ifs <;> omega

private lemma insMin_lt_iff {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (j : Fin (rankCap m g + 1)) (x y : {x : α // x ≠ m}) :
    insMin m hm g hg j x.1 < insMin m hm g hg j y.1 ↔ g x < g y := by
  rw [insMin_apply, insMin_apply, dif_neg x.2, dif_neg y.2]
  have hxx : (⟨x.1, x.2⟩ : {z : α // z ≠ m}) = x := Subtype.eta x x.2
  have hyy : (⟨y.1, y.2⟩ : {z : α // z ≠ m}) = y := Subtype.eta y y.2
  rw [hxx, hyy]
  split_ifs <;> omega

private lemma sum_linExt_fiber {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (F_fin : Finset (α →o ℕ)) (hF : ∀ f, f ∈ F_fin ↔ Set.range f = Set.Icc 1 (Fintype.card α))
    (G_fin : Finset ({x : α // x ≠ m} →o ℕ))
    (hG : ∀ g, g ∈ G_fin ↔ Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (φ : (α →o ℕ) → ℤ) :
    ∑ f ∈ F_fin, φ f =
      ∑ g ∈ G_fin.attach, ∑ j : Fin (rankCap m g.1 + 1),
        φ (insMin m hm g.1 ((hG g.1).mp g.2) j) := by
  have hsig : ∑ g ∈ G_fin.attach, ∑ j : Fin (rankCap m g.1 + 1),
        φ (insMin m hm g.1 ((hG g.1).mp g.2) j) =
      ∑ p ∈ G_fin.attach.sigma (fun g => (Finset.univ : Finset (Fin (rankCap m g.1 + 1)))),
        φ (insMin m hm p.1.1 ((hG p.1.1).mp p.1.2) p.2) := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_bij (fun f hf => ⟨⟨delMin m f, (hG _).mpr (delMin_range m ((hF f).mp hf))⟩,
      ⟨f m - 1, delMin_pos_lt m ((hF f).mp hf)⟩⟩) ?_ ?_ ?_ ?_
  · intro f hf; simp
  · intro f₁ hf₁ f₂ hf₂ h
    have h1 := insMin_delMin m hm ((hF f₁).mp hf₁)
    have h2 := insMin_delMin m hm ((hF f₂).mp hf₂)
    have hdel : delMin m f₁ = delMin m f₂ := congrArg (fun p => p.1.1) h
    have hm_eq : f₁ m - 1 = f₂ m - 1 := congrArg (fun p => p.2.1) h
    rw [← h1, ← h2]
    ext x
    rw [insMin_apply, insMin_apply]
    by_cases hx : x = m
    · rw [dif_pos hx, dif_pos hx]; dsimp only; rw [hm_eq]
    · rw [dif_neg hx, dif_neg hx]; dsimp only
      have hdx : delMin m f₁ ⟨x, hx⟩ = delMin m f₂ ⟨x, hx⟩ := congrFun (congrArg DFunLike.coe hdel) ⟨x, hx⟩
      simp only [hdx, hm_eq]
  · rintro ⟨⟨g, hg⟩, j⟩ -
    have hrg := (hG g).mp hg
    refine ⟨insMin m hm g hrg j, (hF _).mpr (insMin_range m hm g hrg j), ?_⟩
    have h1 : delMin m (insMin m hm g hrg j) = g := delMin_insMin m hm g hrg j
    have hval : (insMin m hm g hrg j) m - 1 = j.1 := by
      rw [insMin_apply, dif_pos rfl]; omega
    exact Sigma.ext (Subtype.ext h1) ((Fin.heq_ext_iff (by dsimp only; rw [h1])).mpr hval)
  · intro f hf
    exact congrArg φ (insMin_delMin m hm ((hF f).mp hf)).symm

private lemma card_fin_le_sub (r p : ℕ) :
    ((Finset.univ : Finset (Fin (r + 1))).filter (fun j => p ≤ j.1)).card =
      if p ≤ r then r + 1 - p else 0 := by
  by_cases hpr : p ≤ r
  · rw [if_pos hpr]
    have hbij : ((Finset.univ : Finset (Fin (r + 1))).filter (fun j => p ≤ j.1)).card =
        (Finset.Icc p r).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, by omega⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.1⟩, rfl⟩
    rw [hbij, Nat.card_Icc]
  · rw [if_neg hpr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    omega

private lemma fiber_sum_lt_m {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (x : {x : α // x ≠ m}) :
    (∑ j : Fin (rankCap m g + 1),
      if insMin m hm g hg j x.1 < insMin m hm g hg j m then (1 : ℤ) else 0) =
      if g x ≤ rankCap m g then ((rankCap m g + 1 - g x : ℕ) : ℤ) else 0 := by
  simp_rw [insMin_lt_m_iff]
  rw [Finset.sum_boole]
  norm_cast
  exact card_fin_le_sub (rankCap m g) (g x)

private lemma fiber_sum_lt_pair {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (hm : ∀ y : α, ¬ y < m)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m}))
    (u v : {x : α // x ≠ m}) :
    (∑ j : Fin (rankCap m g + 1),
      if insMin m hm g hg j u.1 < insMin m hm g hg j v.1 then (1 : ℤ) else 0) =
      if g u < g v then ((rankCap m g + 1 : ℕ) : ℤ) else 0 := by
  simp_rw [insMin_lt_iff]
  by_cases h : g u < g v <;> simp [h]

/- ### Part 3: Adjacent Swap Involution on Linear Extensions -/

private noncomputable def adjSwap {β : Type*} [Fintype β] [PartialOrder β]
    (a b : β) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (g : β →o ℕ) (hg : Set.range g = Set.Icc 1 (Fintype.card β)) : β →o ℕ :=
  if h : g a + 1 = g b ∨ g b + 1 = g a then
    ⟨fun x => if x = a then g b else if x = b then g a else g x, by
      intro x y hxy
      by_cases hxy_eq : x = y
      · subst hxy_eq; exact le_rfl
      have hlt : g x < g y := linExt_strictMono hg (lt_of_le_of_ne hxy hxy_eq)
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · subst hyb; exact absurd hxy hab.1
        · have hya : y ≠ x := Ne.symm hxy_eq
          simp only [ite_true, if_neg hya, if_neg hyb]
          have hgy_ne_gb : g y ≠ g b := fun he => hyb (linExt_injective hg he)
          omega
      · by_cases hxb : x = b
        · subst hxb
          by_cases hya : y = a
          · subst hya; exact absurd hxy hab.2
          · have hyb : y ≠ x := Ne.symm hxy_eq
            simp only [if_neg hxa, ite_true, if_neg hya, if_neg hyb]
            have hgy_ne_ga : g y ≠ g a := fun he => hya (linExt_injective hg he)
            omega
        · by_cases hya : y = a
          · subst hya
            simp only [if_neg hxa, if_neg hxb, ite_true]
            have hgx_ne_gb : g x ≠ g b := fun he => hxb (linExt_injective hg he)
            omega
          · by_cases hyb : y = b
            · subst hyb
              simp only [if_neg hxa, if_neg hxb, if_neg hya, ite_true]
              have hgx_ne_ga : g x ≠ g a := fun he => hxa (linExt_injective hg he)
              omega
            · simp only [if_neg hxa, if_neg hxb, if_neg hya, if_neg hyb]
              omega⟩
  else g

private lemma adjSwap_apply_of_adj {β : Type*} [Fintype β] [PartialOrder β]
    (a b : β) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (g : β →o ℕ) (hg : Set.range g = Set.Icc 1 (Fintype.card β))
    (h : g a + 1 = g b ∨ g b + 1 = g a) (x : β) :
    adjSwap a b hab g hg x = if x = a then g b else if x = b then g a else g x := by
  unfold adjSwap
  rw [dif_pos h]
  rfl

private lemma adjSwap_apply_of_not {β : Type*} [Fintype β] [PartialOrder β]
    (a b : β) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (g : β →o ℕ) (hg : Set.range g = Set.Icc 1 (Fintype.card β))
    (h : ¬ (g a + 1 = g b ∨ g b + 1 = g a)) (x : β) :
    adjSwap a b hab g hg x = g x := by
  unfold adjSwap
  rw [dif_neg h]

private lemma adjSwap_range {β : Type*} [Fintype β] [PartialOrder β]
    (a b : β) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (g : β →o ℕ) (hg : Set.range g = Set.Icc 1 (Fintype.card β)) :
    Set.range (adjSwap a b hab g hg) = Set.Icc 1 (Fintype.card β) := by
  by_cases h : g a + 1 = g b ∨ g b + 1 = g a
  · have hne : a ≠ b := fun he => hab.1 he.le
    ext k
    simp only [Set.mem_range]
    rw [← hg]
    constructor
    · rintro ⟨x, rfl⟩
      rw [adjSwap_apply_of_adj a b hab g hg h]
      by_cases hxa : x = a
      · exact ⟨b, by rw [if_pos hxa]⟩
      · by_cases hxb : x = b
        · exact ⟨a, by rw [if_neg hxa, if_pos hxb]⟩
        · exact ⟨x, by rw [if_neg hxa, if_neg hxb]⟩
    · rintro ⟨x, rfl⟩
      by_cases hxa : x = a
      · refine ⟨b, ?_⟩
        rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hne.symm, if_pos rfl, hxa]
      · by_cases hxb : x = b
        · refine ⟨a, ?_⟩
          rw [adjSwap_apply_of_adj a b hab g hg h, if_pos rfl, hxb]
        · refine ⟨x, ?_⟩
          rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hxa, if_neg hxb]
  · rw [show adjSwap a b hab g hg = g from by ext x; exact adjSwap_apply_of_not a b hab g hg h x]
    exact hg

private lemma adjSwap_invol {β : Type*} [Fintype β] [PartialOrder β]
    (a b : β) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (g : β →o ℕ) (hg : Set.range g = Set.Icc 1 (Fintype.card β)) :
    adjSwap a b hab (adjSwap a b hab g hg) (adjSwap_range a b hab g hg) = g := by
  have hne : a ≠ b := fun he => hab.1 he.le
  by_cases h : g a + 1 = g b ∨ g b + 1 = g a
  · have ha : adjSwap a b hab g hg a = g b := by
      rw [adjSwap_apply_of_adj a b hab g hg h, if_pos rfl]
    have hb : adjSwap a b hab g hg b = g a := by
      rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hne.symm, if_pos rfl]
    have h' : adjSwap a b hab g hg a + 1 = adjSwap a b hab g hg b ∨
              adjSwap a b hab g hg b + 1 = adjSwap a b hab g hg a := by
      rw [ha, hb]; tauto
    ext x
    rw [adjSwap_apply_of_adj a b hab _ _ h', ha, hb]
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl]
    · by_cases hxb : x = b
      · subst hxb; rw [if_neg hne.symm, if_pos rfl]
      · rw [if_neg hxa, if_neg hxb, adjSwap_apply_of_adj a b hab g hg h, if_neg hxa, if_neg hxb]
  · ext x
    have h1 : adjSwap a b hab g hg = g := by ext y; exact adjSwap_apply_of_not a b hab g hg h y
    have h' : ¬ (adjSwap a b hab g hg a + 1 = adjSwap a b hab g hg b ∨
                 adjSwap a b hab g hg b + 1 = adjSwap a b hab g hg a) := by
      rw [h1]; exact h
    rw [adjSwap_apply_of_not a b hab _ _ h', h1]

private lemma adjSwap_rankCap {α : Type*} [Fintype α] [PartialOrder α]
    (m : α) (a b : {x : α // x ≠ m}) (hab : ¬ a ≤ b ∧ ¬ b ≤ a)
    (ha_not : ¬ m < a.1) (hb_not : ¬ m < b.1)
    (g : {x : α // x ≠ m} →o ℕ)
    (hg : Set.range g = Set.Icc 1 (Fintype.card {x : α // x ≠ m})) :
    rankCap m (adjSwap a b hab g hg) = rankCap m g := by
  have hne : a ≠ b := fun he => hab.1 he.le
  by_cases h : g a + 1 = g b ∨ g b + 1 = g a
  · unfold rankCap
    have hset : Finset.univ.filter (fun x : {x : α // x ≠ m} =>
        ∀ y : {x : α // x ≠ m}, m < y.1 → adjSwap a b hab g hg x < adjSwap a b hab g hg y) =
      Finset.univ.filter (fun x : {x : α // x ≠ m} =>
        ∀ y : {x : α // x ≠ m}, m < y.1 → g x < g y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hswap_y : ∀ y : {x : α // x ≠ m}, m < y.1 → adjSwap a b hab g hg y = g y := by
        intro y hy
        have hya : y ≠ a := fun he => ha_not (he ▸ hy)
        have hyb : y ≠ b := fun he => hb_not (he ▸ hy)
        rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hya, if_neg hyb]
      have hga_ne : ∀ y : {x : α // x ≠ m}, m < y.1 → g a ≠ g y := fun y hy he =>
        ha_not (linExt_injective hg he ▸ hy)
      have hgb_ne : ∀ y : {x : α // x ≠ m}, m < y.1 → g b ≠ g y := fun y hy he =>
        hb_not (linExt_injective hg he ▸ hy)
      have ha_eq : adjSwap a b hab g hg a = g b := by
        rw [adjSwap_apply_of_adj a b hab g hg h, if_pos rfl]
      have hb_eq : adjSwap a b hab g hg b = g a := by
        rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hne.symm, if_pos rfl]
      constructor
      · intro hx y hy
        have hxy := hx y hy
        rw [hswap_y y hy] at hxy
        by_cases hxa : x = a
        · subst hxa
          rw [ha_eq] at hxy
          have := hga_ne y hy; have := hgb_ne y hy; omega
        · by_cases hxb : x = b
          · subst hxb
            rw [hb_eq] at hxy
            have := hga_ne y hy; have := hgb_ne y hy; omega
          · rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hxa, if_neg hxb] at hxy
            exact hxy
      · intro hx y hy
        rw [hswap_y y hy]
        have hxy := hx y hy
        by_cases hxa : x = a
        · subst hxa
          rw [ha_eq]
          have := hga_ne y hy; have := hgb_ne y hy; omega
        · by_cases hxb : x = b
          · subst hxb
            rw [hb_eq]
            have := hga_ne y hy; have := hgb_ne y hy; omega
          · rw [adjSwap_apply_of_adj a b hab g hg h, if_neg hxa, if_neg hxb]
            exact hxy
    rw [hset]
  · rw [show adjSwap a b hab g hg = g from by ext x; exact adjSwap_apply_of_not a b hab g hg h x]

/- ### Part 4: Pure Arithmetic Farkas Lemmas -/

private lemma cert_k_ge_4 (r p0 p1 p2 p3 : ℕ) (hr : r ≤ 6)
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 1 ≤ p3)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    15 * scA r p3 + 5 * scA r p2 +
      2 * scP r p0 p3 + 2 * scP r p1 p3 + 2 * scP r p2 p3 ≤ 0 := by
  unfold scA scP cVal
  split_ifs <;> omega

private lemma cert_k3_l0 (r p0 p1 p2 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) + (if p2 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    42 * scA r p2 + 6 * scP r p0 p2 + 6 * scP r p1 p2 ≤ 0 := by
  unfold scA scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k3_l1 (r p0 p1 p2 q0 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) + (if p2 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hq0 : 1 ≤ q0)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0q : p0 ≠ q0) (h1q : p1 ≠ q0) (h2q : p2 ≠ q0) :
    42 * scA r p2 + 7 * scB r q0 + 6 * scP r p0 p2 + 6 * scP r p1 p2 ≤ 0 := by
  unfold scA scB scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k3_l2 (r p0 p1 p2 q0 q1 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) + (if p2 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) (h2q0 : p2 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (h2q1 : p2 ≠ q1) (hq01 : q0 ≠ q1) :
    42 * scA r p2 + 7 * scB r q0 + 6 * scP r p0 p2 + 6 * scP r p1 p2 + scP r q0 q1 ≤ 0 := by
  unfold scA scB scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k3_l3_aux (r p0 p1 p2 q0 u d : ℕ)
    (hr' : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
      (if p2 ≤ r then 1 else 0) + (if q0 ≤ r then 1 else 0) + u)
    (hu2 : u ≤ 2) (hd2 : d ≤ 2)
    (hud_out : r < q0 → u + d ≤ 2) (hud_in : q0 ≤ r → u + d ≤ 2 + (r - q0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hq0 : 1 ≤ q0)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) (h2q0 : p2 ≠ q0)
    (hfix : d = 0 ∨ d = 1 ∨ d = 2) :
    42 * scA r p2 + 7 * scB r q0 + 6 * scP r p0 p2 + 6 * scP r p1 p2 +
      (3 * (d : ℤ) - 4) * ((r + 1 : ℕ) : ℤ) ≤ 0 := by
  have h1 : ∀ (k : ℤ), (k = -4 ∧ d = 0) ∨ (k = -1 ∧ d = 1) ∨ (k = 2 ∧ d = 2) →
      42 * scA r p2 + 7 * scB r q0 + 6 * scP r p0 p2 + 6 * scP r p1 p2 +
        k * ((r + 1 : ℕ) : ℤ) ≤ 0 := by
    intro k hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold scA scB scP cVal; split_ifs at hr' ⊢ <;> omega
    · unfold scA scB scP cVal; split_ifs at hr' ⊢ <;> omega
    · unfold scA scB scP cVal; split_ifs at hr' ⊢ <;> omega
  rcases hfix with rfl | rfl | rfl
  · simpa using h1 (-4) (Or.inl ⟨rfl, rfl⟩)
  · simpa using h1 (-1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simpa using h1 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

private lemma cert_k3_l3 (r p0 p1 p2 q0 q1 q2 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) + (if p2 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) (h2q0 : p2 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (h2q1 : p2 ≠ q1)
    (h0q2 : p0 ≠ q2) (h1q2 : p1 ≠ q2) (h2q2 : p2 ≠ q2)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq12 : q1 ≠ q2) :
    42 * scA r p2 + 7 * scB r q0 + 6 * scP r p0 p2 + 6 * scP r p1 p2 +
      scP r q0 q1 + scP r q0 q2 ≤ 0 := by
  let u : ℕ := (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0)
  let d : ℕ := (if q0 < q1 then 1 else 0) + (if q0 < q2 then 1 else 0)
  have hu2 : u ≤ 2 := by dsimp only [u]; split_ifs <;> omega
  have hd2 : d ≤ 2 := by dsimp only [d]; split_ifs <;> omega
  have hud_out : r < q0 → u + d ≤ 2 := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hud_in : q0 ≤ r → u + d ≤ 2 + (r - q0) := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hscq : scP r q0 q1 + scP r q0 q2 = (3 * (d : ℤ) - 4) * ((r + 1 : ℕ) : ℤ) := by
    dsimp only [scP, d]; split_ifs <;> ring
  have hr' : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
      (if p2 ≤ r then 1 else 0) + (if q0 ≤ r then 1 else 0) + u := by
    dsimp only [u]; omega
  rw [add_assoc, hscq]
  exact cert_k3_l3_aux r p0 p1 p2 q0 u d hr' hu2 hd2 hud_out hud_in
    hp0 hp1 hp2 hq0 h01 h02 h12 h0q0 h1q0 h2q0 (by omega)

private lemma cert_k2_l0 (r p0 p1 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (h01 : p0 ≠ p1) :
    20 * scA r p1 + 4 * scP r p0 p1 ≤ 0 := by
  unfold scA scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k2_l1 (r p0 p1 q0 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) + (if q0 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hq0 : 1 ≤ q0)
    (h01 : p0 ≠ p1) (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) :
    20 * scA r p1 + 5 * scB r q0 + 4 * scP r p0 p1 ≤ 0 := by
  unfold scA scB scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k2_l2 (r p0 p1 q0 q1 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1)
    (h01 : p0 ≠ p1) (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (hq01 : q0 ≠ q1) :
    20 * scA r p1 + 5 * scB r q0 + 4 * scP r p0 p1 + scP r q0 q1 ≤ 0 := by
  unfold scA scB scP cVal
  split_ifs at hr ⊢ <;> omega

private lemma cert_k2_l3 (r p0 p1 q0 q1 q2 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (h01 : p0 ≠ p1) (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (h0q2 : p0 ≠ q2) (h1q2 : p1 ≠ q2)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq12 : q1 ≠ q2)
    (hmin1 : r ≥ 1 → p0 = 1 ∨ p1 = 1) :
    let score (a b : ℕ) : ℤ :=
      15 * scA r b + 6 * scB r q0 + 8 * scP r a b + scP r q0 q1 + scP r q0 q2
    (if p0 + 1 = p1 ∨ p1 + 1 = p0 then score p0 p1 + score p1 p0 else 2 * score p0 p1) ≤ 0 := by
  intro score
  let u : ℕ := (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0)
  let d : ℕ := (if q0 < q1 then 1 else 0) + (if q0 < q2 then 1 else 0)
  have hu2 : u ≤ 2 := by dsimp only [u]; split_ifs <;> omega
  have hd2 : d ≤ 2 := by dsimp only [d]; split_ifs <;> omega
  have hud_out : r < q0 → u + d ≤ 2 := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hud_in : q0 ≤ r → u + d ≤ 2 + (r - q0) := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hscq : scP r q0 q1 + scP r q0 q2 = (3 * (d : ℤ) - 4) * ((r + 1 : ℕ) : ℤ) := by
    dsimp only [scP, d]; split_ifs <;> ring
  have hr' : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
      (if q0 ≤ r then 1 else 0) + u := by
    dsimp only [u]; omega
  have hscore_eq : ∀ a b, score a b = 15 * scA r b + 6 * scB r q0 + 8 * scP r a b +
      (3 * (d : ℤ) - 4) * ((r + 1 : ℕ) : ℤ) := fun a b => by
    dsimp only [score]; linarith
  rw [hscore_eq p0 p1, hscore_eq p1 p0]
  unfold scA scB scP cVal
  interval_cases d <;> (split_ifs at hr' ⊢ <;> omega)

private lemma cert_k2_l4_single_4a (r p0 p1 q0 q1 q2 q3 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0) +
              (if q2 ≤ r then 1 else 0) + (if q3 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (h01 : p0 ≠ p1) (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (h0q2 : p0 ≠ q2) (h1q2 : p1 ≠ q2)
    (h0q3 : p0 ≠ q3) (h1q3 : p1 ≠ q3)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hmin1 : r ≥ 1 → p0 = 1 ∨ p1 = 1)
    (h1q0_lt : p1 < q0)
    (hnotboth : ¬ (p0 ≤ r ∧ p1 ≤ r)) :
    20 * scA r p1 + 10 * scB r q0 + 15 * scP r p0 p1 +
      2 * scP r q0 q1 + 2 * scP r q0 q2 + 2 * scP r q0 q3 ≤ 0 := by
  let u : ℕ := (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0) + (if q3 ≤ r then 1 else 0)
  let d : ℕ := (if q0 < q1 then 1 else 0) + (if q0 < q2 then 1 else 0) + (if q0 < q3 then 1 else 0)
  have hu3 : u ≤ 3 := by dsimp only [u]; split_ifs <;> omega
  have hd3 : d ≤ 3 := by dsimp only [d]; split_ifs <;> omega
  have hud_out : r < q0 → u + d ≤ 3 := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hscq : 2 * scP r q0 q1 + 2 * scP r q0 q2 + 2 * scP r q0 q3 =
      2 * (3 * (d : ℤ) - 6) * ((r + 1 : ℕ) : ℤ) := by
    dsimp only [scP, d]; split_ifs <;> ring
  have hr' : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
      (if q0 ≤ r then 1 else 0) + u := by
    dsimp only [u]; omega
  have hlhs : 20 * scA r p1 + 10 * scB r q0 + 15 * scP r p0 p1 +
      2 * scP r q0 q1 + 2 * scP r q0 q2 + 2 * scP r q0 q3 =
      20 * scA r p1 + 10 * scB r q0 + 15 * scP r p0 p1 +
      2 * (3 * (d : ℤ) - 6) * ((r + 1 : ℕ) : ℤ) := by linarith
  rw [hlhs]
  unfold scA scB scP cVal
  interval_cases d <;> (split_ifs at hr' ⊢ <;> omega)

private lemma cert_k2_l4_single_4b (r p0 p1 q0 q1 q2 q3 : ℕ)
    (hr : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
              (if q0 ≤ r then 1 else 0) + (if q1 ≤ r then 1 else 0) +
              (if q2 ≤ r then 1 else 0) + (if q3 ≤ r then 1 else 0))
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (h01 : p0 ≠ p1) (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0)
    (h0q1 : p0 ≠ q1) (h1q1 : p1 ≠ q1) (h0q2 : p0 ≠ q2) (h1q2 : p1 ≠ q2)
    (h0q3 : p0 ≠ q3) (h1q3 : p1 ≠ q3)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (hmin1 : r ≥ 1 → p0 = 1 ∨ p1 = 1)
    (h0q0_lt : p0 < q0)
    (hnotboth : ¬ (p0 ≤ r ∧ p1 ≤ r)) :
    15 * scA r p1 + 6 * scB r q0 + 13 * scP r p0 p1 +
      scP r q0 q1 + scP r q0 q2 + scP r q0 q3 ≤ 0 := by
  let u : ℕ := (if q1 ≤ r then 1 else 0) + (if q2 ≤ r then 1 else 0) + (if q3 ≤ r then 1 else 0)
  let d : ℕ := (if q0 < q1 then 1 else 0) + (if q0 < q2 then 1 else 0) + (if q0 < q3 then 1 else 0)
  have hu3 : u ≤ 3 := by dsimp only [u]; split_ifs <;> omega
  have hd3 : d ≤ 3 := by dsimp only [d]; split_ifs <;> omega
  have hud_out : r < q0 → u + d ≤ 3 := by intro h; dsimp only [u, d]; split_ifs <;> omega
  have hscq : scP r q0 q1 + scP r q0 q2 + scP r q0 q3 =
      (3 * (d : ℤ) - 6) * ((r + 1 : ℕ) : ℤ) := by
    dsimp only [scP, d]; split_ifs <;> ring
  have hr' : r = (if p0 ≤ r then 1 else 0) + (if p1 ≤ r then 1 else 0) +
      (if q0 ≤ r then 1 else 0) + u := by
    dsimp only [u]; omega
  have hlhs : 15 * scA r p1 + 6 * scB r q0 + 13 * scP r p0 p1 +
      scP r q0 q1 + scP r q0 q2 + scP r q0 q3 =
      15 * scA r p1 + 6 * scB r q0 + 13 * scP r p0 p1 +
      (3 * (d : ℤ) - 6) * ((r + 1 : ℕ) : ℤ) := by linarith
  rw [hlhs]
  unfold scA scB scP cVal
  interval_cases d <;> (split_ifs at hr' ⊢ <;> omega)

private lemma cert_k2_l4_s0_4a (p0 p1 q0 q1 q2 q3 : ℕ)
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp0le : p0 ≤ 2) (hp1le : p1 ≤ 2) (h01 : p0 ≠ p1)
    (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) :
    let score (a b : ℕ) : ℤ :=
      20 * scA 2 b + 10 * scB 2 q0 + 15 * scP 2 a b +
        2 * scP 2 q0 q1 + 2 * scP 2 q0 q2 + 2 * scP 2 q0 q3
    score p0 p1 + score p1 p0 ≤ 0 := by
  intro score
  dsimp only [score]
  unfold scA scB scP cVal
  split_ifs <;> omega

private lemma cert_k2_l4_s0_4b (p0 p1 q0 q1 q2 q3 : ℕ)
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp0le : p0 ≤ 2) (hp1le : p1 ≤ 2) (h01 : p0 ≠ p1)
    (h0q0 : p0 ≠ q0) (h1q0 : p1 ≠ q0) :
    let score (a b : ℕ) : ℤ :=
      15 * scA 2 b + 6 * scB 2 q0 + 13 * scP 2 a b +
        scP 2 q0 q1 + scP 2 q0 q2 + scP 2 q0 q3
    score p0 p1 + score p1 p0 ≤ 0 := by
  intro score
  dsimp only [score]
  unfold scA scB scP cVal
  split_ifs <;> omega

private lemma cert_chain_c0_4a (s t hq0 cnt : ℕ)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (ht : t ≤ s) (hq0_ge : 2 ≤ hq0)
    (h4a_t : hq0 ≤ s + 1 → t + 2 ≤ hq0)
    (hcnt_le : cnt ≤ 3)
    (hcnt_in : hq0 ≤ s + 1 → cnt ≤ 3 - (hq0 - 2))
    (hcnt_out : s + 1 < hq0 → s + cnt ≤ 3) :
    let r := s + 2
    let pairTerm : ℤ := 2 * ((cnt : ℤ) * (r + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * (r + 1)))
    (∑ j ∈ Finset.range (t + 2),
      let p1 := j + 1
      let p0 := if j = 0 then 2 else 1
      let pq0 := if hq0 ≤ j then hq0 else hq0 + 1
      20 * scA r p1 + 10 * scB r pq0 + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  dsimp only
  by_cases hbig : s + 1 < hq0
  · have hc : s + cnt ≤ 3 := hcnt_out hbig
    have hsum : ∀ j ∈ Finset.range (t + 2),
        scB (s + 2) (if hq0 ≤ j then hq0 else hq0 + 1) = ((s + 2 + 1 : ℕ) : ℤ) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      unfold scB cVal
      rw [if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [hsum j hj]]
    exact cert_chain_c0_4a_big s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  · have hqle : hq0 ≤ s + 1 := by omega
    exact cert_chain_c0_4a_small s (Finset.mem_Icc.mpr ⟨hs1, hs4⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      hq0 (Finset.mem_Icc.mpr ⟨hq0_ge, hqle⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt_in hqle⟩) (h4a_t hqle)

private lemma cert_chain_c1_4a (s t hq0 cnt : ℕ)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (ht : t ≤ s) (hq0_ge : 2 ≤ hq0)
    (hcnt_le : cnt ≤ 3)
    (hcnt_in : hq0 ≤ s + 1 → cnt ≤ 3 - (hq0 - 2))
    (hcnt_out : s + 1 < hq0 → s + cnt ≤ 3) :
    let r := s + 2
    let pairTerm : ℤ := 2 * ((cnt : ℤ) * (r + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * (r + 1)))
    (∑ j ∈ Finset.range (t + 2),
      let p0 := j + 1
      let p1 := if j = 0 then 2 else 1
      let pq0 := if hq0 ≤ j then hq0 else hq0 + 1
      20 * scA r p1 + 10 * scB r pq0 + 15 * scP r p0 p1 + pairTerm) ≤ 0 := by
  dsimp only
  by_cases hbig : s + 1 < hq0
  · have hc : s + cnt ≤ 3 := hcnt_out hbig
    have hsum : ∀ j ∈ Finset.range (t + 2),
        scB (s + 2) (if hq0 ≤ j then hq0 else hq0 + 1) = ((s + 2 + 1 : ℕ) : ℤ) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      unfold scB cVal
      rw [if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [hsum j hj]]
    exact cert_chain_c1_4a_big s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  · have hqle : hq0 ≤ s + 1 := by omega
    exact cert_chain_c1_4a_small s (Finset.mem_Icc.mpr ⟨hs1, hs4⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      hq0 (Finset.mem_Icc.mpr ⟨hq0_ge, hqle⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt_in hqle⟩)

private lemma cert_chain_c0_4b (s t hq0 cnt : ℕ)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (ht : t ≤ s) (hq0_ge : 2 ≤ hq0)
    (h4b_t : hq0 ≤ s + 1 → t + 2 ≠ hq0)
    (hcnt_le : cnt ≤ 3)
    (hcnt_in : hq0 ≤ s + 1 → cnt ≤ 3 - (hq0 - 2))
    (hcnt_out : s + 1 < hq0 → s + cnt ≤ 3) :
    let r := s + 2
    let pairTerm : ℤ := ((cnt : ℤ) * (r + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * (r + 1)))
    (∑ j ∈ Finset.range (t + 2),
      let p1 := j + 1
      let p0 := if j = 0 then 2 else 1
      let pq0 := if hq0 ≤ j then hq0 else hq0 + 1
      15 * scA r p1 + 6 * scB r pq0 + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  dsimp only
  by_cases hbig : s + 1 < hq0
  · have hc : s + cnt ≤ 3 := hcnt_out hbig
    have hsum : ∀ j ∈ Finset.range (t + 2),
        scB (s + 2) (if hq0 ≤ j then hq0 else hq0 + 1) = ((s + 2 + 1 : ℕ) : ℤ) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      unfold scB cVal
      rw [if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [hsum j hj]]
    exact cert_chain_c0_4b_big s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  · have hqle : hq0 ≤ s + 1 := by omega
    exact cert_chain_c0_4b_small s (Finset.mem_Icc.mpr ⟨hs1, hs4⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      hq0 (Finset.mem_Icc.mpr ⟨hq0_ge, hqle⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt_in hqle⟩) (h4b_t hqle)

private lemma cert_chain_c1_4b (s t hq0 cnt : ℕ)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (ht : t ≤ s) (hq0_ge : 2 ≤ hq0)
    (h4b_t : hq0 ≤ s + 1 → t + 2 ≤ hq0)
    (hcnt_le : cnt ≤ 3)
    (hcnt_in : hq0 ≤ s + 1 → cnt ≤ 3 - (hq0 - 2))
    (hcnt_out : s + 1 < hq0 → s + cnt ≤ 3) :
    let r := s + 2
    let pairTerm : ℤ := ((cnt : ℤ) * (r + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * (r + 1)))
    (∑ j ∈ Finset.range (t + 2),
      let p0 := j + 1
      let p1 := if j = 0 then 2 else 1
      let pq0 := if hq0 ≤ j then hq0 else hq0 + 1
      15 * scA r p1 + 6 * scB r pq0 + 13 * scP r p0 p1 + pairTerm) ≤ 0 := by
  dsimp only
  by_cases hbig : s + 1 < hq0
  · have hc : s + cnt ≤ 3 := hcnt_out hbig
    have hsum : ∀ j ∈ Finset.range (t + 2),
        scB (s + 2) (if hq0 ≤ j then hq0 else hq0 + 1) = ((s + 2 + 1 : ℕ) : ℤ) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
      unfold scB cVal
      rw [if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [hsum j hj]]
    exact cert_chain_c1_4b_big s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  · have hqle : hq0 ≤ s + 1 := by omega
    exact cert_chain_c1_4b_small s (Finset.mem_Icc.mpr ⟨hs1, hs4⟩)
      t (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht⟩)
      hq0 (Finset.mem_Icc.mpr ⟨hq0_ge, hqle⟩)
      cnt (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt_in hqle⟩) (h4b_t hqle)

/- ### Part 5: Sorting a finite set by a strict total order `prec` -/

private lemma exists_sorted_list {α : Type*} (R : α → α → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (S : Finset α) :
    ∃ L : List α, L.length = S.card ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → R L[i] L[j] := by
  induction S using Finset.induction with
  | empty => exact ⟨[], by simp, List.nodup_nil, by simp, fun i j hi => by simp at hi⟩
  | @insert a s ha ih =>
    obtain ⟨L, hlen, hnd, hmem, hord⟩ := ih
    have h_ins : ∀ (M : List α), M.Nodup → a ∉ M →
        (∀ i j (hi : i < M.length) (hj : j < M.length), i < j → R M[i] M[j]) →
        ∃ M' : List α, M'.length = M.length + 1 ∧ M'.Nodup ∧
          (∀ x, x ∈ M' ↔ x = a ∨ x ∈ M) ∧
          ∀ i j (hi : i < M'.length) (hj : j < M'.length), i < j → R M'[i] M'[j] := by
      intro M
      induction M with
      | nil =>
        intro _ _ _
        refine ⟨[a], rfl, List.nodup_singleton a, by simp, ?_⟩
        intro i j hi hj hij; simp at hi hj; omega
      | cons b t ihM =>
        intro hndM haM hordM
        have hab : a ≠ b := fun h => haM (by simp [h])
        rcases htot a b hab with hRab | hRba
        · refine ⟨a :: b :: t, by simp, List.nodup_cons.mpr ⟨haM, hndM⟩, by simp, ?_⟩
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              cases j' with
              | zero => simpa using hRab
              | succ j'' =>
                have hlen_bt : j'' + 1 < (b :: t).length := by simpa using hj
                have hbt : R b ((b :: t)[j'' + 1]) :=
                  hordM 0 (j'' + 1) (by simp) hlen_bt (by omega)
                exact htrans a b _ hRab hbt
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hordM i' j' (by simpa using hi) (by simpa using hj) (by omega)
        · have hnd_t : t.Nodup := (List.nodup_cons.mp hndM).2
          have ha_t : a ∉ t := fun h => haM (List.mem_cons_of_mem b h)
          have hord_t : ∀ i j (hi : i < t.length) (hj : j < t.length), i < j → R t[i] t[j] :=
            fun i j hi hj hij => hordM (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
          obtain ⟨t', hlen', hnd', hmem', hord'⟩ := ihM hnd_t ha_t hord_t
          have hb_not_t' : b ∉ t' := by
            rw [hmem']; push Not
            exact ⟨hab.symm, (List.nodup_cons.mp hndM).1⟩
          refine ⟨b :: t', by simp [hlen'], List.nodup_cons.mpr ⟨hb_not_t', hnd'⟩, ?_, ?_⟩
          · intro x; simp only [List.mem_cons, hmem']; tauto
          · intro i j hi hj hij
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                have hxj : t'[j']'(by simpa using hj) ∈ t' := List.getElem_mem _
                rcases (hmem' _).mp hxj with heq | hxt
                · simpa [heq] using hRba
                · obtain ⟨k, hk, htk⟩ := List.getElem_of_mem hxt
                  have hbk := hordM 0 (k + 1) (by simp) (by simp [hk]) (by omega)
                  simpa [htk] using hbk
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                exact hord' i' j' (by simpa using hi) (by simpa using hj) (by omega)
    have haL : a ∉ L := fun h => ha ((hmem a).mp h)
    obtain ⟨L', hlen', hnd', hmem', hord'⟩ := h_ins L hnd haL hord
    refine ⟨L', ?_, hnd', ?_, hord'⟩
    · rw [hlen', hlen, Finset.card_insert_of_notMem ha]
    · intro x; simp [hmem', hmem]

/- ### Part 6: Second-level Deletion/Insertion for Case k = 2, l = 4 -/

private lemma sum_k2_l4_chain {P : Type} [Fintype P] [PartialOrder P]
    (m : P) (hm : ∀ y : P, ¬ y < m)
    (a₀ a₁ b₀ b₁ b₂ b₃ : {x : P // x ≠ m})
    (hmin_not_m : ∀ x : {x : P // x ≠ m}, ¬ m < x.1 → (∀ y : {x : P // x ≠ m}, ¬ y < x) → x = a₀ ∨ x = a₁)
    (hI_eq : ∀ x : {x : P // x ≠ m}, ¬ m < x.1 → x = a₀ ∨ x = a₁ ∨ x = b₀ ∨ x = b₁ ∨ x = b₂ ∨ x = b₃)
    (ha0_min : ∀ y : {x : P // x ≠ m}, ¬ y < a₀)
    (ha1_min : ∀ y : {x : P // x ≠ m}, ¬ y < a₁)
    (hnd_all : a₀ ≠ a₁ ∧ a₀ ≠ b₀ ∧ a₀ ≠ b₁ ∧ a₀ ≠ b₂ ∧ a₀ ≠ b₃ ∧
               a₁ ≠ b₀ ∧ a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ b₃ ∧
               b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₀ ≠ b₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃)
    (h_not_m : ¬ m < a₀.1 ∧ ¬ m < a₁.1 ∧ ¬ m < b₀.1 ∧ ¬ m < b₁.1 ∧ ¬ m < b₂.1 ∧ ¬ m < b₃.1)
    (G_fin : Finset ({x : P // x ≠ m} →o ℕ))
    (hG : ∀ g, g ∈ G_fin ↔ Set.range g = Set.Icc 1 (Fintype.card {x : P // x ≠ m}))
    (cA cB c01 cP : ℤ)
    (hmode : (a₁ < b₀ ∧ cA = 20 ∧ cB = 10 ∧ c01 = 15 ∧ cP = 2) ∨
             (¬ a₁ < b₀ ∧ a₀ < b₀ ∧ cA = 15 ∧ cB = 6 ∧ c01 = 13 ∧ cP = 1)) :
    ∑ g ∈ G_fin,
      (let r := rankCap m g
       cA * scA r (g a₁) + cB * scB r (g b₀) + c01 * scP r (g a₀) (g a₁) +
       cP * scP r (g b₀) (g b₁) + cP * scP r (g b₀) (g b₂) + cP * scP r (g b₀) (g b₃)) ≤ 0 := by
  let Q := {x : P // x ≠ m}
  let score : (Q →o ℕ) → ℤ := fun g =>
    let r := rankCap m g
    cA * scA r (g a₁) + cB * scB r (g b₀) + c01 * scP r (g a₀) (g a₁) +
    cP * scP r (g b₀) (g b₁) + cP * scP r (g b₀) (g b₂) + cP * scP r (g b₀) (g b₃)
  change ∑ g ∈ G_fin, score g ≤ 0
  have hr_eq_sum : ∀ g ∈ G_fin,
      rankCap m g = (if g a₀ ≤ rankCap m g then 1 else 0) + (if g a₁ ≤ rankCap m g then 1 else 0) +
                    (if g b₀ ≤ rankCap m g then 1 else 0) + (if g b₁ ≤ rankCap m g then 1 else 0) +
                    (if g b₂ ≤ rankCap m g then 1 else 0) + (if g b₃ ≤ rankCap m g then 1 else 0) := by
    intro g hg
    let S6 : Finset Q := {a₀, a₁, b₀, b₁, b₂, b₃}
    have hS6 : ∀ x : Q, ¬ m < x.1 → x ∈ S6 := fun x hx => by
      rcases hI_eq x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S6]
    conv_lhs => rw [rankCap_eq_card_filter_incomp m hm g ((hG g).mp hg) S6 hS6, Finset.card_filter]
    have hnot5 : b₂ ∉ ({b₃} : Finset Q) := by simp [hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have hnot4 : b₁ ∉ ({b₂, b₃} : Finset Q) := by
      simp [hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hnot3 : b₀ ∉ ({b₁, b₂, b₃} : Finset Q) := by
      simp [hnd_all.2.2.2.2.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.2.2.2.2.2.1]
    have hnot2 : a₁ ∉ ({b₀, b₁, b₂, b₃} : Finset Q) := by
      simp [hnd_all.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.2.1, hnd_all.2.2.2.2.2.2.2.2.1]
    have hnot1 : a₀ ∉ ({a₁, b₀, b₁, b₂, b₃} : Finset Q) := by
      simp [hnd_all.1, hnd_all.2.1, hnd_all.2.2.1, hnd_all.2.2.2.1, hnd_all.2.2.2.2.1]
    dsimp only [S6]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
        Finset.sum_insert hnot4, Finset.sum_insert hnot5, Finset.sum_singleton]
    omega
  have hr_le6 : ∀ g ∈ G_fin, rankCap m g ≤ 6 := fun g hg => by
    have := hr_eq_sum g hg; split_ifs at this <;> omega
  have hmin1 : ∀ g ∈ G_fin, 1 ≤ rankCap m g → g a₀ = 1 ∨ g a₁ = 1 := by
    intro g hg hr1
    have hrg := (hG g).mp hg
    have hcardQ : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨a₀⟩
    obtain ⟨x, hx⟩ := exists_elem_of_rank hrg le_rfl hcardQ
    have hnm : ¬ m < x.1 := fun hlt => lt_irrefl _ ((rankCap_spec m hrg x).mpr (by omega) x hlt)
    rcases hmin_not_m x hnm (rank_one_minimal hrg hx) with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  let S_single := G_fin.filter (fun g => ¬ (g a₀ ≤ rankCap m g ∧ g a₁ ≤ rankCap m g))
  let S_both := G_fin.filter (fun g => g a₀ ≤ rankCap m g ∧ g a₁ ≤ rankCap m g)
  let S_empty := S_both.filter (fun g => rankCap m g ≤ 2)
  let S_ge3 := S_both.filter (fun g => 3 ≤ rankCap m g)
  let isC0 : (Q →o ℕ) → Prop := fun g =>
    ∃ x : Q, x ≠ a₀ ∧ x ≠ a₁ ∧ (∀ y : Q, y ≠ a₀ → y ≠ a₁ → g x ≤ g y) ∧ a₀ < x
  let S_c0 := S_ge3.filter isC0
  let S_c1 := S_ge3.filter (fun g => ¬ isC0 g)
  have hsum_split : ∑ g ∈ G_fin, score g =
      ∑ g ∈ S_single, score g + ∑ g ∈ S_empty, score g +
      ∑ g ∈ S_c0, score g + ∑ g ∈ S_c1, score g := by
    have h1 : ∑ g ∈ G_fin, score g = ∑ g ∈ S_both, score g + ∑ g ∈ S_single, score g := by
      rw [← Finset.sum_filter_add_sum_filter_not G_fin
        (fun g => g a₀ ≤ rankCap m g ∧ g a₁ ≤ rankCap m g) score]
    have h2 : ∑ g ∈ S_both, score g = ∑ g ∈ S_empty, score g + ∑ g ∈ S_ge3, score g := by
      have : S_ge3 = S_both.filter (fun g => ¬ rankCap m g ≤ 2) := by
        ext g; simp only [S_ge3, Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [this, Finset.sum_filter_add_sum_filter_not]
    have h3 : ∑ g ∈ S_ge3, score g = ∑ g ∈ S_c0, score g + ∑ g ∈ S_c1, score g := by
      rw [Finset.sum_filter_add_sum_filter_not]
    linarith
  rw [hsum_split]
  -- 1. S_single ≤ 0 pointwise
  have hS_single : ∑ g ∈ S_single, score g ≤ 0 := by
    apply Finset.sum_nonpos
    intro g hg
    have hgG : g ∈ G_fin := (Finset.mem_filter.mp hg).1
    have hnb : ¬ (g a₀ ≤ rankCap m g ∧ g a₁ ≤ rankCap m g) := (Finset.mem_filter.mp hg).2
    have hrg := (hG g).mp hgG
    have hinj := linExt_injective hrg
    have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (hinj h)
    rcases hmode with ⟨ha1b0, rfl, rfl, rfl, rfl⟩ | ⟨_, ha0b0, rfl, rfl, rfl, rfl⟩
    · exact cert_k2_l4_single_4a (rankCap m g) (g a₀) (g a₁) (g b₀) (g b₁) (g b₂) (g b₃)
        (hr_eq_sum g hgG) (linExt_mem_Icc hrg a₀).1 (linExt_mem_Icc hrg a₁).1
        (linExt_mem_Icc hrg b₀).1 (linExt_mem_Icc hrg b₁).1
        (linExt_mem_Icc hrg b₂).1 (linExt_mem_Icc hrg b₃).1
        (hne _ _ hnd_all.1) (hne _ _ hnd_all.2.1) (hne _ _ hnd_all.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (hmin1 g hgG) (linExt_strictMono hrg ha1b0) hnb
    · simpa only [score, one_mul] using cert_k2_l4_single_4b (rankCap m g) (g a₀) (g a₁) (g b₀) (g b₁) (g b₂) (g b₃)
        (hr_eq_sum g hgG) (linExt_mem_Icc hrg a₀).1 (linExt_mem_Icc hrg a₁).1
        (linExt_mem_Icc hrg b₀).1 (linExt_mem_Icc hrg b₁).1
        (linExt_mem_Icc hrg b₂).1 (linExt_mem_Icc hrg b₃).1
        (hne _ _ hnd_all.1) (hne _ _ hnd_all.2.1) (hne _ _ hnd_all.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (hne _ _ hnd_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        (hmin1 g hgG) (linExt_strictMono hrg ha0b0) hnb
  -- 2. S_empty ≤ 0 via adjSwap a₀ a₁
  have hab_incomp : ¬ a₀ ≤ a₁ ∧ ¬ a₁ ≤ a₀ :=
    ⟨fun h => ha1_min a₀ (lt_of_le_of_ne h hnd_all.1),
     fun h => ha0_min a₁ (lt_of_le_of_ne h hnd_all.1.symm)⟩
  have hS_empty : ∑ g ∈ S_empty, score g ≤ 0 := by
    have h2sum : 2 * ∑ g ∈ S_empty, score g =
        ∑ g ∈ S_empty.attach, (score g.1 + score (adjSwap a₀ a₁ hab_incomp g.1
          ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1))) := by
      have hbij : ∑ g ∈ S_empty.attach,
          score (adjSwap a₀ a₁ hab_incomp g.1
            ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1)) =
          ∑ g ∈ S_empty, score g := by
        refine Finset.sum_bij (fun g _ => adjSwap a₀ a₁ hab_incomp g.1
            ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1)) ?_ ?_ ?_ ?_
        · intro ⟨g, hg⟩ _
          have hgB := (Finset.mem_filter.mp hg).1
          have hr2 := (Finset.mem_filter.mp hg).2
          have hgG := (Finset.mem_filter.mp hgB).1
          have hboth := (Finset.mem_filter.mp hgB).2
          have hrg := (hG g).mp hgG
          have hr_eq := adjSwap_rankCap m a₀ a₁ hab_incomp h_not_m.1 h_not_m.2.1 g hrg
          have h12 : g a₀ + 1 = g a₁ ∨ g a₁ + 1 = g a₀ := by
            have := (linExt_mem_Icc hrg a₀).1
            have := (linExt_mem_Icc hrg a₁).1
            have : g a₀ ≤ rankCap m g := hboth.1
            have : g a₁ ≤ rankCap m g := hboth.2
            have : rankCap m g ≤ 2 := hr2
            have : g a₀ ≠ g a₁ := fun h => hnd_all.1 (linExt_injective hrg h)
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hG _).mpr (adjSwap_range a₀ a₁ hab_incomp g hrg), ?_⟩, ?_⟩
          · rw [hr_eq, adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12 a₀,
                adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12 a₁,
                if_pos rfl, if_neg hnd_all.1.symm, if_pos rfl]
            exact ⟨hboth.2, hboth.1⟩
          · rw [hr_eq]; exact hr2
        · intro ⟨g₁, hg₁⟩ _ ⟨g₂, hg₂⟩ _ heq
          have h1 := adjSwap_invol a₀ a₁ hab_incomp g₁ ((hG g₁).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).1)
          have h2 := adjSwap_invol a₀ a₁ hab_incomp g₂ ((hG g₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).1)
          have hge : g₁ = g₂ := by
            rw [← h1, ← h2]
            congr 1
          exact Subtype.ext hge
        · intro g hg
          have hgB := (Finset.mem_filter.mp hg).1
          have hr2 := (Finset.mem_filter.mp hg).2
          have hgG := (Finset.mem_filter.mp hgB).1
          have hboth := (Finset.mem_filter.mp hgB).2
          have hrg := (hG g).mp hgG
          let g' := adjSwap a₀ a₁ hab_incomp g hrg
          have hg'G : g' ∈ G_fin := (hG _).mpr (adjSwap_range a₀ a₁ hab_incomp g hrg)
          have hr_eq := adjSwap_rankCap m a₀ a₁ hab_incomp h_not_m.1 h_not_m.2.1 g hrg
          have h12 : g a₀ + 1 = g a₁ ∨ g a₁ + 1 = g a₀ := by
            have := (linExt_mem_Icc hrg a₀).1
            have := (linExt_mem_Icc hrg a₁).1
            have : g a₀ ≤ rankCap m g := hboth.1
            have : g a₁ ≤ rankCap m g := hboth.2
            have : rankCap m g ≤ 2 := hr2
            have : g a₀ ≠ g a₁ := fun h => hnd_all.1 (linExt_injective hrg h)
            omega
          have hg'E : g' ∈ S_empty := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg'G, ?_⟩, ?_⟩
            · rw [hr_eq]
              dsimp only [g']
              rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12 a₀,
                  adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12 a₁,
                  if_pos rfl, if_neg hnd_all.1.symm, if_pos rfl]
              exact ⟨hboth.2, hboth.1⟩
            · rw [hr_eq]; exact hr2
          exact ⟨⟨g', hg'E⟩, Finset.mem_attach _ _, adjSwap_invol a₀ a₁ hab_incomp g hrg⟩
        · intro _ _; rfl
      calc 2 * ∑ g ∈ S_empty, score g
          = ∑ g ∈ S_empty, score g + ∑ g ∈ S_empty, score g := by ring
        _ = ∑ g ∈ S_empty.attach, score g.1 +
            ∑ g ∈ S_empty.attach, score (adjSwap a₀ a₁ hab_incomp g.1
              ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1)) := by
            rw [Finset.sum_attach (s := S_empty) (f := score), hbij]
        _ = ∑ g ∈ S_empty.attach, (score g.1 + score (adjSwap a₀ a₁ hab_incomp g.1
              ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1))) := by
            rw [← Finset.sum_add_distrib]
    have hle0 : ∑ g ∈ S_empty.attach, (score g.1 + score (adjSwap a₀ a₁ hab_incomp g.1
        ((hG g.1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).1))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro ⟨g, hg⟩ _
      have hgB := (Finset.mem_filter.mp hg).1
      have hr2 := (Finset.mem_filter.mp hg).2
      have hgG := (Finset.mem_filter.mp hgB).1
      have hboth := (Finset.mem_filter.mp hgB).2
      have hrg := (hG g).mp hgG
      have hinj := linExt_injective hrg
      have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (hinj h)
      have hr_eq2 : rankCap m g = 2 := by
        have := (linExt_mem_Icc hrg a₀).1; have := (linExt_mem_Icc hrg a₁).1
        have := hboth.1; have := hboth.2
        have := hne _ _ hnd_all.1; omega
      have h12 : g a₀ + 1 = g a₁ ∨ g a₁ + 1 = g a₀ := by
        have := (linExt_mem_Icc hrg a₀).1; have := (linExt_mem_Icc hrg a₁).1
        have := hboth.1; have := hboth.2
        have := hne _ _ hnd_all.1; omega
      have hr_sw : rankCap m (adjSwap a₀ a₁ hab_incomp g hrg) = 2 := by
        rw [adjSwap_rankCap m a₀ a₁ hab_incomp h_not_m.1 h_not_m.2.1 g hrg, hr_eq2]
      have hsw_a0 : adjSwap a₀ a₁ hab_incomp g hrg a₀ = g a₁ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_pos rfl]
      have hsw_a1 : adjSwap a₀ a₁ hab_incomp g hrg a₁ = g a₀ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_neg hnd_all.1.symm, if_pos rfl]
      have hsw_b0 : adjSwap a₀ a₁ hab_incomp g hrg b₀ = g b₀ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_neg hnd_all.2.1.symm, if_neg hnd_all.2.2.2.2.2.1.symm]
      have hsw_b1 : adjSwap a₀ a₁ hab_incomp g hrg b₁ = g b₁ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_neg hnd_all.2.2.1.symm, if_neg hnd_all.2.2.2.2.2.2.1.symm]
      have hsw_b2 : adjSwap a₀ a₁ hab_incomp g hrg b₂ = g b₂ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_neg hnd_all.2.2.2.1.symm, if_neg hnd_all.2.2.2.2.2.2.2.1.symm]
      have hsw_b3 : adjSwap a₀ a₁ hab_incomp g hrg b₃ = g b₃ := by
        rw [adjSwap_apply_of_adj a₀ a₁ hab_incomp g hrg h12, if_neg hnd_all.2.2.2.2.1.symm, if_neg hnd_all.2.2.2.2.2.2.2.2.1.symm]
      dsimp only [score]
      rw [hr_sw, hsw_a0, hsw_a1, hsw_b0, hsw_b1, hsw_b2, hsw_b3, hr_eq2]
      rcases hmode with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl, rfl⟩
      · exact cert_k2_l4_s0_4a (g a₀) (g a₁) (g b₀) (g b₁) (g b₂) (g b₃)
          (linExt_mem_Icc hrg a₀).1 (linExt_mem_Icc hrg a₁).1 (by omega) (by omega)
          (hne _ _ hnd_all.1) (hne _ _ hnd_all.2.1) (hne _ _ hnd_all.2.2.2.2.2.1)
      · simpa only [one_mul] using cert_k2_l4_s0_4b (g a₀) (g a₁) (g b₀) (g b₁) (g b₂) (g b₃)
          (linExt_mem_Icc hrg a₀).1 (linExt_mem_Icc hrg a₁).1 (by omega) (by omega)
          (hne _ _ hnd_all.1) (hne _ _ hnd_all.2.1) (hne _ _ hnd_all.2.2.2.2.2.1)
    linarith
  -- 3. S_c0 ≤ 0 via delMin a₁ / insMin a₁
  have hS_c0 : ∑ g ∈ S_c0, score g ≤ 0 := by
    let Q1 := {x : Q // x ≠ a₁}
    letI : Fintype Q1 := @Subtype.fintype Q (fun x => x ≠ a₁)
      (fun a => @instDecidableNot (a = a₁) (Classical.propDecidable (a = a₁))) _
    obtain ⟨H1_fin, hH1⟩ := linExt_finset_exists Q1
    have hfib := sum_linExt_fiber a₁ ha1_min G_fin hG H1_fin hH1 (fun g => if g ∈ S_c0 then score g else 0)
    have hsub_c0 : S_c0 ⊆ G_fin := fun g hg =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1
    have hleft : ∑ g ∈ G_fin, (if g ∈ S_c0 then score g else 0) = ∑ g ∈ S_c0, score g := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_c0]
    rw [← hleft, hfib]
    apply Finset.sum_nonpos
    intro ⟨h, hh⟩ _
    have hrh := (hH1 h).mp hh
    have hinjh := linExt_injective hrh
    let a0' : Q1 := ⟨a₀, hnd_all.1⟩
    let b0' : Q1 := ⟨b₀, hnd_all.2.2.2.2.2.1.symm⟩
    let b1' : Q1 := ⟨b₁, hnd_all.2.2.2.2.2.2.1.symm⟩
    let b2' : Q1 := ⟨b₂, hnd_all.2.2.2.2.2.2.2.1.symm⟩
    let b3' : Q1 := ⟨b₃, hnd_all.2.2.2.2.2.2.2.2.1.symm⟩
    by_cases hex : ∃ j : Fin (rankCap a₁ h + 1), insMin a₁ ha1_min h hrh j ∈ S_c0
    · obtain ⟨j₀, hj₀⟩ := hex
      let g₀ := insMin a₁ ha1_min h hrh j₀
      have hg₀_ge3 : g₀ ∈ S_ge3 := (Finset.mem_filter.mp hj₀).1
      have hg₀_c0 : isC0 g₀ := (Finset.mem_filter.mp hj₀).2
      have hg₀_both : g₀ ∈ S_both := (Finset.mem_filter.mp hg₀_ge3).1
      have hg₀_r3 : 3 ≤ rankCap m g₀ := (Finset.mem_filter.mp hg₀_ge3).2
      have hg₀_G : g₀ ∈ G_fin := (Finset.mem_filter.mp hg₀_both).1
      have hg₀_a : g₀ a₀ ≤ rankCap m g₀ ∧ g₀ a₁ ≤ rankCap m g₀ := (Finset.mem_filter.mp hg₀_both).2
      have hrg₀ : Set.range g₀ = Set.Icc 1 (Fintype.card Q) := (hG g₀).mp hg₀_G
      let cap_m_h : ℕ := (Finset.univ.filter (fun x : Q1 => ∀ y : Q1, m < y.1.1 → h x < h y)).card
      have hcap_spec_h : ∀ x : Q1, (∀ y : Q1, m < y.1.1 → h x < h y) ↔ h x ≤ cap_m_h := by
        intro x
        let U : Finset Q1 := Finset.univ.filter (fun z => ∀ y : Q1, m < y.1.1 → h z < h y)
        have hdown : ∀ z ∈ U, ∀ w : Q1, h w ≤ h z → w ∈ U := by
          intro z hz w hwz
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro y hy; exact lt_of_le_of_lt hwz (hz y hy)
        have himg : U.image h = Finset.Icc 1 cap_m_h := by
          have hsub : U.image h ⊆ Finset.Icc 1 (Fintype.card Q1) := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨z, -, rfl⟩
            exact Finset.mem_Icc.mpr (linExt_mem_Icc hrh z)
          have hdownI : ∀ k ∈ U.image h, ∀ i, 1 ≤ i → i ≤ k → i ∈ U.image h := by
            intro k hk i hi1 hik
            rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
            obtain ⟨w, rfl⟩ := exists_elem_of_rank hrh hi1 (hik.trans (linExt_mem_Icc hrh z).2)
            exact Finset.mem_image.mpr ⟨w, hdown z hz w hik, rfl⟩
          have hci : (U.image h).card = cap_m_h := Finset.card_image_of_injective _ hinjh
          ext k; simp only [Finset.mem_Icc]; constructor
          · intro hk
            refine ⟨(Finset.mem_Icc.mp (hsub hk)).1, ?_⟩
            by_contra hgt; push Not at hgt
            have := Finset.card_le_card (show Finset.Icc 1 k ⊆ U.image h from fun i hi =>
              hdownI k hk i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
            rw [Nat.card_Icc, hci] at this; omega
          · rintro ⟨hk1, hkr⟩
            by_contra hkNot
            have := Finset.card_le_card (show U.image h ⊆ Finset.Icc 1 (k - 1) from fun i hi => by
              refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hi)).1, ?_⟩
              by_contra hige; push Not at hige
              exact hkNot (hdownI i hi k hk1 (by omega)))
            rw [Nat.card_Icc, hci] at this; omega
        constructor
        · intro hx
          have hmem : h x ∈ U.image h := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [himg] at hmem; exact (Finset.mem_Icc.mp hmem).2
        · intro hle
          have hmem : h x ∈ U.image h := by rw [himg]; exact Finset.mem_Icc.mpr ⟨(linExt_mem_Icc hrh x).1, hle⟩
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hhz⟩
          have : z = x := hinjh hhz; subst this
          exact (Finset.mem_filter.mp hz).2
      have hins_mem_iff : ∀ j : Fin (rankCap a₁ h + 1),
          (insMin a₁ ha1_min h hrh j a₁ ≤ rankCap m (insMin a₁ ha1_min h hrh j)) ↔ j.1 ≤ cap_m_h := by
        intro j
        let gj := insMin a₁ ha1_min h hrh j
        have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₁ ha1_min h hrh j
        rw [← rankCap_spec m hrgj a₁]
        constructor
        · intro hlt_all
          by_contra hgt; push Not at hgt
          have hle_card : cap_m_h + 1 ≤ Fintype.card Q1 := by
            have : rankCap a₁ h ≤ Fintype.card Q1 := Finset.card_le_univ _
            omega
          obtain ⟨y, hy⟩ := exists_elem_of_rank hrh (by omega) hle_card
          have hmy : m < y.1.1 := by
            by_contra hnot
            have hle : h y ≤ cap_m_h := (hcap_spec_h y).mp fun z hz => by
              by_contra hge; push Not at hge
              have hlt : h z < h y := lt_of_le_of_ne hge (fun heq => hnot (hinjh heq ▸ hz))
              exact lt_irrefl _ ((hcap_spec_h z).mpr (by omega) z hz)
            omega
          have hgj_lt := hlt_all y.1 hmy
          have hlt2 := (insMin_lt_m_iff a₁ ha1_min h hrh j y).mpr (by omega)
          exact lt_asymm hgj_lt hlt2
        · intro hjle y hy
          have hyne : y ≠ a₁ := fun he => h_not_m.2.1 (he ▸ hy)
          have hlt_y : cap_m_h < h ⟨y, hyne⟩ := by
            by_contra hle; push Not at hle
            exact lt_irrefl _ ((hcap_spec_h ⟨y, hyne⟩).mpr hle ⟨y, hyne⟩ hy)
          rw [insMin_apply, insMin_apply, dif_pos rfl, dif_neg hyne, if_neg (by omega)]
          omega
      have hins_rankCap : ∀ j : Fin (rankCap a₁ h + 1), j.1 ≤ cap_m_h →
          rankCap m (insMin a₁ ha1_min h hrh j) = cap_m_h + 1 := by
        intro j hjle
        let gj := insMin a₁ ha1_min h hrh j
        have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₁ ha1_min h hrh j
        unfold rankCap
        let UQ := Finset.univ.filter (fun x : Q => ∀ y : Q, m < y.1 → gj x < gj y)
        let U1 := Finset.univ.filter (fun x : Q1 => ∀ y : Q1, m < y.1.1 → h x < h y)
        have hcard_eq : UQ.card = (insert a₁ (U1.image Subtype.val)).card := by
          congr 1; ext x
          simp only [UQ, U1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hx
            by_cases hxa1 : x = a₁
            · exact Or.inl hxa1
            · right; refine ⟨⟨x, hxa1⟩, ?_, rfl⟩
              intro y hy
              exact (insMin_lt_iff a₁ ha1_min h hrh j ⟨x, hxa1⟩ y).mp (hx y.1 hy)
          · rintro (hxa | ⟨z, hz, rfl⟩)
            · subst hxa; exact (rankCap_spec m hrgj x).mpr ((hins_mem_iff j).mpr hjle)
            · intro y hy
              have hyne : y ≠ a₁ := fun he => h_not_m.2.1 (he ▸ hy)
              exact (insMin_lt_iff a₁ ha1_min h hrh j z ⟨y, hyne⟩).mpr (hz ⟨y, hyne⟩ hy)
        rw [hcard_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.val_injective]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, -, hz⟩
        exact z.2 hz
      have hj₀_le : j₀.1 ≤ cap_m_h := (hins_mem_iff j₀).mp hg₀_a.2
      have hr_g0_eq : rankCap m g₀ = cap_m_h + 1 := hins_rankCap j₀ hj₀_le
      have hcap_ge2 : 2 ≤ cap_m_h := by omega
      have hcap_le5 : cap_m_h ≤ 5 := by have := hr_le6 g₀ hg₀_G; omega
      have ha0_eq1 : h a0' = 1 := by
        obtain ⟨x₀, hx₀0, hx₀1, hx₀_min, ha0x0⟩ := hg₀_c0
        have hlt_a0_x0 : h a0' < h ⟨x₀, hx₀1⟩ :=
          (insMin_lt_iff a₁ ha1_min h hrh j₀ a0' ⟨x₀, hx₀1⟩).mp (linExt_strictMono hrg₀ ha0x0)
        by_contra hne1
        have hgt1 : 1 < h a0' := by have := (linExt_mem_Icc hrh a0').1; omega
        obtain ⟨y, hy⟩ := exists_elem_of_rank hrh le_rfl (Fintype.card_pos_iff.mpr ⟨a0'⟩)
        have hy_ne_a0 : y.1 ≠ a₀ := fun he => by
          have : y = a0' := Subtype.ext he
          rw [this] at hy; omega
        have hle_x0 := hx₀_min y.1 hy_ne_a0 y.2
        have hle_h : h ⟨x₀, hx₀1⟩ ≤ h y := by
          by_contra hlt; push Not at hlt
          have hltg : g₀ y.1 < g₀ x₀ := (insMin_lt_iff a₁ ha1_min h hrh j₀ y ⟨x₀, hx₀1⟩).mpr hlt
          omega
        omega
      have hmem_S_c0 : ∀ j : Fin (rankCap a₁ h + 1),
          insMin a₁ ha1_min h hrh j ∈ S_c0 ↔ j.1 ≤ cap_m_h := by
        intro j
        constructor
        · intro hj
          exact (hins_mem_iff j).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2.2
        · intro hjle
          let gj := insMin a₁ ha1_min h hrh j
          have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₁ ha1_min h hrh j
          have hgjG : gj ∈ G_fin := (hG gj).mpr hrgj
          have hr_eq : rankCap m gj = cap_m_h + 1 := hins_rankCap j hjle
          have ha1_le : gj a₁ ≤ rankCap m gj := (hins_mem_iff j).mpr hjle
          have ha0_le : gj a₀ ≤ rankCap m gj := by
            have : gj a₀ ≤ 2 := by
              dsimp only [gj]
              rw [insMin_apply, dif_neg hnd_all.1, ha0_eq1]; split_ifs <;> omega
            omega
          have hc0_j : isC0 gj := by
            obtain ⟨x₀, hx₀0, hx₀1, hx₀_min, ha0x0⟩ := hg₀_c0
            refine ⟨x₀, hx₀0, hx₀1, ?_, ha0x0⟩
            intro y hy0 hy1
            have hle0 := hx₀_min y hy0 hy1
            by_contra hlt; push Not at hlt
            have hlth := (insMin_lt_iff a₁ ha1_min h hrh j ⟨y, hy1⟩ ⟨x₀, hx₀1⟩).mp hlt
            have hltg0 : g₀ y < g₀ x₀ := (insMin_lt_iff a₁ ha1_min h hrh j₀ ⟨y, hy1⟩ ⟨x₀, hx₀1⟩).mpr hlth
            omega
          have hr_ge3 : 3 ≤ rankCap m gj := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hgjG, ha0_le, ha1_le⟩, hr_ge3⟩, hc0_j⟩
      have hcap_a1_ge1 : 1 ≤ rankCap a₁ h := by
        have hle : h a0' ≤ rankCap a₁ h := by
          rw [← rankCap_spec a₁ hrh a0']
          intro y hy
          have hyne : y ≠ a0' := fun he => ha0_min a₁ (by simpa [he, a0'] using hy)
          have hy1 : 1 ≤ h y := (linExt_mem_Icc hrh y).1
          have hyne1 : h y ≠ 1 := fun he => hyne (hinjh (he.trans ha0_eq1.symm))
          omega
        omega
      let s := cap_m_h - 1
      let t := min (rankCap a₁ h) cap_m_h - 1
      have hs_def : s = cap_m_h - 1 := rfl
      have ht_def : t = min (rankCap a₁ h) cap_m_h - 1 := rfl
      have hs1 : 1 ≤ s := by omega
      have hs4 : s ≤ 4 := by omega
      have ht : t ≤ s := by omega
      have hcap_eq : cap_m_h + 1 = s + 2 := by omega
      let p3 : Fin 3 → Prop := ![h b0' < h b1', h b0' < h b2', h b0' < h b3']
      let cnt := ((Finset.univ : Finset (Fin 3)).filter p3).card
      have hcnt_le : cnt ≤ 3 := by
        calc cnt ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
          _ = 3 := by simp
      have hq0_ge : 2 ≤ h b0' := by
        have h1 := (linExt_mem_Icc hrh b0').1
        have hne1 : h b0' ≠ 1 := fun he => hnd_all.2.1 (congrArg Subtype.val (hinjh (ha0_eq1.trans he.symm)))
        omega
      have hsub_B : ∀ x : Q1, h x ≤ cap_m_h → x ≠ a0' → x = b0' ∨ x = b1' ∨ x = b2' ∨ x = b3' := by
        intro x hx hxa0
        have hnm : ¬ m < x.1.1 := fun hlt => lt_irrefl _ ((hcap_spec_h x).mpr hx x hlt)
        rcases hI_eq x.1 hnm with h1 | h1 | h1 | h1 | h1 | h1
        · exact absurd (Subtype.ext h1) hxa0
        · exact absurd h1 x.2
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Or.inl (Subtype.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h1)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h1)))
      have hcomp_cnt : cnt + ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card = 3 := by
        dsimp only [cnt]
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        by_cases h1 : h b0' < h b1' <;> by_cases h2 : h b0' < h b2' <;> by_cases h3 : h b0' < h b3' <;> simp [h1, h2, h3]
      have hcnt_in : h b0' ≤ s + 1 → cnt ≤ 3 - (h b0' - 2) := by
        intro hle
        have hcard_lt : (Finset.Icc 2 (h b0' - 1)).card ≤
            ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card := by
          have hcardQ1 : cap_m_h ≤ Fintype.card Q1 := Finset.card_le_univ _
          let B3 : Fin 3 → Q1 := ![b1', b2', b3']
          have hB3_mem : ∀ k ∈ Finset.Icc 2 (h b0' - 1),
              ∃ i : Fin 3, h (B3 i) = k ∧ ¬ h b0' < h (B3 i) := by
            intro k hk
            have hk1 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk2 : k ≤ h b0' - 1 := (Finset.mem_Icc.mp hk).2
            obtain ⟨x, hx⟩ := exists_elem_of_rank hrh (k := k) (by omega) (by omega)
            have hxa0 : x ≠ a0' := fun he => by rw [he, ha0_eq1] at hx; omega
            have hxb0 : x ≠ b0' := fun he => by rw [he] at hx; omega
            rcases hsub_B x (by omega) hxa0 with hxe | hxe | hxe | hxe
            · exact absurd hxe hxb0
            · exact ⟨0, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨1, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨2, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
          choose fB hfB_eq hfB_lt using hB3_mem
          refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ Finset.Icc 2 (h b0' - 1) then fB k hk else 0) ?_ ?_
          · intro k hk
            have hk' : k ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dif_pos hk']
            have hlt := hfB_lt k hk'
            generalize hi : fB k hk' = i at hlt ⊢
            fin_cases i <;> simpa [p3, B3] using hlt
          · intro k₁ hk₁ k₂ hk₂ heq
            have hk₁' : k₁ ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk₁
            have hk₂' : k₂ ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk₂
            dsimp only at heq
            rw [dif_pos hk₁', dif_pos hk₂'] at heq
            have h1 := hfB_eq k₁ hk₁'; have h2 := hfB_eq k₂ hk₂'
            rw [heq] at h1; omega
        rw [Nat.card_Icc] at hcard_lt
        omega
      have hcnt_out : s + 1 < h b0' → s + cnt ≤ 3 := by
        intro hgt
        have hcard_lt : (Finset.Icc 2 (s + 1)).card ≤
            ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card := by
          have hcardQ1 : cap_m_h ≤ Fintype.card Q1 := Finset.card_le_univ _
          let B3 : Fin 3 → Q1 := ![b1', b2', b3']
          have hB3_mem : ∀ k ∈ Finset.Icc 2 (s + 1),
              ∃ i : Fin 3, h (B3 i) = k ∧ ¬ h b0' < h (B3 i) := by
            intro k hk
            have hk1 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk2 : k ≤ s + 1 := (Finset.mem_Icc.mp hk).2
            obtain ⟨x, hx⟩ := exists_elem_of_rank hrh (k := k) (by omega) (by omega)
            have hxa0 : x ≠ a0' := fun he => by rw [he, ha0_eq1] at hx; omega
            have hxb0 : x ≠ b0' := fun he => by rw [he] at hx; omega
            rcases hsub_B x (by omega) hxa0 with hxe | hxe | hxe | hxe
            · exact absurd hxe hxb0
            · exact ⟨0, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨1, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨2, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
          choose fB hfB_eq hfB_lt using hB3_mem
          refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ Finset.Icc 2 (s + 1) then fB k hk else 0) ?_ ?_
          · intro k hk
            have hk' : k ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dif_pos hk']
            have hlt := hfB_lt k hk'
            generalize hi : fB k hk' = i at hlt ⊢
            fin_cases i <;> simpa [p3, B3] using hlt
          · intro k₁ hk₁ k₂ hk₂ heq
            have hk₁' : k₁ ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk₁
            have hk₂' : k₂ ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk₂
            dsimp only at heq
            rw [dif_pos hk₁', dif_pos hk₂'] at heq
            have h1 := hfB_eq k₁ hk₁'; have h2 := hfB_eq k₂ hk₂'
            rw [heq] at h1; omega
        rw [Nat.card_Icc] at hcard_lt
        omega
      have hsum_eq :
          (∑ j : Fin (rankCap a₁ h + 1),
            if insMin a₁ ha1_min h hrh j ∈ S_c0 then score (insMin a₁ ha1_min h hrh j) else 0) =
          ∑ j ∈ Finset.range (t + 2),
            let p1 := j + 1
            let p0 := if j = 0 then 2 else 1
            let pq0 := if h b0' ≤ j then h b0' else h b0' + 1
            cA * scA (s + 2) p1 + cB * scB (s + 2) pq0 + c01 * scP (s + 2) p0 p1 +
            cP * ((cnt : ℤ) * ((s + 2 : ℕ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((s + 2 : ℕ) + 1))) := by
        simp_rw [hmem_S_c0]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j hj
          have hjle := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ heq; exact Fin.ext heq
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          have hmin1 : min (rankCap a₁ h) cap_m_h ≤ rankCap a₁ h := min_le_left _ _
          have hmin2 : min (rankCap a₁ h) cap_m_h ≤ cap_m_h := min_le_right _ _
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ cap_m_h by omega⟩, rfl⟩
        · intro j hj
          have hjle := (Finset.mem_filter.mp hj).2
          have hr_eq : rankCap m (insMin a₁ ha1_min h hrh j) = s + 2 := by
            rw [hins_rankCap j hjle, hcap_eq]
          have hp1 : insMin a₁ ha1_min h hrh j a₁ = j.1 + 1 := by rw [insMin_apply, dif_pos rfl]
          have hp0 : insMin a₁ ha1_min h hrh j a₀ = if j.1 = 0 then 2 else 1 := by
            rw [insMin_apply, dif_neg hnd_all.1, ha0_eq1]
            split_ifs <;> omega
          have hpq0 : insMin a₁ ha1_min h hrh j b₀ = if h b0' ≤ j.1 then h b0' else h b0' + 1 := by
            rw [insMin_apply, dif_neg hnd_all.2.2.2.2.2.1.symm]
          have hpair : scP (s + 2) (insMin a₁ ha1_min h hrh j b₀) (insMin a₁ ha1_min h hrh j b₁) +
                       scP (s + 2) (insMin a₁ ha1_min h hrh j b₀) (insMin a₁ ha1_min h hrh j b₂) +
                       scP (s + 2) (insMin a₁ ha1_min h hrh j b₀) (insMin a₁ ha1_min h hrh j b₃) =
                       (cnt : ℤ) * ((s + 2 : ℕ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((s + 2 : ℕ) + 1)) := by
            have h01 : insMin a₁ ha1_min h hrh j b₀ < insMin a₁ ha1_min h hrh j b₁ ↔ h b0' < h b1' :=
              insMin_lt_iff a₁ ha1_min h hrh j b0' b1'
            have h02 : insMin a₁ ha1_min h hrh j b₀ < insMin a₁ ha1_min h hrh j b₂ ↔ h b0' < h b2' :=
              insMin_lt_iff a₁ ha1_min h hrh j b0' b2'
            have h03 : insMin a₁ ha1_min h hrh j b₀ < insMin a₁ ha1_min h hrh j b₃ ↔ h b0' < h b3' :=
              insMin_lt_iff a₁ ha1_min h hrh j b0' b3'
            have hcnt_eval : cnt = (if h b0' < h b1' then 1 else 0) +
                (if h b0' < h b2' then 1 else 0) + (if h b0' < h b3' then 1 else 0) := by
              dsimp only [cnt]
              rw [Finset.card_filter, Fin.sum_univ_three]
              simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              by_cases h1 : h b0' < h b1' <;> by_cases h2 : h b0' < h b2' <;> by_cases h3 : h b0' < h b3' <;> simp [h1, h2, h3]
            unfold scP
            simp only [h01, h02, h03]
            rw [hcnt_eval]
            split_ifs <;> push_cast <;> ring
          dsimp only [score]
          rw [hr_eq, hp1, hp0]
          rw [hpq0] at hpair ⊢
          linear_combination cP * hpair
      rw [hsum_eq]
      rcases hmode with ⟨ha1b0, rfl, rfl, rfl, rfl⟩ | ⟨hnot_a1b0, _, rfl, rfl, rfl, rfl⟩
      · have h4a_t : h b0' ≤ s + 1 → t + 2 ≤ h b0' := by
          intro _
          have hlt := rankCap_lt_of_gt a₁ hrh (x := b0') ha1b0
          omega
        exact cert_chain_c0_4a s t (h b0') cnt hs1 hs4 ht hq0_ge h4a_t hcnt_le hcnt_in hcnt_out
      · have h4b_t : h b0' ≤ s + 1 → t + 2 ≠ h b0' := by
          intro hle heq
          have hcap_eq_b0 : rankCap a₁ h + 1 = h b0' := by omega
          have hlt := rankCap_next_gt a₁ hrh (x := b0') hcap_eq_b0.symm
          exact hnot_a1b0 hlt
        simpa [one_mul] using cert_chain_c0_4b s t (h b0') cnt hs1 hs4 ht hq0_ge h4b_t hcnt_le hcnt_in hcnt_out
    · push Not at hex
      have hzero : ∀ j : Fin (rankCap a₁ h + 1),
          (if insMin a₁ ha1_min h hrh j ∈ S_c0 then score (insMin a₁ ha1_min h hrh j) else 0) = 0 :=
        fun j => if_neg (hex j)
      simp [hzero]
  -- 4. S_c1 ≤ 0 via delMin a₀ / insMin a₀
  have hS_c1 : ∑ g ∈ S_c1, score g ≤ 0 := by
    let Q0 := {x : Q // x ≠ a₀}
    letI : Fintype Q0 := @Subtype.fintype Q (fun x => x ≠ a₀)
      (fun a => @instDecidableNot (a = a₀) (Classical.propDecidable (a = a₀))) _
    obtain ⟨H0_fin, hH0⟩ := linExt_finset_exists Q0
    have hfib := sum_linExt_fiber a₀ ha0_min G_fin hG H0_fin hH0 (fun g => if g ∈ S_c1 then score g else 0)
    have hsub_c1 : S_c1 ⊆ G_fin := fun g hg =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1
    have hleft : ∑ g ∈ G_fin, (if g ∈ S_c1 then score g else 0) = ∑ g ∈ S_c1, score g := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_c1]
    rw [← hleft, hfib]
    apply Finset.sum_nonpos
    intro ⟨h, hh⟩ _
    have hrh := (hH0 h).mp hh
    have hinjh := linExt_injective hrh
    let a1' : Q0 := ⟨a₁, hnd_all.1.symm⟩
    let b0' : Q0 := ⟨b₀, hnd_all.2.1.symm⟩
    let b1' : Q0 := ⟨b₁, hnd_all.2.2.1.symm⟩
    let b2' : Q0 := ⟨b₂, hnd_all.2.2.2.1.symm⟩
    let b3' : Q0 := ⟨b₃, hnd_all.2.2.2.2.1.symm⟩
    by_cases hex : ∃ j : Fin (rankCap a₀ h + 1), insMin a₀ ha0_min h hrh j ∈ S_c1
    · obtain ⟨j₀, hj₀⟩ := hex
      let g₀ := insMin a₀ ha0_min h hrh j₀
      have hg₀_ge3 : g₀ ∈ S_ge3 := (Finset.mem_filter.mp hj₀).1
      have hg₀_not_c0 : ¬ isC0 g₀ := (Finset.mem_filter.mp hj₀).2
      have hg₀_both : g₀ ∈ S_both := (Finset.mem_filter.mp hg₀_ge3).1
      have hg₀_r3 : 3 ≤ rankCap m g₀ := (Finset.mem_filter.mp hg₀_ge3).2
      have hg₀_G : g₀ ∈ G_fin := (Finset.mem_filter.mp hg₀_both).1
      have hg₀_a : g₀ a₀ ≤ rankCap m g₀ ∧ g₀ a₁ ≤ rankCap m g₀ := (Finset.mem_filter.mp hg₀_both).2
      have hrg₀ : Set.range g₀ = Set.Icc 1 (Fintype.card Q) := (hG g₀).mp hg₀_G
      let cap_m_h : ℕ := (Finset.univ.filter (fun x : Q0 => ∀ y : Q0, m < y.1.1 → h x < h y)).card
      have hcap_spec_h : ∀ x : Q0, (∀ y : Q0, m < y.1.1 → h x < h y) ↔ h x ≤ cap_m_h := by
        intro x
        let U : Finset Q0 := Finset.univ.filter (fun z => ∀ y : Q0, m < y.1.1 → h z < h y)
        have hdown : ∀ z ∈ U, ∀ w : Q0, h w ≤ h z → w ∈ U := by
          intro z hz w hwz
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          intro y hy; exact lt_of_le_of_lt hwz (hz y hy)
        have himg : U.image h = Finset.Icc 1 cap_m_h := by
          have hsub : U.image h ⊆ Finset.Icc 1 (Fintype.card Q0) := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨z, -, rfl⟩
            exact Finset.mem_Icc.mpr (linExt_mem_Icc hrh z)
          have hdownI : ∀ k ∈ U.image h, ∀ i, 1 ≤ i → i ≤ k → i ∈ U.image h := by
            intro k hk i hi1 hik
            rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
            obtain ⟨w, rfl⟩ := exists_elem_of_rank hrh hi1 (hik.trans (linExt_mem_Icc hrh z).2)
            exact Finset.mem_image.mpr ⟨w, hdown z hz w hik, rfl⟩
          have hci : (U.image h).card = cap_m_h := Finset.card_image_of_injective _ hinjh
          ext k; simp only [Finset.mem_Icc]; constructor
          · intro hk
            refine ⟨(Finset.mem_Icc.mp (hsub hk)).1, ?_⟩
            by_contra hgt; push Not at hgt
            have := Finset.card_le_card (show Finset.Icc 1 k ⊆ U.image h from fun i hi =>
              hdownI k hk i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
            rw [Nat.card_Icc, hci] at this; omega
          · rintro ⟨hk1, hkr⟩
            by_contra hkNot
            have := Finset.card_le_card (show U.image h ⊆ Finset.Icc 1 (k - 1) from fun i hi => by
              refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hi)).1, ?_⟩
              by_contra hige; push Not at hige
              exact hkNot (hdownI i hi k hk1 (by omega)))
            rw [Nat.card_Icc, hci] at this; omega
        constructor
        · intro hx
          have hmem : h x ∈ U.image h := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [himg] at hmem; exact (Finset.mem_Icc.mp hmem).2
        · intro hle
          have hmem : h x ∈ U.image h := by rw [himg]; exact Finset.mem_Icc.mpr ⟨(linExt_mem_Icc hrh x).1, hle⟩
          rcases Finset.mem_image.mp hmem with ⟨z, hz, hhz⟩
          have : z = x := hinjh hhz; subst this
          exact (Finset.mem_filter.mp hz).2
      have hins_mem_iff : ∀ j : Fin (rankCap a₀ h + 1),
          (insMin a₀ ha0_min h hrh j a₀ ≤ rankCap m (insMin a₀ ha0_min h hrh j)) ↔ j.1 ≤ cap_m_h := by
        intro j
        let gj := insMin a₀ ha0_min h hrh j
        have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₀ ha0_min h hrh j
        rw [← rankCap_spec m hrgj a₀]
        constructor
        · intro hlt_all
          by_contra hgt; push Not at hgt
          have hle_card : cap_m_h + 1 ≤ Fintype.card Q0 := by
            have : rankCap a₀ h ≤ Fintype.card Q0 := Finset.card_le_univ _
            omega
          obtain ⟨y, hy⟩ := exists_elem_of_rank hrh (by omega) hle_card
          have hmy : m < y.1.1 := by
            by_contra hnot
            have hle : h y ≤ cap_m_h := (hcap_spec_h y).mp fun z hz => by
              by_contra hge; push Not at hge
              have hlt : h z < h y := lt_of_le_of_ne hge (fun heq => hnot (hinjh heq ▸ hz))
              exact lt_irrefl _ ((hcap_spec_h z).mpr (by omega) z hz)
            omega
          have hgj_lt := hlt_all y.1 hmy
          have hlt2 := (insMin_lt_m_iff a₀ ha0_min h hrh j y).mpr (by omega)
          exact lt_asymm hgj_lt hlt2
        · intro hjle y hy
          have hyne : y ≠ a₀ := fun he => h_not_m.1 (he ▸ hy)
          have hlt_y : cap_m_h < h ⟨y, hyne⟩ := by
            by_contra hle; push Not at hle
            exact lt_irrefl _ ((hcap_spec_h ⟨y, hyne⟩).mpr hle ⟨y, hyne⟩ hy)
          rw [insMin_apply, insMin_apply, dif_pos rfl, dif_neg hyne, if_neg (by omega)]
          omega
      have hins_rankCap : ∀ j : Fin (rankCap a₀ h + 1), j.1 ≤ cap_m_h →
          rankCap m (insMin a₀ ha0_min h hrh j) = cap_m_h + 1 := by
        intro j hjle
        let gj := insMin a₀ ha0_min h hrh j
        have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₀ ha0_min h hrh j
        unfold rankCap
        let UQ := Finset.univ.filter (fun x : Q => ∀ y : Q, m < y.1 → gj x < gj y)
        let U0 := Finset.univ.filter (fun x : Q0 => ∀ y : Q0, m < y.1.1 → h x < h y)
        have hcard_eq : UQ.card = (insert a₀ (U0.image Subtype.val)).card := by
          congr 1; ext x
          simp only [UQ, U0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hx
            by_cases hxa0 : x = a₀
            · exact Or.inl hxa0
            · right; refine ⟨⟨x, hxa0⟩, ?_, rfl⟩
              intro y hy
              exact (insMin_lt_iff a₀ ha0_min h hrh j ⟨x, hxa0⟩ y).mp (hx y.1 hy)
          · rintro (hxa | ⟨z, hz, rfl⟩)
            · subst hxa; exact (rankCap_spec m hrgj x).mpr ((hins_mem_iff j).mpr hjle)
            · intro y hy
              have hyne : y ≠ a₀ := fun he => h_not_m.1 (he ▸ hy)
              exact (insMin_lt_iff a₀ ha0_min h hrh j z ⟨y, hyne⟩).mpr (hz ⟨y, hyne⟩ hy)
        rw [hcard_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.val_injective]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, -, hz⟩
        exact z.2 hz
      have hj₀_le : j₀.1 ≤ cap_m_h := (hins_mem_iff j₀).mp hg₀_a.1
      have hr_g0_eq : rankCap m g₀ = cap_m_h + 1 := hins_rankCap j₀ hj₀_le
      have hcap_ge2 : 2 ≤ cap_m_h := by omega
      have hcap_le5 : cap_m_h ≤ 5 := by have := hr_le6 g₀ hg₀_G; omega
      have hne_Q_sub : (Finset.univ.filter (fun x : Q => x ≠ a₀ ∧ x ≠ a₁)).Nonempty :=
        ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd_all.2.1.symm, hnd_all.2.2.2.2.2.1.symm⟩⟩
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image _ g₀ hne_Q_sub
      have hx₀_ne : x₀ ≠ a₀ ∧ x₀ ≠ a₁ := (Finset.mem_filter.mp hx₀_mem).2
      have hnot_a0_x0 : ¬ a₀ < x₀ := fun hlt =>
        hg₀_not_c0 ⟨x₀, hx₀_ne.1, hx₀_ne.2, fun y hy0 hy1 =>
          hx₀_min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, hy1⟩), hlt⟩
      have hx₀_le3 : g₀ x₀ ≤ 3 := by
        have hcardQ3 : 3 ≤ Fintype.card Q := by
          have : rankCap m g₀ ≤ Fintype.card Q := Finset.card_le_univ _
          omega
        obtain ⟨u1, hu1⟩ := exists_elem_of_rank hrg₀ (k := 1) le_rfl (le_trans (by decide) hcardQ3)
        obtain ⟨u2, hu2⟩ := exists_elem_of_rank hrg₀ (k := 2) (by decide) (le_trans (by decide) hcardQ3)
        obtain ⟨u3, hu3⟩ := exists_elem_of_rank hrg₀ (k := 3) (by decide) hcardQ3
        by_cases h1 : u1 ≠ a₀ ∧ u1 ≠ a₁
        · have := hx₀_min u1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2⟩); omega
        · by_cases h2 : u2 ≠ a₀ ∧ u2 ≠ a₁
          · have := hx₀_min u2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, h2.2⟩); omega
          · have h1_or : u1 = a₀ ∨ u1 = a₁ := by by_contra hc; push Not at hc; exact h1 hc
            have h2_or : u2 = a₀ ∨ u2 = a₁ := by by_contra hc; push Not at hc; exact h2 hc
            have hne12 : u1 ≠ u2 := fun h => by rw [h, hu2] at hu1; omega
            have hne13 : u1 ≠ u3 := fun h => by rw [h, hu3] at hu1; omega
            have hne23 : u2 ≠ u3 := fun h => by rw [h, hu3] at hu2; omega
            have h3 : u3 ≠ a₀ ∧ u3 ≠ a₁ := by
              rcases h1_or with rfl | rfl <;> rcases h2_or with h2e | h2e
              · exact absurd h2e.symm hne12
              · exact ⟨hne13.symm, fun h => hne23 (h2e.trans h.symm)⟩
              · exact ⟨fun h => hne23 (h2e.trans h.symm), hne13.symm⟩
              · exact absurd h2e.symm hne12
            have := hx₀_min u3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3.1, h3.2⟩); omega
      have hnm_x0 : ¬ m < x₀.1 := fun hlt =>
        lt_irrefl _ ((rankCap_spec m hrg₀ x₀).mpr (by omega) x₀ hlt)
      have ha1_x0 : a₁ < x₀ := by
        obtain ⟨u, hu_le, hu_min⟩ : ∃ u : Q, u ≤ x₀ ∧ ∀ y : Q, ¬ y < u := by
          obtain ⟨u, hu, hmin⟩ := Finset.exists_minimal (s := Finset.univ.filter (fun z : Q => z ≤ x₀))
            ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          have hu_le : u ≤ x₀ := (Finset.mem_filter.mp hu).2
          refine ⟨u, hu_le, fun y hy => hy.not_ge (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.le.trans hu_le⟩) hy.le)⟩
        have hnm_u : ¬ m < u.1 := fun hlt => hnm_x0 (lt_of_lt_of_le hlt hu_le)
        rcases hmin_not_m u hnm_u hu_min with rfl | rfl
        · exact absurd (lt_of_le_of_ne hu_le hx₀_ne.1.symm) hnot_a0_x0
        · exact lt_of_le_of_ne hu_le hx₀_ne.2.symm
      have ha1_eq1 : h a1' = 1 := by
        have hlt_a1_x0 : h a1' < h ⟨x₀, hx₀_ne.1⟩ :=
          (insMin_lt_iff a₀ ha0_min h hrh j₀ a1' ⟨x₀, hx₀_ne.1⟩).mp (linExt_strictMono hrg₀ ha1_x0)
        by_contra hne1
        have hgt1 : 1 < h a1' := by have := (linExt_mem_Icc hrh a1').1; omega
        obtain ⟨y, hy⟩ := exists_elem_of_rank hrh le_rfl (Fintype.card_pos_iff.mpr ⟨a1'⟩)
        have hy_ne_a1 : y.1 ≠ a₁ := fun he => by
          have : y = a1' := Subtype.ext he
          rw [this] at hy; omega
        have hle_x0 := hx₀_min y.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hy_ne_a1⟩)
        have hle_h : h ⟨x₀, hx₀_ne.1⟩ ≤ h y := by
          by_contra hlt; push Not at hlt
          have hltg : g₀ y.1 < g₀ x₀ := (insMin_lt_iff a₀ ha0_min h hrh j₀ y ⟨x₀, hx₀_ne.1⟩).mpr hlt
          omega
        omega
      have hmem_S_c1 : ∀ j : Fin (rankCap a₀ h + 1),
          insMin a₀ ha0_min h hrh j ∈ S_c1 ↔ j.1 ≤ cap_m_h := by
        intro j
        constructor
        · intro hj
          exact (hins_mem_iff j).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2.1
        · intro hjle
          let gj := insMin a₀ ha0_min h hrh j
          have hrgj : Set.range gj = Set.Icc 1 (Fintype.card Q) := insMin_range a₀ ha0_min h hrh j
          have hgjG : gj ∈ G_fin := (hG gj).mpr hrgj
          have hr_eq : rankCap m gj = cap_m_h + 1 := hins_rankCap j hjle
          have ha0_le : gj a₀ ≤ rankCap m gj := (hins_mem_iff j).mpr hjle
          have ha1_le : gj a₁ ≤ rankCap m gj := by
            have : gj a₁ ≤ 2 := by
              dsimp only [gj]
              rw [insMin_apply, dif_neg hnd_all.1.symm, ha1_eq1]; split_ifs <;> omega
            omega
          have hnc0_j : ¬ isC0 gj := by
            rintro ⟨y₀, hy₀0, hy₀1, hy₀_min, ha0y0⟩
            have hy₀_eq : y₀ = x₀ := by
              have h1 := hy₀_min x₀ hx₀_ne.1 hx₀_ne.2
              have h2 := hx₀_min y₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀0, hy₀1⟩)
              by_contra hne
              have hneh : h ⟨y₀, hy₀0⟩ ≠ h ⟨x₀, hx₀_ne.1⟩ := fun he =>
                hne (congrArg Subtype.val (hinjh he))
              rcases lt_or_gt_of_ne hneh with hlt | hgt
              · have hltg0 : g₀ y₀ < g₀ x₀ := (insMin_lt_iff a₀ ha0_min h hrh j₀ ⟨y₀, hy₀0⟩ ⟨x₀, hx₀_ne.1⟩).mpr hlt
                omega
              · have hltgj : gj x₀ < gj y₀ := (insMin_lt_iff a₀ ha0_min h hrh j ⟨x₀, hx₀_ne.1⟩ ⟨y₀, hy₀0⟩).mpr hgt
                omega
            exact hnot_a0_x0 (hy₀_eq ▸ ha0y0)
          have hr_ge3 : 3 ≤ rankCap m gj := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hgjG, ha0_le, ha1_le⟩, hr_ge3⟩, hnc0_j⟩
      have hcap_a0_ge1 : 1 ≤ rankCap a₀ h := by
        have hle : h a1' ≤ rankCap a₀ h := by
          rw [← rankCap_spec a₀ hrh a1']
          intro y hy
          have hyne : y ≠ a1' := fun he => ha1_min a₀ (by simpa [he, a1'] using hy)
          have hy1 : 1 ≤ h y := (linExt_mem_Icc hrh y).1
          have hyne1 : h y ≠ 1 := fun he => hyne (hinjh (he.trans ha1_eq1.symm))
          omega
        omega
      let s := cap_m_h - 1
      let t := min (rankCap a₀ h) cap_m_h - 1
      have hs_def : s = cap_m_h - 1 := rfl
      have ht_def : t = min (rankCap a₀ h) cap_m_h - 1 := rfl
      have hs1 : 1 ≤ s := by omega
      have hs4 : s ≤ 4 := by omega
      have ht : t ≤ s := by omega
      have hcap_eq : cap_m_h + 1 = s + 2 := by omega
      let p3 : Fin 3 → Prop := ![h b0' < h b1', h b0' < h b2', h b0' < h b3']
      let cnt := ((Finset.univ : Finset (Fin 3)).filter p3).card
      have hcnt_le : cnt ≤ 3 := by
        calc cnt ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
          _ = 3 := by simp
      have hq0_ge : 2 ≤ h b0' := by
        have h1 := (linExt_mem_Icc hrh b0').1
        have hne1 : h b0' ≠ 1 := fun he => hnd_all.2.2.2.2.2.1 (congrArg Subtype.val (hinjh (ha1_eq1.trans he.symm)))
        omega
      have hsub_B : ∀ x : Q0, h x ≤ cap_m_h → x ≠ a1' → x = b0' ∨ x = b1' ∨ x = b2' ∨ x = b3' := by
        intro x hx hxa1
        have hnm : ¬ m < x.1.1 := fun hlt => lt_irrefl _ ((hcap_spec_h x).mpr hx x hlt)
        rcases hI_eq x.1 hnm with h1 | h1 | h1 | h1 | h1 | h1
        · exact absurd h1 x.2
        · exact absurd (Subtype.ext h1) hxa1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Or.inl (Subtype.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h1)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h1)))
      have hcomp_cnt : cnt + ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card = 3 := by
        dsimp only [cnt]
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        by_cases h1 : h b0' < h b1' <;> by_cases h2 : h b0' < h b2' <;> by_cases h3 : h b0' < h b3' <;> simp [h1, h2, h3]
      have hcnt_in : h b0' ≤ s + 1 → cnt ≤ 3 - (h b0' - 2) := by
        intro hle
        have hcard_lt : (Finset.Icc 2 (h b0' - 1)).card ≤
            ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card := by
          have hcardQ0 : cap_m_h ≤ Fintype.card Q0 := Finset.card_le_univ _
          let B3 : Fin 3 → Q0 := ![b1', b2', b3']
          have hB3_mem : ∀ k ∈ Finset.Icc 2 (h b0' - 1),
              ∃ i : Fin 3, h (B3 i) = k ∧ ¬ h b0' < h (B3 i) := by
            intro k hk
            have hk1 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk2 : k ≤ h b0' - 1 := (Finset.mem_Icc.mp hk).2
            obtain ⟨x, hx⟩ := exists_elem_of_rank hrh (k := k) (by omega) (by omega)
            have hxa1 : x ≠ a1' := fun he => by rw [he, ha1_eq1] at hx; omega
            have hxb0 : x ≠ b0' := fun he => by rw [he] at hx; omega
            rcases hsub_B x (by omega) hxa1 with hxe | hxe | hxe | hxe
            · exact absurd hxe hxb0
            · exact ⟨0, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨1, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨2, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
          choose fB hfB_eq hfB_lt using hB3_mem
          refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ Finset.Icc 2 (h b0' - 1) then fB k hk else 0) ?_ ?_
          · intro k hk
            have hk' : k ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dif_pos hk']
            have hlt := hfB_lt k hk'
            generalize hi : fB k hk' = i at hlt ⊢
            fin_cases i <;> simpa [p3, B3] using hlt
          · intro k₁ hk₁ k₂ hk₂ heq
            have hk₁' : k₁ ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk₁
            have hk₂' : k₂ ∈ Finset.Icc 2 (h b0' - 1) := Finset.mem_coe.mp hk₂
            dsimp only at heq
            rw [dif_pos hk₁', dif_pos hk₂'] at heq
            have h1 := hfB_eq k₁ hk₁'; have h2 := hfB_eq k₂ hk₂'
            rw [heq] at h1; omega
        rw [Nat.card_Icc] at hcard_lt
        omega
      have hcnt_out : s + 1 < h b0' → s + cnt ≤ 3 := by
        intro hgt
        have hcard_lt : (Finset.Icc 2 (s + 1)).card ≤
            ((Finset.univ : Finset (Fin 3)).filter (fun i => ¬ p3 i)).card := by
          have hcardQ0 : cap_m_h ≤ Fintype.card Q0 := Finset.card_le_univ _
          let B3 : Fin 3 → Q0 := ![b1', b2', b3']
          have hB3_mem : ∀ k ∈ Finset.Icc 2 (s + 1),
              ∃ i : Fin 3, h (B3 i) = k ∧ ¬ h b0' < h (B3 i) := by
            intro k hk
            have hk1 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk2 : k ≤ s + 1 := (Finset.mem_Icc.mp hk).2
            obtain ⟨x, hx⟩ := exists_elem_of_rank hrh (k := k) (by omega) (by omega)
            have hxa1 : x ≠ a1' := fun he => by rw [he, ha1_eq1] at hx; omega
            have hxb0 : x ≠ b0' := fun he => by rw [he] at hx; omega
            rcases hsub_B x (by omega) hxa1 with hxe | hxe | hxe | hxe
            · exact absurd hxe hxb0
            · exact ⟨0, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨1, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
            · exact ⟨2, by simpa [B3, hxe] using hx, by simp [B3]; rw [← hxe, hx]; omega⟩
          choose fB hfB_eq hfB_lt using hB3_mem
          refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ Finset.Icc 2 (s + 1) then fB k hk else 0) ?_ ?_
          · intro k hk
            have hk' : k ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dif_pos hk']
            have hlt := hfB_lt k hk'
            generalize hi : fB k hk' = i at hlt ⊢
            fin_cases i <;> simpa [p3, B3] using hlt
          · intro k₁ hk₁ k₂ hk₂ heq
            have hk₁' : k₁ ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk₁
            have hk₂' : k₂ ∈ Finset.Icc 2 (s + 1) := Finset.mem_coe.mp hk₂
            dsimp only at heq
            rw [dif_pos hk₁', dif_pos hk₂'] at heq
            have h1 := hfB_eq k₁ hk₁'; have h2 := hfB_eq k₂ hk₂'
            rw [heq] at h1; omega
        rw [Nat.card_Icc] at hcard_lt
        omega
      have hsum_eq :
          (∑ j : Fin (rankCap a₀ h + 1),
            if insMin a₀ ha0_min h hrh j ∈ S_c1 then score (insMin a₀ ha0_min h hrh j) else 0) =
          ∑ j ∈ Finset.range (t + 2),
            let p0 := j + 1
            let p1 := if j = 0 then 2 else 1
            let pq0 := if h b0' ≤ j then h b0' else h b0' + 1
            cA * scA (s + 2) p1 + cB * scB (s + 2) pq0 + c01 * scP (s + 2) p0 p1 +
            cP * ((cnt : ℤ) * ((s + 2 : ℕ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((s + 2 : ℕ) + 1))) := by
        simp_rw [hmem_S_c1]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j hj
          have hjle := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ heq; exact Fin.ext heq
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          have hmin1 : min (rankCap a₀ h) cap_m_h ≤ rankCap a₀ h := min_le_left _ _
          have hmin2 : min (rankCap a₀ h) cap_m_h ≤ cap_m_h := min_le_right _ _
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ cap_m_h by omega⟩, rfl⟩
        · intro j hj
          have hjle := (Finset.mem_filter.mp hj).2
          have hr_eq : rankCap m (insMin a₀ ha0_min h hrh j) = s + 2 := by
            rw [hins_rankCap j hjle, hcap_eq]
          have hp0 : insMin a₀ ha0_min h hrh j a₀ = j.1 + 1 := by rw [insMin_apply, dif_pos rfl]
          have hp1 : insMin a₀ ha0_min h hrh j a₁ = if j.1 = 0 then 2 else 1 := by
            rw [insMin_apply, dif_neg hnd_all.1.symm, ha1_eq1]
            split_ifs <;> omega
          have hpq0 : insMin a₀ ha0_min h hrh j b₀ = if h b0' ≤ j.1 then h b0' else h b0' + 1 := by
            rw [insMin_apply, dif_neg hnd_all.2.1.symm]
          have hpair : scP (s + 2) (insMin a₀ ha0_min h hrh j b₀) (insMin a₀ ha0_min h hrh j b₁) +
                       scP (s + 2) (insMin a₀ ha0_min h hrh j b₀) (insMin a₀ ha0_min h hrh j b₂) +
                       scP (s + 2) (insMin a₀ ha0_min h hrh j b₀) (insMin a₀ ha0_min h hrh j b₃) =
                       (cnt : ℤ) * ((s + 2 : ℕ) + 1) + ((3 - cnt : ℕ) : ℤ) * (-2 * ((s + 2 : ℕ) + 1)) := by
            have h01 : insMin a₀ ha0_min h hrh j b₀ < insMin a₀ ha0_min h hrh j b₁ ↔ h b0' < h b1' :=
              insMin_lt_iff a₀ ha0_min h hrh j b0' b1'
            have h02 : insMin a₀ ha0_min h hrh j b₀ < insMin a₀ ha0_min h hrh j b₂ ↔ h b0' < h b2' :=
              insMin_lt_iff a₀ ha0_min h hrh j b0' b2'
            have h03 : insMin a₀ ha0_min h hrh j b₀ < insMin a₀ ha0_min h hrh j b₃ ↔ h b0' < h b3' :=
              insMin_lt_iff a₀ ha0_min h hrh j b0' b3'
            have hcnt_eval : cnt = (if h b0' < h b1' then 1 else 0) +
                (if h b0' < h b2' then 1 else 0) + (if h b0' < h b3' then 1 else 0) := by
              dsimp only [cnt]
              rw [Finset.card_filter, Fin.sum_univ_three]
              simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              by_cases h1 : h b0' < h b1' <;> by_cases h2 : h b0' < h b2' <;> by_cases h3 : h b0' < h b3' <;> simp [h1, h2, h3]
            unfold scP
            simp only [h01, h02, h03]
            rw [hcnt_eval]
            split_ifs <;> push_cast <;> ring
          dsimp only [score]
          rw [hr_eq, hp0, hp1]
          rw [hpq0] at hpair ⊢
          linear_combination cP * hpair
      rw [hsum_eq]
      rcases hmode with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, ha0b0, rfl, rfl, rfl, rfl⟩
      · exact cert_chain_c1_4a s t (h b0') cnt hs1 hs4 ht hq0_ge hcnt_le hcnt_in hcnt_out
      · have h4b_t : h b0' ≤ s + 1 → t + 2 ≤ h b0' := by
          intro _
          have hlt := rankCap_lt_of_gt a₀ hrh (x := b0') ha0b0
          omega
        simpa [one_mul] using cert_chain_c1_4b s t (h b0') cnt hs1 hs4 ht hq0_ge h4b_t hcnt_le hcnt_in hcnt_out
    · push Not at hex
      have hzero : ∀ j : Fin (rankCap a₀ h + 1),
          (if insMin a₀ ha0_min h hrh j ∈ S_c1 then score (insMin a₀ ha0_min h hrh j) else 0) = 0 :=
        fun j => if_neg (hex j)
      simp [hzero]
  linarith

/- ### Part 7: Main Theorem -/

private theorem main_proof : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H1 := by
  intro P _ _ hmany hthin F hall
  have : Fintype P := Fintype.ofFinite P
  by_contra hno
  obtain ⟨F_fin, hF_mem⟩ := linExt_finset_exists P
  have hF_set : F = (F_fin : Set (P →o ℕ)) := by
    ext f; rw [hall, Finset.mem_coe, hF_mem, Nat.card_eq_fintype_card]
  have hF_pos : 0 < F_fin.card := by
    obtain ⟨f₀, hf₀⟩ := exists_linExt_aux (Fintype.card P) P rfl
    exact Finset.card_pos.mpr ⟨f₀, (hF_mem f₀).mpr hf₀⟩
  let lt_cnt : P → P → ℕ := fun x y => (F_fin.filter (fun f => f x < f y)).card
  have hlt_add : ∀ x y : P, x ≠ y → lt_cnt x y + lt_cnt y x = F_fin.card := by
    intro x y hxy
    have hdisj : Disjoint (F_fin.filter (fun f => f x < f y)) (F_fin.filter (fun f => f y < f x)) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : F_fin.filter (fun f => f x < f y) ∪ F_fin.filter (fun f => f y < f x) = F_fin := by
      ext f; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        have hne : f x ≠ f y := fun he => hxy (linExt_injective ((hF_mem f).mp hf) he)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hf, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hno_pair : ∀ x y : P, 3 * lt_cnt x y < F_fin.card ∨ 2 * F_fin.card < 3 * lt_cnt x y := by
    intro x y
    by_contra h
    push Not at h
    apply hno
    refine ⟨x, y, ?_⟩
    have hcardF : F.ncard = F_fin.card := by rw [hF_set, Set.ncard_coe_finset]
    have hcard_lt : {f ∈ F | f x < f y}.ncard = lt_cnt x y := by
      have : {f ∈ F | f x < f y} = ((F_fin.filter (fun f => f x < f y) : Finset (P →o ℕ)) : Set (P →o ℕ)) := by
        ext f; simp [hF_set]
      rw [this, Set.ncard_coe_finset]
    rw [hcardF, hcard_lt]
    have hFposQ : (0 : ℚ) < (F_fin.card : ℚ) := by exact_mod_cast hF_pos
    have h1 : (F_fin.card : ℚ) ≤ 3 * (lt_cnt x y : ℚ) := by exact_mod_cast h.1
    have h2 : 3 * (lt_cnt x y : ℚ) ≤ 2 * (F_fin.card : ℚ) := by exact_mod_cast h.2
    constructor
    · rw [le_div_iff₀ hFposQ]; linarith
    · rw [div_le_iff₀ hFposQ]; linarith
  let prec : P → P → Prop := fun x y => 2 * F_fin.card < 3 * lt_cnt x y
  have hprec_irrefl : ∀ x, ¬ prec x x := by
    intro x h
    have : lt_cnt x x = 0 := by simp [lt_cnt]
    omega
  have hprec_total : ∀ x y, x ≠ y → prec x y ∨ prec y x := by
    intro x y hxy
    have hsum := hlt_add x y hxy
    rcases hno_pair x y with h1 | h2
    · right; dsimp only [prec]; omega
    · left; exact h2
  have hprec_trans : ∀ x y z, prec x y → prec y z → prec x z := by
    intro x y z hxy hyz
    have hne : x ≠ z := by
      rintro rfl
      have hsum := hlt_add x y (fun h => hprec_irrefl x (h ▸ hxy))
      dsimp only [prec] at hxy hyz; omega
    have h3sum : lt_cnt x y + lt_cnt y z + lt_cnt z x ≤ 2 * F_fin.card := by
      have h1 : (lt_cnt x y + lt_cnt y z + lt_cnt z x : ℕ) =
          ∑ f ∈ F_fin, ((if f x < f y then 1 else 0) + (if f y < f z then 1 else 0) +
            (if f z < f x then 1 else 0)) := by
        simp only [lt_cnt, Finset.card_filter, Finset.sum_add_distrib]
      rw [h1]
      calc ∑ f ∈ F_fin, ((if f x < f y then 1 else 0) + (if f y < f z then 1 else 0) +
              (if f z < f x then 1 else 0))
          ≤ ∑ _f ∈ F_fin, 2 := by
            apply Finset.sum_le_sum; intro f _
            split_ifs <;> omega
        _ = 2 * F_fin.card := by simp [mul_comm]
    rcases hprec_total x z hne with h | h
    · exact h
    · dsimp only [prec] at hxy hyz h; omega
  let MinS : Finset P := Finset.univ.filter (fun x : P => ∀ y : P, ¬ y < x)
  have hMin_card : 3 ≤ MinS.card := by
    have : ({m : P | ∀ y : P, ¬ y < m} : Set P) = (MinS : Set P) := by ext x; simp [MinS]
    rw [this, Set.ncard_coe_finset] at hmany
    exact hmany
  obtain ⟨L_min, hLmin_len, _, hLmin_mem, hLmin_ord⟩ :=
    exists_sorted_list prec hprec_trans hprec_total MinS
  let m : P := L_min[L_min.length - 1]'(by omega)
  have hm_mem : m ∈ MinS := (hLmin_mem m).mp (List.getElem_mem _)
  have hm_min : ∀ y : P, ¬ y < m := (Finset.mem_filter.mp hm_mem).2
  have hm_top : ∀ x ∈ MinS, x ≠ m → prec x m := by
    intro x hx hxm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hLmin_mem x).mpr hx)
    have hlt : i < L_min.length - 1 := by
      by_contra hge
      have hi_eq : i = L_min.length - 1 := by omega
      exact hxm (by simp [m, hi_eq])
    exact hLmin_ord i (L_min.length - 1) hi (by omega) hlt
  let I : Finset P := Finset.univ.filter (fun y : P => ¬ m ≤ y ∧ ¬ y ≤ m)
  have hI_le6 : I.card ≤ 6 := by
    have htm := hthin m hm_min
    have : ({y : P | ¬ m ≤ y ∧ ¬ y ≤ m} : Set P) = (I : Set P) := by ext y; simp [I]
    rw [this, Set.ncard_coe_finset] at htm
    exact htm
  let A : Finset P := I.filter (fun y => prec y m)
  let B : Finset P := I.filter (fun y => prec m y)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro y hyA hyB
    exact hprec_irrefl y (hprec_trans y m y (Finset.mem_filter.mp hyA).2 (Finset.mem_filter.mp hyB).2)
  have hAB_union : A ∪ B = I := by
    ext y; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hyI
      have hym : y ≠ m := fun h => (Finset.mem_filter.mp hyI).2.1 (h ▸ le_rfl)
      rcases hprec_total y m hym with h | h
      · exact Or.inl ⟨hyI, h⟩
      · exact Or.inr ⟨hyI, h⟩
  have hAB_card : A.card + B.card = I.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hMin_sub_A : MinS.erase m ⊆ A := by
    intro x hx
    have hx_ne : x ≠ m := (Finset.mem_erase.mp hx).1
    have hx_min : x ∈ MinS := (Finset.mem_erase.mp hx).2
    have hx_I : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => (Finset.mem_filter.mp hx_min).2 m (lt_of_le_of_ne h hx_ne.symm),
      fun h => hm_min x (lt_of_le_of_ne h hx_ne)⟩
    exact Finset.mem_filter.mpr ⟨hx_I, hm_top x hx_min hx_ne⟩
  have hA_ge2 : 2 ≤ A.card := by
    have h1 := Finset.card_le_card hMin_sub_A
    rw [Finset.card_erase_of_mem hm_mem] at h1
    omega
  let Q := {x : P // x ≠ m}
  obtain ⟨G_fin, hG⟩ := linExt_finset_exists Q
  have hpos_A : ∀ x : Q, prec x.1 m → 0 < ∑ g ∈ G_fin, scA (rankCap m g) (g x) := by
    intro x hpx
    have h1 := sum_linExt_fiber m hm_min F_fin hF_mem G_fin hG
      (fun f => (if f x.1 < f m then (3 : ℤ) else 0) - 2)
    have hLHS : ∑ f ∈ F_fin, ((if f x.1 < f m then (3 : ℤ) else 0) - 2) =
        3 * (lt_cnt x.1 m : ℤ) - 2 * (F_fin.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ∑ f ∈ F_fin, (if f x.1 < f m then (3 : ℤ) else 0) = 3 * (lt_cnt x.1 m : ℤ) := by
        simp [lt_cnt, Finset.sum_ite, mul_comm]
      linarith
    have hRHS : (∑ g ∈ G_fin.attach, ∑ j : Fin (rankCap m g.1 + 1),
        ((if insMin m hm_min g.1 ((hG g.1).mp g.2) j x.1 < insMin m hm_min g.1 ((hG g.1).mp g.2) j m then (3 : ℤ) else 0) - 2)) =
        ∑ g ∈ G_fin, scA (rankCap m g) (g x) := by
      rw [← Finset.sum_attach (s := G_fin) (f := fun g => scA (rankCap m g) (g x))]
      apply Finset.sum_congr rfl
      intro ⟨g, hg⟩ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j x.1 < insMin m hm_min g ((hG g).mp hg) j m then (3 : ℤ) else 0) =
          3 * ∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j x.1 < insMin m hm_min g ((hG g).mp hg) j m then (1 : ℤ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [h3, fiber_sum_lt_m]
      unfold scA cVal; ring
    rw [← hRHS, ← h1, hLHS]
    dsimp only [prec] at hpx; omega
  have hpos_B : ∀ y : Q, prec m y.1 → 0 < ∑ g ∈ G_fin, scB (rankCap m g) (g y) := by
    intro y hpy
    have h1 := sum_linExt_fiber m hm_min F_fin hF_mem G_fin hG
      (fun f => (1 : ℤ) - (if f y.1 < f m then (3 : ℤ) else 0))
    have hLHS : ∑ f ∈ F_fin, ((1 : ℤ) - (if f y.1 < f m then (3 : ℤ) else 0)) =
        (F_fin.card : ℤ) - 3 * (lt_cnt y.1 m : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ∑ f ∈ F_fin, (if f y.1 < f m then (3 : ℤ) else 0) = 3 * (lt_cnt y.1 m : ℤ) := by
        simp [lt_cnt, Finset.sum_ite, mul_comm]
      linarith
    have hRHS : (∑ g ∈ G_fin.attach, ∑ j : Fin (rankCap m g.1 + 1),
        ((1 : ℤ) - (if insMin m hm_min g.1 ((hG g.1).mp g.2) j y.1 < insMin m hm_min g.1 ((hG g.1).mp g.2) j m then (3 : ℤ) else 0))) =
        ∑ g ∈ G_fin, scB (rankCap m g) (g y) := by
      rw [← Finset.sum_attach (s := G_fin) (f := fun g => scB (rankCap m g) (g y))]
      apply Finset.sum_congr rfl
      intro ⟨g, hg⟩ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j y.1 < insMin m hm_min g ((hG g).mp hg) j m then (3 : ℤ) else 0) =
          3 * ∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j y.1 < insMin m hm_min g ((hG g).mp hg) j m then (1 : ℤ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [h3, fiber_sum_lt_m]
      unfold scB cVal; ring
    rw [← hRHS, ← h1, hLHS]
    have hsum := hlt_add m y.1 y.2.symm
    dsimp only [prec] at hpy; omega
  have hpos_P : ∀ u v : Q, prec u.1 v.1 → 0 < ∑ g ∈ G_fin, scP (rankCap m g) (g u) (g v) := by
    intro u v hpuv
    have h1 := sum_linExt_fiber m hm_min F_fin hF_mem G_fin hG
      (fun f => (if f u.1 < f v.1 then (3 : ℤ) else 0) - 2)
    have hLHS : ∑ f ∈ F_fin, ((if f u.1 < f v.1 then (3 : ℤ) else 0) - 2) =
        3 * (lt_cnt u.1 v.1 : ℤ) - 2 * (F_fin.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ∑ f ∈ F_fin, (if f u.1 < f v.1 then (3 : ℤ) else 0) = 3 * (lt_cnt u.1 v.1 : ℤ) := by
        simp [lt_cnt, Finset.sum_ite, mul_comm]
      linarith
    have hRHS : (∑ g ∈ G_fin.attach, ∑ j : Fin (rankCap m g.1 + 1),
        ((if insMin m hm_min g.1 ((hG g.1).mp g.2) j u.1 < insMin m hm_min g.1 ((hG g.1).mp g.2) j v.1 then (3 : ℤ) else 0) - 2)) =
        ∑ g ∈ G_fin, scP (rankCap m g) (g u) (g v) := by
      rw [← Finset.sum_attach (s := G_fin) (f := fun g => scP (rankCap m g) (g u) (g v))]
      apply Finset.sum_congr rfl
      intro ⟨g, hg⟩ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j u.1 < insMin m hm_min g ((hG g).mp hg) j v.1 then (3 : ℤ) else 0) =
          3 * ∑ j : Fin (rankCap m g + 1),
          if insMin m hm_min g ((hG g).mp hg) j u.1 < insMin m hm_min g ((hG g).mp hg) j v.1 then (1 : ℤ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [h3, fiber_sum_lt_pair]
      unfold scP; split_ifs <;> ring
    rw [← hRHS, ← h1, hLHS]
    dsimp only [prec] at hpuv; omega
  obtain ⟨LA, hLA_len, hLA_nd, hLA_mem, hLA_ord⟩ :=
    exists_sorted_list prec hprec_trans hprec_total A
  obtain ⟨LB, hLB_len, hLB_nd, hLB_mem, hLB_ord⟩ :=
    exists_sorted_list prec hprec_trans hprec_total B
  have hA_ne_m : ∀ x ∈ A, x ≠ m := fun x hx h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1 (h ▸ le_rfl)
  have hB_ne_m : ∀ y ∈ B, y ≠ m := fun y hy h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1 (h ▸ le_rfl)
  have hr_leI : ∀ g : Q →o ℕ, rankCap m g ≤ I.card := fun g => rankCap_le_incomp m hm_min g
  let getA : (i : ℕ) → (i < LA.length) → Q := fun i hi =>
    ⟨LA[i], hA_ne_m LA[i] ((hLA_mem _).mp (List.getElem_mem hi))⟩
  let getB : (i : ℕ) → (i < LB.length) → Q := fun i hi =>
    ⟨LB[i], hB_ne_m LB[i] ((hLB_mem _).mp (List.getElem_mem hi))⟩
  have hgetA_prec : ∀ i hi, prec (getA i hi).1 m := fun i hi =>
    (Finset.mem_filter.mp ((hLA_mem _).mp (List.getElem_mem hi))).2
  have hgetB_prec : ∀ i hi, prec m (getB i hi).1 := fun i hi =>
    (Finset.mem_filter.mp ((hLB_mem _).mp (List.getElem_mem hi))).2
  have hgetA_ne : ∀ i j hi hj, i ≠ j → getA i hi ≠ getA j hj := fun i j hi hj hij heq =>
    hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLA_nd)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (congrArg Subtype.val heq)))
  have hgetB_ne : ∀ i j hi hj, i ≠ j → getB i hi ≠ getB j hj := fun i j hi hj hij heq =>
    hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hLB_nd)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (congrArg Subtype.val heq)))
  have hgetAB_ne : ∀ i j hi hj, getA i hi ≠ getB j hj := fun i j hi hj heq => by
    have hval : LA[i] = LB[j] := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp hAB_disj ((hLA_mem _).mp (List.getElem_mem hi))
      (by rw [hval]; exact (hLB_mem _).mp (List.getElem_mem hj))
  -- Helper: any x : Q with ¬ m < x.1 is in LA or LB
  have hQ_in_AB : ∀ x : Q, ¬ m < x.1 → x.1 ∈ LA ∨ x.1 ∈ LB := by
    intro x hnm
    have hxI : x.1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hnm (lt_of_le_of_ne h x.2.symm),
      fun h => hm_min x.1 (lt_of_le_of_ne h x.2)⟩
    rw [← hAB_union, Finset.mem_union] at hxI
    rcases hxI with hxA | hxB
    · exact Or.inl ((hLA_mem _).mpr hxA)
    · exact Or.inr ((hLB_mem _).mpr hxB)
  by_cases hA4 : 4 ≤ A.card
  · let a0 := getA 0 (by omega)
    let a1 := getA 1 (by omega)
    let a2 := getA 2 (by omega)
    let a3 := getA 3 (by omega)
    have hgt : 0 < ∑ g ∈ G_fin,
        (15 * scA (rankCap m g) (g a3) + 5 * scA (rankCap m g) (g a2) +
         2 * scP (rankCap m g) (g a0) (g a3) + 2 * scP (rankCap m g) (g a1) (g a3) +
         2 * scP (rankCap m g) (g a2) (g a3)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := hpos_A a3 (hgetA_prec 3 (by omega))
      have h2 := hpos_A a2 (hgetA_prec 2 (by omega))
      have h3 := hpos_P a0 a3 (hLA_ord 0 3 (by omega) (by omega) (by omega))
      have h4 := hpos_P a1 a3 (hLA_ord 1 3 (by omega) (by omega) (by omega))
      have h5 := hpos_P a2 a3 (hLA_ord 2 3 (by omega) (by omega) (by omega))
      linarith
    have hle : ∑ g ∈ G_fin,
        (15 * scA (rankCap m g) (g a3) + 5 * scA (rankCap m g) (g a2) +
         2 * scP (rankCap m g) (g a0) (g a3) + 2 * scP (rankCap m g) (g a1) (g a3) +
         2 * scP (rankCap m g) (g a2) (g a3)) ≤ 0 := by
      apply Finset.sum_nonpos; intro g hg
      have hrg := (hG g).mp hg
      have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
      exact cert_k_ge_4 (rankCap m g) (g a0) (g a1) (g a2) (g a3)
        ((hr_leI g).trans hI_le6)
        (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg a2).1 (linExt_mem_Icc hrg a3).1
        (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetA_ne 0 2 _ _ (by omega)))
        (hne _ _ (hgetA_ne 0 3 _ _ (by omega))) (hne _ _ (hgetA_ne 1 2 _ _ (by omega)))
        (hne _ _ (hgetA_ne 1 3 _ _ (by omega))) (hne _ _ (hgetA_ne 2 3 _ _ (by omega)))
    omega
  · by_cases hA3 : A.card = 3
    · let a0 := getA 0 (by omega)
      let a1 := getA 1 (by omega)
      let a2 := getA 2 (by omega)
      have hA3_mem : ∀ x : Q, x.1 ∈ LA → x = a0 ∨ x = a1 ∨ x = a2 := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl (Subtype.ext hxi.symm)
        · exact Or.inr (Or.inl (Subtype.ext hxi.symm))
        · exact Or.inr (Or.inr (Subtype.ext hxi.symm))
      have hB_le3 : B.card ≤ 3 := by omega
      interval_cases hBc : B.card
      · have hgt : 0 < ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 6 * scP (rankCap m g) (g a0) (g a2) +
             6 * scP (rankCap m g) (g a1) (g a2)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a2 (hgetA_prec 2 (by omega))
          have h2 := hpos_P a0 a2 (hLA_ord 0 2 (by omega) (by omega) (by omega))
          have h3 := hpos_P a1 a2 (hLA_ord 1 2 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 6 * scP (rankCap m g) (g a0) (g a2) +
             6 * scP (rankCap m g) (g a1) (g a2)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g a2 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, a2}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA3_mem x hxA with rfl | rfl | rfl <;> simp [S]
              · have := List.length_pos_of_mem hxB; omega
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h02 : a0 ≠ a2 := hgetA_ne 0 2 _ _ (by omega)
            have h12 : a1 ≠ a2 := hgetA_ne 1 2 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
            omega
          exact cert_k3_l0 (rankCap m g) (g a0) (g a1) (g a2) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg a2).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetA_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetA_ne 1 2 _ _ (by omega)))
        omega
      · let b0 := getB 0 (by omega)
        have hgt : 0 < ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a2 (hgetA_prec 2 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a2 (hLA_ord 0 2 (by omega) (by omega) (by omega))
          have h4 := hpos_P a1 a2 (hLA_ord 1 2 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g a2 ≤ rankCap m g then 1 else 0) +
              (if g b0 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, a2, b0}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA3_mem x hxA with rfl | rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 := by omega
                subst this; have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h02 : a0 ≠ a2 := hgetA_ne 0 2 _ _ (by omega)
            have h12 : a1 ≠ a2 := hgetA_ne 1 2 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            have h2b0 : a2 ≠ b0 := hgetAB_ne 2 0 _ _
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h02, h0b0]), Finset.sum_insert (by simp [h12, h1b0]),
                Finset.sum_insert (by simp [h2b0]), Finset.sum_singleton]
            omega
          exact cert_k3_l1 (rankCap m g) (g a0) (g a1) (g a2) (g b0) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg a2).1 (linExt_mem_Icc hrg b0).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetA_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetA_ne 1 2 _ _ (by omega))) (hne _ _ (hgetAB_ne 0 0 _ _))
            (hne _ _ (hgetAB_ne 1 0 _ _)) (hne _ _ (hgetAB_ne 2 0 _ _))
        omega
      · let b0 := getB 0 (by omega)
        let b1 := getB 1 (by omega)
        have hgt : 0 < ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2) +
             scP (rankCap m g) (g b0) (g b1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a2 (hgetA_prec 2 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a2 (hLA_ord 0 2 (by omega) (by omega) (by omega))
          have h4 := hpos_P a1 a2 (hLA_ord 1 2 (by omega) (by omega) (by omega))
          have h5 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2) +
             scP (rankCap m g) (g b0) (g b1)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g a2 ≤ rankCap m g then 1 else 0) +
              (if g b0 ≤ rankCap m g then 1 else 0) + (if g b1 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, a2, b0, b1}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA3_mem x hxA with rfl | rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 ∨ i = 1 := by omega
                rcases this with rfl | rfl
                · have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b1 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h02 : a0 ≠ a2 := hgetA_ne 0 2 _ _ (by omega)
            have h12 : a1 ≠ a2 := hgetA_ne 1 2 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            have h2b0 : a2 ≠ b0 := hgetAB_ne 2 0 _ _
            have h0b1 : a0 ≠ b1 := hgetAB_ne 0 1 _ _
            have h1b1 : a1 ≠ b1 := hgetAB_ne 1 1 _ _
            have h2b1 : a2 ≠ b1 := hgetAB_ne 2 1 _ _
            have hb01 : b0 ≠ b1 := hgetB_ne 0 1 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h02, h0b0, h0b1]),
                Finset.sum_insert (by simp [h12, h1b0, h1b1]),
                Finset.sum_insert (by simp [h2b0, h2b1]),
                Finset.sum_insert (by simp [hb01]), Finset.sum_singleton]
            omega
          exact cert_k3_l2 (rankCap m g) (g a0) (g a1) (g a2) (g b0) (g b1) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg a2).1
            (linExt_mem_Icc hrg b0).1 (linExt_mem_Icc hrg b1).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetA_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetA_ne 1 2 _ _ (by omega))) (hne _ _ (hgetAB_ne 0 0 _ _))
            (hne _ _ (hgetAB_ne 1 0 _ _)) (hne _ _ (hgetAB_ne 2 0 _ _))
            (hne _ _ (hgetAB_ne 0 1 _ _)) (hne _ _ (hgetAB_ne 1 1 _ _))
            (hne _ _ (hgetAB_ne 2 1 _ _)) (hne _ _ (hgetB_ne 0 1 _ _ (by omega)))
        omega
      · let b0 := getB 0 (by omega)
        let b1 := getB 1 (by omega)
        let b2 := getB 2 (by omega)
        have hgt : 0 < ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2) +
             scP (rankCap m g) (g b0) (g b1) + scP (rankCap m g) (g b0) (g b2)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a2 (hgetA_prec 2 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a2 (hLA_ord 0 2 (by omega) (by omega) (by omega))
          have h4 := hpos_P a1 a2 (hLA_ord 1 2 (by omega) (by omega) (by omega))
          have h5 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
          have h6 := hpos_P b0 b2 (hLB_ord 0 2 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (42 * scA (rankCap m g) (g a2) + 7 * scB (rankCap m g) (g b0) +
             6 * scP (rankCap m g) (g a0) (g a2) + 6 * scP (rankCap m g) (g a1) (g a2) +
             scP (rankCap m g) (g b0) (g b1) + scP (rankCap m g) (g b0) (g b2)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g a2 ≤ rankCap m g then 1 else 0) +
              (if g b0 ≤ rankCap m g then 1 else 0) + (if g b1 ≤ rankCap m g then 1 else 0) +
              (if g b2 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, a2, b0, b1, b2}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA3_mem x hxA with rfl | rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                rcases this with rfl | rfl | rfl
                · have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b1 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b2 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h02 : a0 ≠ a2 := hgetA_ne 0 2 _ _ (by omega)
            have h12 : a1 ≠ a2 := hgetA_ne 1 2 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            have h2b0 : a2 ≠ b0 := hgetAB_ne 2 0 _ _
            have h0b1 : a0 ≠ b1 := hgetAB_ne 0 1 _ _
            have h1b1 : a1 ≠ b1 := hgetAB_ne 1 1 _ _
            have h2b1 : a2 ≠ b1 := hgetAB_ne 2 1 _ _
            have h0b2 : a0 ≠ b2 := hgetAB_ne 0 2 _ _
            have h1b2 : a1 ≠ b2 := hgetAB_ne 1 2 _ _
            have h2b2 : a2 ≠ b2 := hgetAB_ne 2 2 _ _
            have hb01 : b0 ≠ b1 := hgetB_ne 0 1 _ _ (by omega)
            have hb02 : b0 ≠ b2 := hgetB_ne 0 2 _ _ (by omega)
            have hb12 : b1 ≠ b2 := hgetB_ne 1 2 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h02, h0b0, h0b1, h0b2]),
                Finset.sum_insert (by simp [h12, h1b0, h1b1, h1b2]),
                Finset.sum_insert (by simp [h2b0, h2b1, h2b2]),
                Finset.sum_insert (by simp [hb01, hb02]),
                Finset.sum_insert (by simp [hb12]), Finset.sum_singleton]
            omega
          exact cert_k3_l3 (rankCap m g) (g a0) (g a1) (g a2) (g b0) (g b1) (g b2) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg a2).1
            (linExt_mem_Icc hrg b0).1 (linExt_mem_Icc hrg b1).1 (linExt_mem_Icc hrg b2).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetA_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetA_ne 1 2 _ _ (by omega))) (hne _ _ (hgetAB_ne 0 0 _ _))
            (hne _ _ (hgetAB_ne 1 0 _ _)) (hne _ _ (hgetAB_ne 2 0 _ _))
            (hne _ _ (hgetAB_ne 0 1 _ _)) (hne _ _ (hgetAB_ne 1 1 _ _))
            (hne _ _ (hgetAB_ne 2 1 _ _)) (hne _ _ (hgetAB_ne 0 2 _ _))
            (hne _ _ (hgetAB_ne 1 2 _ _)) (hne _ _ (hgetAB_ne 2 2 _ _))
            (hne _ _ (hgetB_ne 0 1 _ _ (by omega))) (hne _ _ (hgetB_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetB_ne 1 2 _ _ (by omega)))
        omega
    · have hA2 : A.card = 2 := by omega
      let a0 := getA 0 (by omega)
      let a1 := getA 1 (by omega)
      have hA2_mem : ∀ x : Q, x.1 ∈ LA → x = a0 ∨ x = a1 := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl (Subtype.ext hxi.symm)
        · exact Or.inr (Subtype.ext hxi.symm)
      have hMin_eq_A : MinS.erase m = A := Finset.eq_of_subset_of_card_le hMin_sub_A (by
        rw [Finset.card_erase_of_mem hm_mem]; omega)
      have ha0_minP : ∀ y : P, ¬ y < a0.1 := by
        have : a0.1 ∈ MinS.erase m := hMin_eq_A ▸ (hLA_mem _).mp (List.getElem_mem _)
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp this).2).2
      have ha1_minP : ∀ y : P, ¬ y < a1.1 := by
        have : a1.1 ∈ MinS.erase m := hMin_eq_A ▸ (hLA_mem _).mp (List.getElem_mem _)
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp this).2).2
      have ha0_minQ : ∀ y : Q, ¬ y < a0 := fun y hy => ha0_minP y.1 hy
      have ha1_minQ : ∀ y : Q, ¬ y < a1 := fun y hy => ha1_minP y.1 hy
      have hmin_Q_not_m : ∀ x : Q, ¬ m < x.1 → (∀ y : Q, ¬ y < x) → x = a0 ∨ x = a1 := by
        intro x hnm hx
        have hminP : ∀ y : P, ¬ y < x.1 := fun y hy => by
          by_cases hym : y = m
          · exact hnm (hym ▸ hy)
          · exact hx ⟨y, hym⟩ hy
        have hxA : x.1 ∈ A := hMin_eq_A ▸ Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hminP⟩⟩
        exact hA2_mem x ((hLA_mem _).mpr hxA)
      have hB_le4 : B.card ≤ 4 := by omega
      interval_cases hBc : B.card
      · have hgt : 0 < ∑ g ∈ G_fin, (20 * scA (rankCap m g) (g a1) + 4 * scP (rankCap m g) (g a0) (g a1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
          have h2 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin, (20 * scA (rankCap m g) (g a1) + 4 * scP (rankCap m g) (g a0) (g a1)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA2_mem x hxA with rfl | rfl <;> simp [S]
              · have := List.length_pos_of_mem hxB; omega
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
          exact cert_k2_l0 (rankCap m g) (g a0) (g a1) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (hne _ _ (hgetA_ne 0 1 _ _ (by omega)))
        omega
      · let b0 := getB 0 (by omega)
        have hgt : 0 < ∑ g ∈ G_fin,
            (20 * scA (rankCap m g) (g a1) + 5 * scB (rankCap m g) (g b0) + 4 * scP (rankCap m g) (g a0) (g a1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (20 * scA (rankCap m g) (g a1) + 5 * scB (rankCap m g) (g b0) + 4 * scP (rankCap m g) (g a0) (g a1)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g b0 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, b0}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA2_mem x hxA with rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 := by omega
                subst this; have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h0b0]), Finset.sum_insert (by simp [h1b0]), Finset.sum_singleton]
            omega
          exact cert_k2_l1 (rankCap m g) (g a0) (g a1) (g b0) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1 (linExt_mem_Icc hrg b0).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetAB_ne 0 0 _ _)) (hne _ _ (hgetAB_ne 1 0 _ _))
        omega
      · let b0 := getB 0 (by omega)
        let b1 := getB 1 (by omega)
        have hgt : 0 < ∑ g ∈ G_fin,
            (20 * scA (rankCap m g) (g a1) + 5 * scB (rankCap m g) (g b0) +
             4 * scP (rankCap m g) (g a0) (g a1) + scP (rankCap m g) (g b0) (g b1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
          have h4 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
          linarith
        have hle : ∑ g ∈ G_fin,
            (20 * scA (rankCap m g) (g a1) + 5 * scB (rankCap m g) (g b0) +
             4 * scP (rankCap m g) (g a0) (g a1) + scP (rankCap m g) (g b0) (g b1)) ≤ 0 := by
          apply Finset.sum_nonpos; intro g hg
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g b0 ≤ rankCap m g then 1 else 0) +
              (if g b1 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, b0, b1}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA2_mem x hxA with rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 ∨ i = 1 := by omega
                rcases this with rfl | rfl
                · have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b1 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            have h0b1 : a0 ≠ b1 := hgetAB_ne 0 1 _ _
            have h1b1 : a1 ≠ b1 := hgetAB_ne 1 1 _ _
            have hb01 : b0 ≠ b1 := hgetB_ne 0 1 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h0b0, h0b1]), Finset.sum_insert (by simp [h1b0, h1b1]),
                Finset.sum_insert (by simp [hb01]), Finset.sum_singleton]
            omega
          exact cert_k2_l2 (rankCap m g) (g a0) (g a1) (g b0) (g b1) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1
            (linExt_mem_Icc hrg b0).1 (linExt_mem_Icc hrg b1).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega))) (hne _ _ (hgetAB_ne 0 0 _ _))
            (hne _ _ (hgetAB_ne 1 0 _ _)) (hne _ _ (hgetAB_ne 0 1 _ _))
            (hne _ _ (hgetAB_ne 1 1 _ _)) (hne _ _ (hgetB_ne 0 1 _ _ (by omega)))
        omega
      · let b0 := getB 0 (by omega)
        let b1 := getB 1 (by omega)
        let b2 := getB 2 (by omega)
        let score3 : (Q →o ℕ) → ℤ := fun g =>
          15 * scA (rankCap m g) (g a1) + 6 * scB (rankCap m g) (g b0) +
          8 * scP (rankCap m g) (g a0) (g a1) + scP (rankCap m g) (g b0) (g b1) +
          scP (rankCap m g) (g b0) (g b2)
        have hgt : 0 < ∑ g ∈ G_fin, score3 g := by
          dsimp only [score3]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
          have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
          have h3 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
          have h4 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
          have h5 := hpos_P b0 b2 (hLB_ord 0 2 (by omega) (by omega) (by omega))
          linarith
        have hab_incomp : ¬ a0 ≤ a1 ∧ ¬ a1 ≤ a0 :=
          ⟨fun h => ha1_minQ a0 (lt_of_le_of_ne h (hgetA_ne 0 1 _ _ (by omega))),
           fun h => ha0_minQ a1 (lt_of_le_of_ne h (hgetA_ne 1 0 _ _ (by omega)))⟩
        have h2sum : 2 * ∑ g ∈ G_fin, score3 g =
            ∑ g ∈ G_fin.attach, (score3 g.1 + score3 (adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2))) := by
          have hbij : ∑ g ∈ G_fin.attach, score3 (adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2)) =
              ∑ g ∈ G_fin, score3 g := by
            refine Finset.sum_bij (fun g _ => adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2)) ?_ ?_ ?_ ?_
            · intro ⟨g, hg⟩ _; exact (hG _).mpr (adjSwap_range a0 a1 hab_incomp g ((hG g).mp hg))
            · intro ⟨g₁, hg₁⟩ _ ⟨g₂, hg₂⟩ _ heq
              have hge : g₁ = g₂ := by
                rw [← adjSwap_invol a0 a1 hab_incomp g₁ ((hG g₁).mp hg₁),
                    ← adjSwap_invol a0 a1 hab_incomp g₂ ((hG g₂).mp hg₂)]
                congr 1
              exact Subtype.ext hge
            · intro g hg
              let g' := adjSwap a0 a1 hab_incomp g ((hG g).mp hg)
              exact ⟨⟨g', (hG _).mpr (adjSwap_range a0 a1 hab_incomp g ((hG g).mp hg))⟩,
                Finset.mem_attach _ _, adjSwap_invol a0 a1 hab_incomp g ((hG g).mp hg)⟩
            · intro _ _; rfl
          calc 2 * ∑ g ∈ G_fin, score3 g
              = ∑ g ∈ G_fin, score3 g + ∑ g ∈ G_fin, score3 g := by ring
            _ = ∑ g ∈ G_fin.attach, score3 g.1 +
                ∑ g ∈ G_fin.attach, score3 (adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2)) := by
                rw [Finset.sum_attach (s := G_fin) (f := score3), hbij]
            _ = ∑ g ∈ G_fin.attach, (score3 g.1 + score3 (adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2))) := by
                rw [← Finset.sum_add_distrib]
        have hle : ∑ g ∈ G_fin.attach, (score3 g.1 + score3 (adjSwap a0 a1 hab_incomp g.1 ((hG g.1).mp g.2))) ≤ 0 := by
          apply Finset.sum_nonpos; intro ⟨g, hg⟩ _
          have hrg := (hG g).mp hg
          have hne : ∀ u v : Q, u ≠ v → g u ≠ g v := fun u v huv h => huv (linExt_injective hrg h)
          have hnot_m0 : ¬ m < a0.1 := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLA_mem _).mp (List.getElem_mem _))).1).2.1 h.le
          have hnot_m1 : ¬ m < a1.1 := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLA_mem _).mp (List.getElem_mem _))).1).2.1 h.le
          have hr_sw := adjSwap_rankCap m a0 a1 hab_incomp hnot_m0 hnot_m1 g hrg
          have hmin1_g : rankCap m g ≥ 1 → g a0 = 1 ∨ g a1 = 1 := by
            intro hr1
            obtain ⟨x, hx⟩ := exists_elem_of_rank hrg le_rfl (Fintype.card_pos_iff.mpr ⟨a0⟩)
            have hnm : ¬ m < x.1 := fun hlt => lt_irrefl _ ((rankCap_spec m hrg x).mpr (by omega) x hlt)
            rcases hmin_Q_not_m x hnm (rank_one_minimal hrg hx) with rfl | rfl
            · exact Or.inl hx
            · exact Or.inr hx
          have hr_eq : rankCap m g = (if g a0 ≤ rankCap m g then 1 else 0) +
              (if g a1 ≤ rankCap m g then 1 else 0) + (if g b0 ≤ rankCap m g then 1 else 0) +
              (if g b1 ≤ rankCap m g then 1 else 0) + (if g b2 ≤ rankCap m g then 1 else 0) := by
            let S : Finset Q := {a0, a1, b0, b1, b2}
            have hS : ∀ x : Q, ¬ m < x.1 → x ∈ S := fun x hx => by
              rcases hQ_in_AB x hx with hxA | hxB
              · rcases hA2_mem x hxA with rfl | rfl <;> simp [S]
              · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
                have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                rcases this with rfl | rfl | rfl
                · have : x = b0 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b1 := Subtype.ext hxi.symm; subst this; simp [S]
                · have : x = b2 := Subtype.ext hxi.symm; subst this; simp [S]
            conv_lhs => rw [rankCap_eq_card_filter_incomp m hm_min g hrg S hS, Finset.card_filter]
            have h01 : a0 ≠ a1 := hgetA_ne 0 1 _ _ (by omega)
            have h0b0 : a0 ≠ b0 := hgetAB_ne 0 0 _ _
            have h1b0 : a1 ≠ b0 := hgetAB_ne 1 0 _ _
            have h0b1 : a0 ≠ b1 := hgetAB_ne 0 1 _ _
            have h1b1 : a1 ≠ b1 := hgetAB_ne 1 1 _ _
            have h0b2 : a0 ≠ b2 := hgetAB_ne 0 2 _ _
            have h1b2 : a1 ≠ b2 := hgetAB_ne 1 2 _ _
            have hb01 : b0 ≠ b1 := hgetB_ne 0 1 _ _ (by omega)
            have hb02 : b0 ≠ b2 := hgetB_ne 0 2 _ _ (by omega)
            have hb12 : b1 ≠ b2 := hgetB_ne 1 2 _ _ (by omega)
            dsimp only [S]
            rw [Finset.sum_insert (by simp [h01, h0b0, h0b1, h0b2]),
                Finset.sum_insert (by simp [h1b0, h1b1, h1b2]),
                Finset.sum_insert (by simp [hb01, hb02]),
                Finset.sum_insert (by simp [hb12]), Finset.sum_singleton]
            omega
          have hcert := cert_k2_l3 (rankCap m g) (g a0) (g a1) (g b0) (g b1) (g b2) hr_eq
            (linExt_mem_Icc hrg a0).1 (linExt_mem_Icc hrg a1).1
            (linExt_mem_Icc hrg b0).1 (linExt_mem_Icc hrg b1).1 (linExt_mem_Icc hrg b2).1
            (hne _ _ (hgetA_ne 0 1 _ _ (by omega)))
            (hne _ _ (hgetAB_ne 0 0 _ _)) (hne _ _ (hgetAB_ne 1 0 _ _))
            (hne _ _ (hgetAB_ne 0 1 _ _)) (hne _ _ (hgetAB_ne 1 1 _ _))
            (hne _ _ (hgetAB_ne 0 2 _ _)) (hne _ _ (hgetAB_ne 1 2 _ _))
            (hne _ _ (hgetB_ne 0 1 _ _ (by omega))) (hne _ _ (hgetB_ne 0 2 _ _ (by omega)))
            (hne _ _ (hgetB_ne 1 2 _ _ (by omega))) hmin1_g
          by_cases hadj : g a0 + 1 = g a1 ∨ g a1 + 1 = g a0
          · have hsw_a0 : adjSwap a0 a1 hab_incomp g hrg a0 = g a1 := by
              rw [adjSwap_apply_of_adj a0 a1 hab_incomp g hrg hadj, if_pos rfl]
            have hsw_a1 : adjSwap a0 a1 hab_incomp g hrg a1 = g a0 := by
              rw [adjSwap_apply_of_adj a0 a1 hab_incomp g hrg hadj, if_neg (hgetA_ne 0 1 _ _ (by omega)).symm, if_pos rfl]
            have hsw_b0 : adjSwap a0 a1 hab_incomp g hrg b0 = g b0 := by
              rw [adjSwap_apply_of_adj a0 a1 hab_incomp g hrg hadj, if_neg (hgetAB_ne 0 0 _ _).symm, if_neg (hgetAB_ne 1 0 _ _).symm]
            have hsw_b1 : adjSwap a0 a1 hab_incomp g hrg b1 = g b1 := by
              rw [adjSwap_apply_of_adj a0 a1 hab_incomp g hrg hadj, if_neg (hgetAB_ne 0 1 _ _).symm, if_neg (hgetAB_ne 1 1 _ _).symm]
            have hsw_b2 : adjSwap a0 a1 hab_incomp g hrg b2 = g b2 := by
              rw [adjSwap_apply_of_adj a0 a1 hab_incomp g hrg hadj, if_neg (hgetAB_ne 0 2 _ _).symm, if_neg (hgetAB_ne 1 2 _ _).symm]
            dsimp only [score3] at *
            rw [hr_sw, hsw_a0, hsw_a1, hsw_b0, hsw_b1, hsw_b2]
            simpa [hadj] using hcert
          · have hsw_eq : adjSwap a0 a1 hab_incomp g hrg = g := by
              ext x; exact adjSwap_apply_of_not a0 a1 hab_incomp g hrg hadj x
            rw [hsw_eq]
            simp only [if_neg hadj] at hcert
            linarith
        omega
      · let b0 := getB 0 (by omega)
        let b1 := getB 1 (by omega)
        let b2 := getB 2 (by omega)
        let b3 := getB 3 (by omega)
        have hI_eq : ∀ x : Q, ¬ m < x.1 → x = a0 ∨ x = a1 ∨ x = b0 ∨ x = b1 ∨ x = b2 ∨ x = b3 := by
          intro x hnm
          rcases hQ_in_AB x hnm with hxA | hxB
          · rcases hA2_mem x hxA with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxB
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl (Subtype.ext hxi.symm)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext hxi.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext hxi.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext hxi.symm)))))
        have hnd_all : a0 ≠ a1 ∧ a0 ≠ b0 ∧ a0 ≠ b1 ∧ a0 ≠ b2 ∧ a0 ≠ b3 ∧
                       a1 ≠ b0 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a1 ≠ b3 ∧
                       b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 :=
          ⟨hgetA_ne 0 1 _ _ (by omega), hgetAB_ne 0 0 _ _, hgetAB_ne 0 1 _ _, hgetAB_ne 0 2 _ _, hgetAB_ne 0 3 _ _,
           hgetAB_ne 1 0 _ _, hgetAB_ne 1 1 _ _, hgetAB_ne 1 2 _ _, hgetAB_ne 1 3 _ _,
           hgetB_ne 0 1 _ _ (by omega), hgetB_ne 0 2 _ _ (by omega), hgetB_ne 0 3 _ _ (by omega),
           hgetB_ne 1 2 _ _ (by omega), hgetB_ne 1 3 _ _ (by omega), hgetB_ne 2 3 _ _ (by omega)⟩
        have h_not_m : ¬ m < a0.1 ∧ ¬ m < a1.1 ∧ ¬ m < b0.1 ∧ ¬ m < b1.1 ∧ ¬ m < b2.1 ∧ ¬ m < b3.1 :=
          ⟨fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLA_mem _).mp (List.getElem_mem _))).1).2.1 h.le,
           fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLA_mem _).mp (List.getElem_mem _))).1).2.1 h.le,
           fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLB_mem _).mp (List.getElem_mem _))).1).2.1 h.le,
           fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLB_mem _).mp (List.getElem_mem _))).1).2.1 h.le,
           fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLB_mem _).mp (List.getElem_mem _))).1).2.1 h.le,
           fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp ((hLB_mem _).mp (List.getElem_mem _))).1).2.1 h.le⟩
        by_cases ha1b0 : a1 < b0
        · have hle := sum_k2_l4_chain m hm_min a0 a1 b0 b1 b2 b3 hmin_Q_not_m hI_eq
            ha0_minQ ha1_minQ hnd_all h_not_m G_fin hG 20 10 15 2
            (Or.inl ⟨ha1b0, rfl, rfl, rfl, rfl⟩)
          have hgt : 0 < ∑ g ∈ G_fin,
              (let r := rankCap m g
               20 * scA r (g a1) + 10 * scB r (g b0) + 15 * scP r (g a0) (g a1) +
               2 * scP r (g b0) (g b1) + 2 * scP r (g b0) (g b2) + 2 * scP r (g b0) (g b3)) := by
            dsimp only
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
            have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
            have h3 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
            have h4 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
            have h5 := hpos_P b0 b2 (hLB_ord 0 2 (by omega) (by omega) (by omega))
            have h6 := hpos_P b0 b3 (hLB_ord 0 3 (by omega) (by omega) (by omega))
            linarith
          linarith
        · have ha0b0 : a0 < b0 := by
            obtain ⟨u, hu_le, hu_min⟩ : ∃ u : Q, u ≤ b0 ∧ ∀ y : Q, ¬ y < u := by
              obtain ⟨u, hu, hmin⟩ := Finset.exists_minimal (s := Finset.univ.filter (fun z : Q => z ≤ b0))
                ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
              have hu_le : u ≤ b0 := (Finset.mem_filter.mp hu).2
              refine ⟨u, hu_le, fun y hy => hy.not_ge (hmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.le.trans hu_le⟩) hy.le)⟩
            have hnm_u : ¬ m < u.1 := fun hlt => h_not_m.2.2.1 (lt_of_lt_of_le hlt hu_le)
            rcases hmin_Q_not_m u hnm_u hu_min with rfl | rfl
            · exact lt_of_le_of_ne hu_le hnd_all.2.1
            · exact absurd (lt_of_le_of_ne hu_le hnd_all.2.2.2.2.2.1) ha1b0
          have hle := sum_k2_l4_chain m hm_min a0 a1 b0 b1 b2 b3 hmin_Q_not_m hI_eq
            ha0_minQ ha1_minQ hnd_all h_not_m G_fin hG 15 6 13 1
            (Or.inr ⟨ha1b0, ha0b0, rfl, rfl, rfl, rfl⟩)
          have hgt : 0 < ∑ g ∈ G_fin,
              (let r := rankCap m g
               15 * scA r (g a1) + 6 * scB r (g b0) + 13 * scP r (g a0) (g a1) +
               1 * scP r (g b0) (g b1) + 1 * scP r (g b0) (g b2) + 1 * scP r (g b0) (g b3)) := by
            dsimp only
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 := hpos_A a1 (hgetA_prec 1 (by omega))
            have h2 := hpos_B b0 (hgetB_prec 0 (by omega))
            have h3 := hpos_P a0 a1 (hLA_ord 0 1 (by omega) (by omega) (by omega))
            have h4 := hpos_P b0 b1 (hLB_ord 0 1 (by omega) (by omega) (by omega))
            have h5 := hpos_P b0 b2 (hLB_ord 0 2 (by omega) (by omega) (by omega))
            have h6 := hpos_P b0 b3 (hLB_ord 0 3 (by omega) (by omega) (by omega))
            linarith
          linarith

end

end C1323R3H1R1H1

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H1 :=
  C1323R3H1R1H1.main_proof
