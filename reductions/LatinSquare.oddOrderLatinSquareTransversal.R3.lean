import FormalConjectures.Paper.LatinSquare

/-!
# Odd Latin transversals via parity covers and even configurations
Author: Ethan
Credit: @Ethant35

A support hits every line oddly if every row, column and symbol occurs an
odd number of times. H1 asks for such a support with at most n + 2 cells.
At this size each of the three families has exactly one line with three
hits, unless the support is already a transversal.

A move toggles a set of cells having even count on every line. Such a
move improves the size precisely when more than half its cells are already
selected. H2 asks for a minimal even move on a support of excess two, after
ruling out all improvements that use at most two new cells.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3

open Finset LatinSquare
open scoped symmDiff

/-- Find a small support with odd line counts. There is no injectivity
condition on the support. The three maps label rows, columns, and symbols. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ L : LatinSquare n,
    let π : Fin 3 → (Fin n × Fin n) → Fin n :=
      ![Prod.fst, Prod.snd, fun p => L.mat p.1 p.2]
    ∃ S : Finset (Fin n × Fin n), S.card ≤ n + 2 ∧
      ∀ i x, Odd (S.filter fun p => π i p = x).card

/-- In each family one exceptional line has three hits and all others have one.
Assume every even configuration using at most two new cells meets the support
in at most half its cells. Find an inclusion-minimal nonempty even configuration
with a strict majority in the support. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ∀ L : LatinSquare n,
    let π : Fin 3 → (Fin n × Fin n) → Fin n :=
      ![Prod.fst, Prod.snd, fun p => L.mat p.1 p.2]
    let balanced := fun C : Finset (Fin n × Fin n) =>
      ∀ i x, Even (C.filter fun p => π i p = x).card
    ∀ S : Finset (Fin n × Fin n), S.card = n + 2 →
      (∀ i, ∃ d, ∀ x, (S.filter fun p => π i p = x).card = if x = d then 3 else 1) →
      (∀ C, balanced C → (C \ S).card ≤ 2 → 2 * (C ∩ S).card ≤ C.card) →
      ∃ C, balanced C ∧ (∀ D ⊂ C, D.Nonempty → ¬ balanced D) ∧
        C.card < 2 * (C ∩ S).card

variable {α : Type} [DecidableEq α] {n : ℕ}

/-- Toggling a configuration decreases the support exactly for a strict majority. -/
lemma toggle_card (S C : Finset α) :
    (S ∆ C).card + 2 * (C ∩ S).card = S.card + C.card := by
  have dis : Disjoint (S \ C) (C \ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  change ((S \ C) ∪ (C \ S)).card + 2 * (C ∩ S).card = _
  rw [card_union_of_disjoint dis]
  have left := card_sdiff_add_card_inter S C
  have right := card_sdiff_add_card_inter C S
  rw [Finset.inter_comm S C] at left
  omega

lemma toggle_filter (S C : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S ∆ C).filter p).card + 2 * ((C.filter p) ∩ (S.filter p)).card =
      (S.filter p).card + (C.filter p).card := by
  have eq : (S ∆ C).filter p = S.filter p ∆ C.filter p := by
    ext x
    simp only [mem_filter, mem_symmDiff]
    tauto
  rw [eq]
  exact toggle_card _ _

omit [DecidableEq α] in
/-- Account for the entire excess above one hit per line in a single family. -/
lemma profile (S : Finset α) (f : α → Fin n)
    (odd : ∀ x, Odd (S.filter fun p => f p = x).card) (size : S.card ≤ n + 2) :
    (S.card = n ∧ ∀ x, (S.filter fun p => f p = x).card = 1) ∨
    (S.card = n + 2 ∧ ∃ d, ∀ x, (S.filter fun p => f p = x).card =
      if x = d then 3 else 1) := by
  choose a ha using odd
  have count : S.card = 2 * (∑ x, a x) + n := by
    calc
      S.card = ∑ x, (S.filter fun p => f p = x).card := by
        simpa using (sum_card_fiberwise_eq_card_filter S univ f).symm
      _ = ∑ x, (2 * a x + 1) := Finset.sum_congr rfl fun x _ => ha x
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  have le (x : Fin n) : a x ≤ ∑ y, a y :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ x)
  by_cases zero : ∀ x, a x = 0
  · left
    simp only [zero, sum_const_zero, mul_zero, zero_add] at count
    refine ⟨count, fun x => ?_⟩
    simp [ha, zero]
  · push Not at zero
    obtain ⟨d, hd⟩ := zero
    have ad := le d
    right
    refine ⟨by omega, d, fun x => ?_⟩
    rw [ha]
    split
    · rename_i h
      subst x
      omega
    · rename_i h
      have both : a x + a d ≤ ∑ y, a y := by
        have hsub : ({x,d} : Finset (Fin n)) ⊆ univ := subset_univ _
        simpa [h] using (sum_le_sum_of_subset (f := a) hsub)
      omega

omit [DecidableEq α] in
lemma one_hit_injective (S : Finset α) (f : α → Fin n)
    (hits : ∀ x, (S.filter fun p => f p = x).card = 1) :
    Set.InjOn f (S : Set α) := by
  intro p hp q hq eq
  obtain ⟨a, ha⟩ := card_eq_one.mp (hits (f q))
  have one : p ∈ S.filter fun v => f v = f q := mem_filter.mpr ⟨hp,eq⟩
  have two : q ∈ S.filter fun v => f v = f q := mem_filter.mpr ⟨hq,rfl⟩
  rw [ha, mem_singleton] at one two
  exact one.trans two.symm

/-- Extract the required column selector from three exact incidence counts. -/
lemma transversal_of_one (L : LatinSquare n) (S : Finset (Fin n × Fin n))
    (rows : ∀ x, (S.filter fun p => p.1 = x).card = 1)
    (cols : ∀ x, (S.filter fun p => p.2 = x).card = 1)
    (syms : ∀ x, (S.filter fun p => L.mat p.1 p.2 = x).card = 1) :
    ∃ σ, IsTransversal L σ := by
  have get (x : Fin n) : ∃ y, (x,y) ∈ S := by
    obtain ⟨⟨a,b⟩, hm⟩ := card_pos.mp (show 0 < (S.filter fun p => p.1 = x).card by
      rw [rows]; decide)
    obtain ⟨h, rfl⟩ := mem_filter.mp hm
    exact ⟨b, h⟩
  choose σ hσ using get
  refine ⟨σ, ?_, ?_⟩
  · intro i j eq
    exact congrArg Prod.fst (one_hit_injective S Prod.snd cols (hσ i) (hσ j) eq)
  · intro i j eq
    exact congrArg Prod.fst (one_hit_injective S (fun p => L.mat p.1 p.2)
      syms (hσ i) (hσ j) eq)

theorem main : H1 → H2 → type_of% @LatinSquare.oddOrderLatinSquareTransversal := by
  classical
  intro sparse repair n hn L
  let π : Fin 3 → (Fin n × Fin n) → Fin n :=
    ![Prod.fst, Prod.snd, fun p => L.mat p.1 p.2]
  let cover := fun S : Finset (Fin n × Fin n) =>
    ∀ i x, Odd (S.filter fun p => π i p = x).card
  let balanced := fun C : Finset (Fin n × Fin n) =>
    ∀ i x, Even (C.filter fun p => π i p = x).card
  obtain ⟨T, hsize, hT⟩ := sparse n hn L
  have existsCover : (univ.filter cover).Nonempty :=
    ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
  obtain ⟨S, hS, small⟩ := exists_min_image _ Finset.card existsCover
  have odd : cover S := (mem_filter.mp hS).2
  have size : S.card ≤ n + 2 :=
    (small T (mem_filter.mpr ⟨mem_univ _, hT⟩)).trans hsize
  have stable (C : Finset (Fin n × Fin n)) (hc : balanced C) :
      2 * (C ∩ S).card ≤ C.card := by
    have good : cover (S ∆ C) := by
      intro i x
      have eq := toggle_filter S C (fun p => π i p = x)
      have a := Nat.odd_iff.mp (odd i x)
      have b := Nat.even_iff.mp (hc i x)
      rw [Nat.odd_iff]
      omega
    have le := small (S ∆ C) (mem_filter.mpr ⟨mem_univ _, good⟩)
    have eq := toggle_card S C
    omega
  by_cases exactSize : S.card = n
  · have one (i : Fin 3) (x : Fin n) : (S.filter fun p => π i p = x).card = 1 := by
      rcases profile S (π i) (odd i) size with h | h
      · exact h.2 x
      · have := h.1
        omega
    exact transversal_of_one L S (one 0) (one 1) (one 2)
  · have exc (i : Fin 3) := (profile S (π i) (odd i) size).resolve_left
      (fun h => exactSize h.1)
    obtain ⟨C, hC, _, majority⟩ := repair n hn L S (exc 0).1 (fun i => (exc i).2)
      (fun C hc _ => stable C hc)
    exact False.elim ((not_lt_of_ge (stable C hC)) majority)

/-- A strict majority in an even set survives in one of its minimal even pieces.
The complement in a disjoint splitting is even and the two margins add. -/
lemma refine_majority (π : Fin 3 → α → Fin n) (S C : Finset α)
    (hc : ∀ i x, Even (C.filter fun p => π i p = x).card)
    (win : C.card < 2 * (C ∩ S).card) :
    ∃ R : Finset α, (∀ i x, Even (R.filter fun p => π i p = x).card) ∧
      (∀ D ⊂ R, D.Nonempty → ¬ (∀ i x, Even (D.filter fun p => π i p = x).card)) ∧
      R.card < 2 * (R ∩ S).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases minimal : ∀ D ⊂ C, D.Nonempty →
        ¬ (∀ i x, Even (D.filter fun p => π i p = x).card)
    · exact ⟨C, hc, minimal, win⟩
    push Not at minimal
    obtain ⟨D, sub, ne, hd⟩ := minimal
    by_cases better : D.card < 2 * (D ∩ S).card
    · exact ih D sub hd better
    · apply ih (C \ D) (sdiff_ssubset sub.1 ne)
      · intro i x
        have eq := toggle_filter C D (fun p => π i p = x)
        rw [symmDiff_of_ge (show D ≤ C from sub.1)] at eq
        have a := Nat.even_iff.mp (hc i x)
        have b := Nat.even_iff.mp (hd i x)
        rw [Nat.even_iff]
        omega
      · have sub' : D ∩ S ⊆ C ∩ S := inter_subset_inter sub.1 Subset.rfl
        have count := card_sdiff_add_card_eq_card sub'
        have eq : (C ∩ S) \ (D ∩ S) = (C \ D) ∩ S := by
          ext x
          simp only [mem_sdiff, mem_inter]
          tauto
        rw [eq] at count
        have size := card_sdiff_add_card_eq_card sub.1
        omega

/-- The cells in a transversal meet each of the three kinds of lines once. -/
lemma support_of_transversal (L : LatinSquare n) (σ : Fin n → Fin n)
    (hσ : IsTransversal L σ) :
    let π : Fin 3 → (Fin n × Fin n) → Fin n :=
      ![Prod.fst, Prod.snd, fun p => L.mat p.1 p.2]
    ∃ S : Finset (Fin n × Fin n), S.card = n ∧
      ∀ i x, (S.filter fun p => π i p = x).card = 1 := by
  intro π
  let e (i : Fin n) := (i, σ i)
  have inj : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  refine ⟨univ.image e, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], ?_⟩
  intro i x
  have good : Function.Injective (fun j => π i (e j)) := by
    fin_cases i
    · exact Function.injective_id
    · exact hσ.1
    · exact hσ.2
  obtain ⟨y, hy⟩ := (Finite.surjective_of_injective good) x
  apply card_eq_one.mpr
  refine ⟨e y, ?_⟩
  ext p
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hp, eq⟩
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact congrArg e (good (eq.trans hy.symm))
  · rintro rfl
    exact ⟨mem_image.mpr ⟨y, mem_univ _, rfl⟩, hy⟩

/-- The two hypotheses are also necessary together. In particular, requiring
a minimal even set in the second step costs no extra conjecture. -/
theorem necessary (full : ∀ m : ℕ, Odd m → ∀ L : LatinSquare m, ∃ σ, IsTransversal L σ) :
    H1 ∧ H2 := by
  constructor
  · intro m hm L
    obtain ⟨σ, hσ⟩ := full m hm L
    obtain ⟨T, cnt, one⟩ := support_of_transversal L σ hσ
    refine ⟨T, by omega, ?_⟩
    intro i x
    rw [one i x]
    exact odd_one
  · intro m hm L π balanced S size exceptional _
    obtain ⟨σ, hσ⟩ := full m hm L
    obtain ⟨T, cnt, one⟩ := support_of_transversal L σ hσ
    apply refine_majority π S (S ∆ T)
    · intro i x
      obtain ⟨d, hd⟩ := exceptional i
      have eq := toggle_filter S T (fun p => π i p = x)
      have hit : (T.filter fun p => π i p = x).card = 1 := one i x
      rw [hd x, hit] at eq
      rw [Nat.even_iff]
      split at eq <;> omega
    · have eq := toggle_card S (S ∆ T)
      rw [symmDiff_symmDiff_cancel_left] at eq
      omega

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3
