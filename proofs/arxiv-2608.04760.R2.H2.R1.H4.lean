import OMAReductions.R_arxiv_2608_04760_R2_H2_R1

-- Credit: @gityosnax and the original component authors. Adapted by @pankajarm.
-- Use both merged parts of the induction, sharing their common lemmas and
-- reusing the cyclic gap results in Step2.H2Proof. The target restricted sumset uses A.product A, the
-- same finset as A ×ˢ A, and all four input bounds are unchanged.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/reductions/arxiv-2402.01471.R2.H4.R1.H4.R1.lean (via LTS Wiki)

/-!
# Reduction arxiv-2402.01471.R2.H4.R1.H4.R1

Credit: @gityosnax

Step H4 of arxiv-2402.01471.R2.H4.R1: the case `l ≥ 2k - 2`, `a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture for
every `k ≥ 14`, given the bounds of the other three regimes and this case for `8 ≤ k ≤ 13`. Proved here: the least
counterexample argument (strong induction on `k`): peeling and reflection reduce a counterexample to one generated
from both ends with the endpoint inequalities in both orientations; the residual analysis then leaves the small
seeds, excluded by step H1, or a crossing in both orientations (Lemma 44, proved here) that produces a prefix with
exactly `3p - 7` sums; step H2 identifies that prefix, and the middle-run bound (Lemma 35) gives the contradiction.

* H1: the seed exclusions (Theorems 32 and 34);
* H2: the boundary equality classification (Theorem 43).

Written proof: Theorem 45 of the accompanying notes.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/reductions/arxiv-2402.01471.R2.lean (via LTS Wiki)
-- Preserve the three bounds in the order in which they occur in the H4 hypothesis.
namespace H4Regimes

open OMA.R_arxiv_2608_04760_R2

/-- Small diameter: `l ≤ 2k - 5`. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- The two boundary diameters `2k - 4 ≤ l ≤ 2k - 3`. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- Large diameter `l ≥ 2k - 2` with second largest element `a_{k-2} < 2k - 4`. -/
def H3 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- `|2^A| ≥ 2k - 3`: the sums of the least element with the others, and of the largest element with the others
except the least, are `2k - 3` distinct restricted sums. -/
theorem two_mul_card_sub_three_le (A : Finset ℕ) (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  set m := A.min' hne with hm
  set M := A.max' hne with hM
  have hmA : m ∈ A := A.min'_mem hne
  have hMA : M ∈ A := A.max'_mem hne
  have hmM : m < M := A.min'_lt_max'_of_card (by omega)
  set S1 := (A.erase m).image (fun a => m + a) with hS1
  set S2 := ((A.erase m).erase M).image (fun a => a + M) with hS2
  have h1 : S1 ⊆ OMA.S_arxiv_2608_04760.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact add_mem_restrictedSumset hmA (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm
  have h2 : S2 ⊆ OMA.S_arxiv_2608_04760.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    have ha' := Finset.mem_of_mem_erase ha
    exact add_mem_restrictedSumset (Finset.mem_of_mem_erase ha') hMA (Finset.ne_of_mem_erase ha)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hs2
    have haM : a ≤ M := A.le_max' a (Finset.mem_of_mem_erase ha)
    have hbA : b ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hbm : b ≠ m := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
    have hmb : m ≤ b := A.min'_le b hbA
    omega
  have hc1 : S1.card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective m), Finset.card_erase_of_mem hmA]
  have hc2 : S2.card = A.card - 2 := by
    rw [Finset.card_image_of_injective _ (add_left_injective M),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmM.ne', hMA⟩), Finset.card_erase_of_mem hmA]
    omega
  have hle := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  omega

end H4Regimes

open H4Regimes (two_mul_card_sub_three_le)

/-! ## Common facts about restricted sums and generated sets -/

namespace H4Basic

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2

lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  constructor
  · intro hs
    obtain ⟨⟨a, b⟩, hp, he⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

-- Increasing-pair list implementation, with duplicate sums removed by toFinset.
lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

-- Lemma 2.
lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

lemma reflect_erase (A : Finset ℕ) (l t : ℕ) (hA : ∀ a ∈ A, a ≤ l) (ht : t ≤ l) :
    (A.image (fun a => l-a)).erase (l-t) = (A.erase t).image (fun a => l-a) := by
  ext s
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne,a,ha,rfl⟩
    exact ⟨a,⟨by intro hh; subst a; exact hne rfl,ha⟩,rfl⟩
  · rintro ⟨a,⟨hne,ha⟩,rfl⟩
    refine ⟨?_,a,ha,rfl⟩
    have := hA a ha
    omega

lemma reflection_exposure (A : Finset ℕ) (l : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hc := left_count _ h0R
  have hd := endpoint_count A l hl
  have he := reflect_erase A l l hA (by omega)
  simp only [Nat.sub_self] at he
  have hcs : (restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      (restrictedSumset (A.erase l)).card := by
    rw [he, reflect_sum_card (A.erase l) l (fun a ha => hA a (Finset.mem_of_mem_erase ha))]
  rw [hcs, reflect_sum_card A l hA] at hc
  omega

lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp ht
    have haD : d ∣ a := Finset.gcd_dvd ha (f := id)
    have hbD : d ∣ b := Finset.gcd_dvd hb (f := id)
    have hcD : d ∣ c := Finset.gcd_dvd hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact Nat.dvd_add haD hbD
    exact hnd (by simpa using Nat.dvd_sub hsD hcD)
  have hc : Q.card = A.card-1 := Finset.card_erase_of_mem hl
  have hu := restricted_insert Q l (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_right_injective l)]
  omega

-- Lemma 4. The permitted H3 dependency is explicit.
lemma reflection_h3 (hH3 : H4Regimes.H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

-- Lemma 6. Positivity makes every generating pair strictly earlier.
lemma generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩

lemma generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

lemma generated_prefix (A : Finset ℕ) (x y t : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A.filter (fun a => a ≤ t), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.filter (fun a => a ≤ t)).erase 0) := by
  intro a ha ha0 hax hay
  obtain ⟨haA,hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a haA ha0 hax hay)
  exact mem_restricted.mpr ⟨b,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩,
    c,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hc,by omega⟩⟩,by omega,he⟩

lemma generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)

lemma generated_prefix_gcd (A : Finset ℕ) (x y t : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxt : x ≤ t) (hyt : y ≤ t)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    (A.filter (fun a => a ≤ t)).gcd id = A.gcd id := by
  rw [generated_gcd A x y hx hy hgen]
  exact generated_gcd _ x y (Finset.mem_filter.mpr ⟨hx,hxt⟩)
    (Finset.mem_filter.mpr ⟨hy,hyt⟩) (generated_prefix A x y t hgen)

lemma generated_deletion_gcd (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ A) (hthird : x+y ∈ A) (hseed : Nat.gcd x y = 1) :
    ((A.erase 0).image (fun a => a-x)).gcd id = 1 := by
  apply Nat.eq_one_of_dvd_one
  let d := ((A.erase 0).image (fun a => a-x)).gcd id
  have hdy : d ∣ y := by
    have hm : x+y-x ∈ (A.erase 0).image (fun a => a-x) :=
      Finset.mem_image.mpr ⟨x+y,Finset.mem_erase.mpr ⟨by omega,hthird⟩,rfl⟩
    simpa using (Finset.gcd_dvd hm (f := id))
  have hdiff : d ∣ y-x := Finset.gcd_dvd
    (Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hy⟩,rfl⟩) (f := id)
  have hdx : d ∣ x := by
    have hh := Nat.dvd_sub hdy hdiff
    simpa [Nat.sub_sub_self (Nat.le_of_lt hxy)] using hh
  have hh := Nat.dvd_gcd hdx hdy
  rwa [hseed] at hh

lemma normalized_reflected_gcd (T : Finset ℕ) (t l : ℕ) (ht : t ∈ T) (hl : l ∈ T)
    (hb : ∀ a ∈ T, t ≤ a ∧ a ≤ l) :
    (T.image (fun a => a-t)).gcd id = (T.image (fun a => l-a)).gcd id := by
  have htl := (hb t ht).2
  have h0 : 0 ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨t,ht,by omega⟩
  have hL : l-t ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨l,hl,rfl⟩
  have hbound : ∀ a ∈ T.image (fun a => a-t), a ≤ l-t := by
    intro a ha
    obtain ⟨b,hbT,rfl⟩ := Finset.mem_image.mp ha
    have := hb b hbT
    omega
  have he : (T.image (fun a => a-t)).image (fun a => l-t-a) = T.image (fun a => l-a) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    dsimp
    have := hb a ha
    omega
  have hh := reflect_gcd _ (l-t) h0 hL hbound
  rw [he] at hh
  exact hh.symm

lemma generated_suffix_gcd (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id = 1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hxt : x ≤ l-t) (hyt : y ≤ l-t)
    (hgen : ∀ a ∈ A.image (fun a => l-a), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.image (fun a => l-a)).erase 0)) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id = 1 := by
  have htl := hb t ht
  rw [normalized_reflected_gcd _ t l (Finset.mem_filter.mpr ⟨ht,by omega⟩)
    (Finset.mem_filter.mpr ⟨hl,htl⟩) (by
      intro a ha
      obtain ⟨ha,hlo⟩ := Finset.mem_filter.mp ha
      exact ⟨hlo,hb a ha⟩)]
  have he : (A.filter (fun a => t ≤ a)).image (fun a => l-a) =
      (A.image (fun a => l-a)).filter (fun a => a ≤ l-t) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b,⟨hbA,hbt⟩,rfl⟩
      exact ⟨⟨b,hbA,rfl⟩,by omega⟩
    · rintro ⟨⟨b,hbA,rfl⟩,hbt⟩
      have := hb b hbA
      exact ⟨b,⟨hbA,by omega⟩,rfl⟩
  rw [he, generated_prefix_gcd _ x y (l-t) hx hy hxt hyt hgen,
    reflect_gcd A l h0 hl hb, hg]

-- Lemma 5.
lemma sorted_image_card (a : ℕ → ℕ) (k : ℕ) (S : Finset ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hS : ∀ i ∈ S, i < k) :
    (S.image a).card=S.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with hh | hh | hh
  · have := ha i j hh (hS j hj); omega
  · exact hh
  · have := ha j i hh (hS i hi); omega

lemma sorted_reflection (a : ℕ → ℕ) (k l : ℕ) :
    ((Finset.range k).image a).image (fun x => l-x) =
      (Finset.range k).image (fun i => l-a (k-1-i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-i)=i := by omega
    rw [he]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨a (k-1-i),Finset.mem_image.mpr
      ⟨k-1-i,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩

lemma sorted_reflection_strict (a : ℕ → ℕ) (k l : ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hb : ∀ i, i < k → a i ≤ l) :
    ∀ i j, i < j → j < k → l-a (k-1-i) < l-a (k-1-j) := by
  intro i j hij hj
  have hh := ha (k-1-j) (k-1-i) (by omega) (by omega)
  have hh' := hb (k-1-i) (by omega)
  omega

lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

lemma second_deletion_identity (A : Finset ℕ) (x y : ℕ) (hxy : x ≤ y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (((A.erase 0).image (fun a => a-x)).erase 0).image (fun b => b-(y-x)) =
      ((A.erase 0).erase x).image (fun a => a-y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    have hb0 := Finset.ne_of_mem_erase hb
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
    have hax := hmin a ha
    have han : a ≠ x := by omega
    have hay := hnext a ha han
    exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨han,ha⟩,by omega⟩
  · intro hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    have han := Finset.ne_of_mem_erase ha
    have haP := Finset.mem_of_mem_erase ha
    have hax := hmin a haP
    have hay := hnext a haP han
    exact Finset.mem_image.mpr ⟨a-x,Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_image.mpr ⟨a,haP,rfl⟩⟩,by omega⟩

lemma suffix_gcd_of_right_exposure (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l) (hg : A.gcd id=1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hx0 : 0 < x) (hxy : x < y) (hyt : y ≤ l-t)
    (hmin : ∀ a ∈ (A.image (fun a => l-a)).erase 0, x ≤ a)
    (hnext : ∀ a ∈ (A.image (fun a => l-a)).erase 0, a ≠ x → y ≤ a)
    (he : ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id=1 := by
  have hleft : ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card=2 := by
    rw [reflection_exposure A l hl hb,he]
  have hgen := (left_generated_iff (A.image (fun a => l-a)) x y hx hy hx0 hxy hmin hnext).mp hleft
  exact generated_suffix_gcd A l t x y h0 hl ht hb hg hx hy (by omega) hyt hgen

lemma generated_third (A : Finset ℕ) (x y z : ℕ) (_hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y) : z=x+y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> omega

lemma generated_fourth (A : Finset ℕ) (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0)) (hzlarge : x+y < z)
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y ∨ a=x+y) :
    z=2*x+y ∨ z=x+2*y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> omega

lemma reflect_twice (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).image (fun a => l - a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.sub_sub_self (hA c hc)] using hc
  · intro ha
    exact ⟨l - a, ⟨a, ha, rfl⟩, Nat.sub_sub_self (hA a ha)⟩

end H4Basic

namespace H4Families

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

lemma progression_injective (x y : ℕ) (hy : 0 < y) :
    Function.Injective (fun i : ℕ => x+i*y) := by
  intro i j he
  dsimp at he
  exact Nat.eq_of_mul_eq_mul_right hy (by omega)

lemma progression_residue (x y i : ℕ) : (x+i*y)%y=x%y := by
  simp [Nat.add_mod]

lemma distinct_index_sum (m t : ℕ) (ht : 1 ≤ t) (htm : t+1 ≤ 2*m) :
    ∃ i ≤ m, ∃ j ≤ m, i ≠ j ∧ i+j=t := by
  by_cases h : t ≤ m
  · exact ⟨0,by omega,t,h,by omega,by omega⟩
  · exact ⟨t-m,by omega,m,by omega,by omega,by omega⟩

lemma restricted_progression (m x y : ℕ) (hy : 0 < y) :
    restrictedSumset ((Finset.range (m+1)).image (fun i => x+i*y)) =
      (Finset.Icc 1 (2*m-1)).image (fun t => 2*x+t*y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have hij : i ≠ j := fun hh => hn (congrArg (fun t => x+t*y) hh)
    exact Finset.mem_image.mpr ⟨i+j,Finset.mem_Icc.mpr (by omega),by nlinarith [he]⟩
  · intro hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ht1,htm⟩ := Finset.mem_Icc.mp ht
    obtain ⟨i,hi,j,hj,hij,he⟩ := distinct_index_sum m t ht1 (by omega)
    exact mem_restricted.mpr
      ⟨x+i*y,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
       x+j*y,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,
       fun hh => hij (progression_injective x y hy hh),by nlinarith [he]⟩

lemma progression_step_union (m x y : ℕ) :
    (Finset.range (m+1)).image (fun i => x+i*y) ∪
      ((Finset.range (m+1)).image (fun i => x+i*y)).image (fun a => y+a) =
      (Finset.range (m+2)).image (fun i => x+i*y) := by
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),by ring⟩
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    have hi := Finset.mem_range.mp hi
    by_cases h : i ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · have he : i=m+1 := by omega
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨x+m*y,Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [he]
      ring

lemma restricted_two_insert (P : Finset ℕ) (x y : ℕ)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : x ≠ y) :
    restrictedSumset (insert x (insert y P)) =
      (restrictedSumset P ∪ P.image (fun a => x+a)) ∪
      (P.image (fun a => y+a) ∪ {x+y}) := by
  rw [restricted_insert _ x (by simp [hx,hxy]),restricted_insert _ y hy,Finset.image_insert]
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

-- Lemma 7, parameterized by the last progression index m=k-3.
lemma family_one (m x y : ℕ) (hm : 2 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))).card=m+3 ∧
    (restrictedSumset (insert 0 (insert y
      ((Finset.range (m+1)).image (fun i => x+i*y))))).card=3*m+2 := by
  let P := (Finset.range (m+1)).image (fun i => x+i*y)
  let T := (Finset.range (m+2)).image (fun i => x+i*y)
  let U := (Finset.Icc 1 (2*m-1)).image (fun i => 2*x+i*y)
  have hy : 0 < y := by omega
  have h0P : 0 ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    omega
  have hyP : y ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have he' := congrArg (fun a => a%y) he
    rw [progression_residue, Nat.mod_self, Nat.mod_eq_of_lt hxy] at he'
    omega
  have hPcard : P.card=m+1 := by
    rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
  constructor
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,h0P⟩),Finset.card_insert_of_notMem hyP,hPcard]
  · have hset : restrictedSumset (insert 0 (insert y P)) = (T ∪ U) ∪ {y} := by
      rw [restricted_two_insert P 0 y h0P hyP (by omega), restricted_progression m x y hy]
      have he := progression_step_union m x y
      change P ∪ P.image (fun a => y+a) = T at he
      simp only [Nat.zero_add,Finset.image_id']
      rw [← he]
      ext s
      simp only [Finset.mem_union,Finset.mem_singleton]
      tauto
    have hdTU : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,progression_residue] at he'
      have hxmod := Nat.mod_eq_of_lt hxy
      rw [hxmod] at he'
      by_cases hh : 2*x < y
      · rw [Nat.mod_eq_of_lt hh] at he'; omega
      · have hle : y ≤ 2*x := by omega
        rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega)] at he'
        omega
    have hyT : y ∉ T := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,Nat.mod_self,Nat.mod_eq_of_lt hxy] at he'
      omega
    have hyU : y ∉ U := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have hi := (Finset.mem_Icc.mp hi).1
      nlinarith
    have hd : Disjoint (T ∪ U) {y} := by
      simp only [Finset.disjoint_singleton_right,Finset.mem_union]
      tauto
    change (restrictedSumset (insert 0 (insert y P))).card=3*m+2
    rw [hset,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hdTU]
    have hT : T.card=m+2 := by
      rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
    have hU : U.card=2*m-1 := by
      rw [Finset.card_image_of_injective _ (progression_injective (2*x) y hy),Nat.card_Icc]
      omega
    rw [hT,hU,Finset.card_singleton]
    omega

lemma double_residue_ne (x y : ℕ) (hx : 0 < x) (hxy : x < y) : (2*x)%y ≠ x := by
  intro he
  by_cases hh : 2*x < y
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : y ≤ 2*x),Nat.mod_eq_of_lt (by omega)] at he
    omega

lemma residue_representation (a x y : ℕ) (he : a%y=x) : a=x+(a/y)*y := by
  have hh := Nat.mod_add_div a y
  rw [he] at hh
  nlinarith

lemma regular_predecessor (A : Finset ℕ) (x y i : ℕ) (hx : 0 < x) (hxy : x < y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x)
    (hi : x+(i+1)*y ∈ A) : x+i*y ∈ A := by
  have hy : 0 < y := by omega
  have hiy : x+(i+1)*y ≠ y := by nlinarith
  obtain ⟨a,ha,b,hb,ha0,hab,hbt,he⟩ := generated_pair_earlier A
    (hgen _ hi (by nlinarith) (by nlinarith) hiy)
  by_cases hay : a=y
  · have hb' : b=x+i*y := by nlinarith [he]
    exact hb' ▸ hb
  by_cases hby : b=y
  · have ha' : a=x+i*y := by nlinarith [he]
    exact ha' ▸ ha
  have ham := hregular a ha (by omega) hay
  have hbm := hregular b hb (by omega) hby
  have hh := congrArg (fun a => a%y) he
  rw [Nat.add_mod a b y,ham,hbm,progression_residue,Nat.mod_eq_of_lt hxy] at hh
  have hdouble : (2*x)%y=x := by
    have he : 2*x=x+x := by omega
    rwa [he]
  exact False.elim (double_residue_ne x y hx hxy hdouble)

lemma regular_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hyA : y ∈ A) (hfourth : x+2*y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x) :
    ∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y))) := by
  have hne : A.Nonempty := ⟨0,h0⟩
  let l := A.max' hne
  have hl : l ∈ A := Finset.max'_mem _ hne
  have hbound : ∀ a ∈ A, a ≤ l := fun a ha => Finset.le_max' _ a ha
  have hlarge := hbound (x+2*y) hfourth
  have hlreg := hregular l hl (by omega) (by omega)
  let m := l/y
  have hlrep : l=x+m*y := residue_representation l x y hlreg
  have hm : 2 ≤ m := by nlinarith
  have hdown : ∀ j, j ≤ m → x+(m-j)*y ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using (hlrep ▸ hl)
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have he : m-j=(m-(j+1))+1 := by omega
      rw [he] at hh
      exact regular_predecessor A x y (m-(j+1)) hx hxy hgen hregular hh
  refine ⟨m,hm,?_⟩
  ext a
  constructor
  · intro ha
    by_cases ha0 : a=0
    · exact Finset.mem_insert.mpr (Or.inl ha0)
    by_cases hay : a=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hay))
    have har := residue_representation a x y (hregular a ha ha0 hay)
    have hal := hbound a ha
    have hi : a/y ≤ m := by nlinarith
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a/y,Finset.mem_range.mpr (by omega),har.symm⟩))
  · intro ha
    rcases Finset.mem_insert.mp ha with ha0 | ha
    · simpa [ha0] using h0
    rcases Finset.mem_insert.mp ha with hay | ha
    · simpa [hay] using hyA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hi := Finset.mem_range.mp hi
    have hh := hdown (m-i) (by omega)
    simpa only [Nat.sub_sub_self (by omega : i ≤ m)] using hh

lemma coprime_not_double (x y : ℕ) (hcop : Nat.gcd x y=1) (hne : x ≠ 1 ∨ y ≠ 2) : y ≠ 2*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (by rw [he]; exact dvd_mul_left x 2)
  rw [hcop] at hd
  have hx : x=1 := Nat.eq_one_of_dvd_one hd
  rcases hne with h | h <;> omega

-- Lemma 8, stated through the first five values of the normalized set.
lemma four_exposed_or_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (hne : x ≠ 1 ∨ y ≠ 2) :
    (∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))) ∨
    4 ≤ (((A.erase 0).image (fun a => a-x)).erase 0 \
      restrictedSumset (((A.erase 0).image (fun a => a-x)).erase 0)).card := by
  have hy : 0 < y := by omega
  have hcop : Nat.gcd x y=1 := by rw [← generated_gcd A x y hxA hyA hgen,hg]
  have hnd := coprime_not_double x y hcop hne
  by_cases hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x
  · exact Or.inl (regular_family A x y hx hxy h0 hyA hfourth hgen hregular)
  right
  push Not at hregular
  obtain ⟨w,hw,hw0,hwy,hwm⟩ := hregular
  let D := A.filter (fun a => a ≠ 0 ∧ a ≠ y ∧ a%y ≠ x)
  have hD : D.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw0,hwy,hwm⟩⟩
  let z := D.min' hD
  have hzD : z ∈ D := Finset.min'_mem _ hD
  obtain ⟨hzA,hz0,hzy,hzm⟩ := Finset.mem_filter.mp hzD
  have hzx : z ≠ x := by intro he; exact hzm (by rw [he,Nat.mod_eq_of_lt hxy])
  have hreg (a : ℕ) (ha : a ∈ A) (haz : a < z) (ha0 : a ≠ 0) (hay : a ≠ y) : a%y=x := by
    by_contra hh
    have hd : a ∈ D := Finset.mem_filter.mpr ⟨ha,ha0,hay,hh⟩
    have hh := Finset.min'_le _ a hd
    change z ≤ a at hh
    omega
  have hzbig : x+2*y < z := by
    by_contra hn
    have hzle : z ≤ x+2*y := by omega
    by_cases he : z=x+2*y
    · exact hzm (by rw [he,progression_residue,Nat.mod_eq_of_lt hxy])
    · rcases hprefix z hzA (by omega) with hh | hh | hh | hh
      · exact hz0 hh
      · exact hzx hh
      · exact hzy hh
      · exact hzm (by rw [hh]; simpa using (progression_residue x y 1).trans (Nat.mod_eq_of_lt hxy))
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A (hgen z hzA hz0 hzx hzy)
  have hay : a ≠ y := by
    intro hh
    have hby : b ≠ y := by omega
    have hbm := hreg b hb hbz (by omega) hby
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,hbm]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have hby : b ≠ y := by
    intro hh
    have ham := hreg a ha (by omega) (by omega) (by omega)
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,ham]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have har := residue_representation a x y (hreg a ha (by omega) (by omega) hay)
  have hbr := residue_representation b x y (hreg b hb hbz (by omega) hby)
  have hzrep : z-x=x+(a/y+b/y)*y := by
    have hh : z=2*x+(a/y+b/y)*y := by nlinarith [he]
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hminA (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : x ≤ c := by
    by_cases ht : c < x+2*y
    · rcases hprefix c hc ht with hh | hh | hh | hh <;> omega
    · omega
  have hBmem (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : c-x ∈ B :=
    Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hc0,hc⟩,rfl⟩
  have hpB : y-x ∈ B := hBmem y hyA (by omega)
  have hqB : y ∈ B := by simpa using hBmem (x+y) hthird (by omega)
  have hrB : 2*y ∈ B := by simpa using hBmem (x+2*y) hfourth (by omega)
  have hsB : z-x ∈ B := hBmem z hzA hz0
  have hBsmall (c : ℕ) (hc : c ∈ B.erase 0) (hct : c < 2*y) : c=y-x ∨ c=y := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    have hdt : d < x+2*y := by omega
    rcases hprefix d hdA hdt with hh | hh | hh | hh <;> omega
  have hBmin (c : ℕ) (hc : c ∈ B.erase 0) : y-x ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hBnext (c : ℕ) (hc : c ∈ B.erase 0) (hne : c ≠ y-x) : y ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hpq := two_left_exposed B (y-x) y hpB hqB (by omega) (by omega) hBmin hBnext
  have hr : 2*y ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hcP : c ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hc⟩
    have hdP : d ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hd⟩
    have hc' := hBsmall c hcP (by omega)
    have hd' := hBsmall d hdP hdt
    rcases hc' with hh | hh <;> rcases hd' with hh' | hh' <;> omega
  have hres (c : ℕ) (hc : c ∈ B.erase 0) (hcz : c < z-x) : c=y-x ∨ c%y=0 := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    by_cases hdy : d=y
    · left; omega
    right
    have hdreg := hreg d hdA (by omega) (Finset.ne_of_mem_erase hd) hdy
    have hdrep := residue_representation d x y hdreg
    have hcE : c=(d/y)*y := by omega
    rw [hcE,Nat.mul_mod,Nat.mod_self]
    simp
  have hs : z-x ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hc' := hres c (Finset.mem_erase.mpr ⟨by omega,hc⟩) (by omega)
    have hd' := hres d (Finset.mem_erase.mpr ⟨by omega,hd⟩) hdt
    have hzmod : (z-x)%y=x := by rw [hzrep,progression_residue,Nat.mod_eq_of_lt hxy]
    have hm := congrArg (fun a => a%y) he
    rw [Nat.add_mod,hzmod] at hm
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
    · omega
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.add_zero,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.zero_add,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd'] at hm
      simp at hm
      omega
  have hsub : ({y-x,y,2*y,z-x} : Finset ℕ) ⊆ B.erase 0 \ restrictedSumset (B.erase 0) := by
    intro s hs'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs'
    rcases hs' with hs' | hs' | hs' | hs' <;> subst s
    · exact hpq (by simp)
    · exact hpq (by simp)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hrB⟩,hr⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hsB⟩,hs⟩
  have hfour : ({y-x,y,2*y,z-x} : Finset ℕ).card=4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),Finset.card_singleton]
  have hh := Finset.card_le_card hsub
  change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card
  omega

end H4Families

namespace H4Induction

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

-- Lemma 10. No statement at cardinality seven is assumed or obtained.
lemma usable_induction (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

-- Lemma 11, with the first positive and penultimate elements identified by bounds.
lemma peeling (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (Finset.mem_erase.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := Finset.mem_image.mp ha
    have := hb b (Finset.mem_of_mem_erase hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [Finset.card_erase_of_mem hl,hc]
  have hQ0 : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega

-- Lemma 12, the gcd branch as a reusable two-deletion count.
lemma second_deletion_gcd (A B : Finset ℕ) (x k : ℕ)
    (hk : 6 ≤ k) (hc : A.card=k) (hBc : B.card=k-1)
    (h0 : 0 ∈ B) (hx : x ∈ B.erase 0) (hmin : ∀ a ∈ B.erase 0, x ≤ a)
    (hg : B.gcd id=1) (hd : 1 < ((B.erase 0).image (fun a => a-x)).gcd id)
    (hcount : (restrictedSumset A).card=(restrictedSumset B).card+2) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := left_gcd_bound B x (by omega) h0 hx hmin hg hd
  omega

-- Lemma 12, the diameter branch after the four exposed sums are supplied.
lemma four_new_sums (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A C : Finset ℕ) (d : ℕ) (hk : 10 ≤ k) (hc : C.card=k-2)
    (h0 : 0 ∈ C) (hd : d ∈ C) (hb : ∀ a ∈ C, a ≤ d) (hg : C.gcd id=1)
    (hdiam : 2*k ≤ d+9) (hnew : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 C d
    (by omega) (by omega) h0 hd hb hg (by omega)
  omega

-- Lemma 12, gcd branch with only the weaker k ≥ 6 size condition.
lemma second_gcd_peeling (A : Finset ℕ) (x y k : ℕ) (hk : 6 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A) (hthird : x+y ∈ A)
    (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hCg : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id) :
    3*k-7 ≤ (restrictedSumset A).card := by
  let B := (A.erase 0).image (fun a => a-x)
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBy : y-x ∈ B.erase 0 := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hyA⟩,rfl⟩⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hb
    have hbn : b ≠ x := by omega
    have hby := hnext b hb hbn
    omega
  have hBg : B.gcd id=1 := generated_deletion_gcd A x y hx hxy hyA hthird
    (by rw [← generated_gcd A x y hxA hyA hgen,hg])
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hBd : 1 < ((B.erase 0).image (fun a => a-(y-x))).gcd id := by
    change 1 < ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x))).gcd id
    rw [hidentity]
    exact hCg
  have hcount : (restrictedSumset A).card=(restrictedSumset B).card+2 := by
    rw [normalized_left_count A x h0 hmin,he]
  exact second_deletion_gcd A B (y-x) k hk hc hBc hB0 hBy hBmin hBg hBd hcount

-- Lemma 12 in full, with C displayed inline and the exceptional family handled exactly.
lemma four_new_branch (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2)
    (hbranch : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hmin : ∀ a ∈ A.erase 0, x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a := by
    intro a ha han
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hgen := (left_generated_iff A x y hxA hyA hx hxy hmin hnext).mp he
  rcases hbranch with hgC | hdiam
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  let B := (A.erase 0).image (fun a => a-x)
  let C := ((A.erase 0).erase x).image (fun a => a-y)
  by_cases hgC : 1 < C.gcd id
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  rcases H4Families.four_exposed_or_family A x y hx hxy h0 hxA hyA hthird hfourth hprefix hgen hg hne with hfamily | hnew
  · obtain ⟨m,hm,hA⟩ := hfamily
    have hh := H4Families.family_one m x y hm hx hxy
    rw [← hA] at hh
    omega
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hyP : y ∈ (A.erase 0).erase x := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hyA⟩⟩
  have hCmin : ∀ a ∈ (A.erase 0).erase x, y ≤ a :=
    fun a ha => hnext a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  have hCc : C.card=k-2 := by
    rw [normalize_card _ _ hCmin,Finset.card_erase_of_mem hxP,Finset.card_erase_of_mem h0,hc]
    omega
  have hlbig := hb (x+2*y) hfourth
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨y,hyP,by omega⟩
  have hCL : l-y ∈ C := Finset.mem_image.mpr
    ⟨l,Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hl⟩⟩,rfl⟩
  have hCb : ∀ a ∈ C, a ≤ l-y := by
    intro a ha
    obtain ⟨b,hbC,rfl⟩ := Finset.mem_image.mp ha
    have hbA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbC)
    have hh := hb b hbA
    omega
  have hCgpos := gcd_pos_of_pos_mem C (l-y) hCL (by omega)
  have hCg1 : C.gcd id=1 := by omega
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hbP,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hbP
    have hbn : b ≠ x := by omega
    have hby := hnext b hbP hbn
    omega
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hcountA := normalized_left_count A x h0 hmin
  rw [he] at hcountA
  have hcountB := normalized_left_count B (y-x) hB0 hBmin
  change (restrictedSumset B).card =
    (restrictedSumset ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x)))).card + _ at hcountB
  rw [hidentity] at hcountB
  have htotal : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card := by
    change (restrictedSumset A).card=(restrictedSumset B).card+2 at hcountA
    change (restrictedSumset B).card=(restrictedSumset C).card+_ at hcountB
    change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card at hnew
    omega
  exact four_new_sums k hH1 hH2 hH3 SmallerH4 A C (l-y) hk hCc hC0 hCL hCb hCg1 hdiam htotal

end H4Induction

namespace H4Overlap

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H4Induction

-- Lemma 26, with prefix and suffix cutoffs in value coordinates.
lemma restricted_overlap (A : Finset ℕ) (u v : ℕ) :
    restrictedSumset (A.filter (fun a => a ≤ v)) ∩
      restrictedSumset (A.filter (fun a => u ≤ a)) =
      restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsP,hsQ⟩ := Finset.mem_inter.mp hs
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsP
    obtain ⟨c,hc,d,hd,hcd,he'⟩ := mem_restricted_lt.mp hsQ
    obtain ⟨haA,hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA,hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA,huc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdA,hud⟩ := Finset.mem_filter.mp hd
    by_cases hua : u ≤ a
    · exact mem_restricted_lt.mpr ⟨a,Finset.mem_filter.mpr ⟨haA,hua,hav⟩,
        b,Finset.mem_filter.mpr ⟨hbA,by omega,hbv⟩,hab,he⟩
    · have hdv : d ≤ v := by omega
      exact mem_restricted_lt.mpr ⟨c,Finset.mem_filter.mpr ⟨hcA,huc,by omega⟩,
        d,Finset.mem_filter.mpr ⟨hdA,hud,hdv⟩,hcd,he'⟩
  · intro hs
    apply Finset.mem_inter.mpr
    constructor
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hv⟩
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hu⟩

lemma overlap_count (A : Finset ℕ) (u v : ℕ) :
    (restrictedSumset (A.filter (fun a => a ≤ v))).card +
      (restrictedSumset (A.filter (fun a => u ≤ a))).card ≤
      (restrictedSumset A).card + (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card := by
  have hsub : restrictedSumset (A.filter (fun a => a ≤ v)) ∪
      restrictedSumset (A.filter (fun a => u ≤ a)) ⊆ restrictedSumset A :=
    Finset.union_subset (restricted_mono (Finset.filter_subset _ _))
      (restricted_mono (Finset.filter_subset _ _))
  have hh := Finset.card_le_card hsub
  have he := Finset.card_union_add_card_inter
    (restrictedSumset (A.filter (fun a => a ≤ v)))
    (restrictedSumset (A.filter (fun a => u ≤ a)))
  rw [restricted_overlap] at he
  omega

lemma four_consecutive_sums (u : ℕ) :
    (restrictedSumset (Finset.Icc u (u+3))).card=5 := by
  have he : Finset.Icc u (u+3) = ({0,1,2,3} : Finset ℕ).image (fun a => u+a) := by
    ext a
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ha
      have hh : a=u ∨ a=u+1 ∨ a=u+2 ∨ a=u+3 := by omega
      rcases hh with hh | hh | hh | hh
      · exact ⟨0,by simp,by omega⟩
      · exact ⟨1,by simp,by omega⟩
      · exact ⟨2,by simp,by omega⟩
      · exact ⟨3,by simp,by omega⟩
    · rintro ⟨b,hb,rfl⟩
      rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [he,translate_card]
  decide

lemma run_prefix (A : Finset ℕ) (b m r : ℕ) (hb : 2 ≤ b) (hr : r < m)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1) :
    A.filter (fun a => a ≤ b+r) = insert 0 (insert 1 (Finset.Icc b (b+r))) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_Icc]
  constructor
  · rintro ⟨ha,hat⟩
    by_cases h : a < b
    · rcases hsmall a ha h with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨by omega,hat⟩)
  · rintro (ha | ha | ha)
    · subst a; exact ⟨h0,by omega⟩
    · subst a; exact ⟨h1,by omega⟩
    · exact ⟨hrun (Finset.mem_Icc.mpr (by omega)),ha.2⟩

lemma run_prefix_card (A : Finset ℕ) (b m r : ℕ) (hb : 2 ≤ b) (hr : r < m)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1) :
    (A.filter (fun a => a ≤ b+r)).card=r+3 := by
  rw [run_prefix A b m r hb hr h0 h1 hrun hsmall,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_Icc]; omega),Nat.card_Icc]
  omega

lemma filter_partition_card (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (A.filter p).card+(A.filter (fun a => ¬ p a)).card=A.card := by
  have he : A.filter p ∪ A.filter (fun a => ¬ p a)=A := by
    ext a
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hd : Disjoint (A.filter p) (A.filter (fun a => ¬ p a)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.card_union_of_disjoint hd,he]

lemma outer_middle_run (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l b m delta : ℕ) (hc : A.card=k)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hl : l ∈ A) (hbound : ∀ a ∈ A, a ≤ l)
    (hb : 8 ≤ b) (hroom : m+6 ≤ k) (hdelta : l+2=2*k+delta)
    (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1)
    (hlong : max 6 (b-delta-3) ≤ m) : 3*k-7 ≤ (restrictedSumset A).card := by
  let j := max 7 (b-delta-2)
  let i := j-3
  let u := b+i-2
  let v := b+j-2
  have hj : 7 ≤ j ∧ j ≤ m+1 ∧ j ≤ b+1 ∧ b ≤ delta+j+2 := by
    dsimp [j]
    omega
  have hi : 4 ≤ i ∧ i+3=j := by dsimp [i]; omega
  have huv : u+3=v := by dsimp [u,v]; omega
  have hu : b ≤ u ∧ u+3 ≤ b+m-1 := by dsimp [u]; omega
  have hv : b ≤ v ∧ v ≤ b+m-1 := by omega
  let P := A.filter (fun a => a ≤ v)
  let Q := A.filter (fun a => u ≤ a)
  let C := Q.image (fun a => a-u)
  have hPc : P.card=j+1 := by
    have hh := run_prefix_card A b m (j-2) (by omega) (by omega) h0 h1 hrun hsmall
    have he : b+(j-2)=v := by dsimp [v]; omega
    rw [he] at hh
    change (A.filter (fun a => a ≤ v)).card=j+1
    omega
  have hBefore : (A.filter (fun a => a < u)).card=i := by
    have hh := run_prefix_card A b m (i-3) (by omega) (by omega) h0 h1 hrun hsmall
    have hiu : b+(i-3)+1=u := by change b+(i-3)+1=b+i-2; omega
    have he : A.filter (fun a => a < u) = A.filter (fun a => a ≤ b+(i-3)) := by
      ext a
      simp only [Finset.mem_filter, ← hiu, Nat.lt_succ_iff]
    rw [he]
    omega
  have hQc : Q.card=k-i := by
    have hh := filter_partition_card A ( fun a => a < u)
    have he : A.filter (fun a => ¬ a < u) = Q := by
      change A.filter (fun a => ¬ a < u) = A.filter (fun a => u ≤ a)
      ext a; simp only [Finset.mem_filter, not_lt]
    rw [he,hBefore,hc] at hh
    omega
  have hCmin : ∀ a ∈ Q, u ≤ a := fun a ha => (Finset.mem_filter.mp ha).2
  have hCc : C.card=k-i := by rw [normalize_card Q u hCmin,hQc]
  have huA : u ∈ A := hrun (Finset.mem_Icc.mpr (by omega))
  have hvA : v ∈ A := hrun (Finset.mem_Icc.mpr hv)
  have hu1A : u+1 ∈ A := hrun (Finset.mem_Icc.mpr (by omega))
  have hul : u ≤ l := hbound u huA
  have hP0 : 0 ∈ P := Finset.mem_filter.mpr ⟨h0,by omega⟩
  have hPv : v ∈ P := Finset.mem_filter.mpr ⟨hvA,by omega⟩
  have hP1 : 1 ∈ P := Finset.mem_filter.mpr ⟨h1,by omega⟩
  have hPg : P.gcd id=1 := Nat.eq_one_of_dvd_one (Finset.gcd_dvd hP1 (f := id))
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨huA,by omega⟩,by omega⟩
  have hCL : l-u ∈ C := Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hul⟩,rfl⟩
  have hC1 : 1 ∈ C := Finset.mem_image.mpr ⟨u+1,Finset.mem_filter.mpr ⟨hu1A,by omega⟩,by omega⟩
  have hCg : C.gcd id=1 := Nat.eq_one_of_dvd_one (Finset.gcd_dvd hC1 (f := id))
  have hCb : ∀ a ∈ C, a ≤ l-u := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have hh := hbound z (Finset.mem_filter.mp hz).1
    omega
  have hPsum := usable_induction k hH1 hH2 hH3 SmallerH4 P v
    (by omega) (by omega) hP0 hPv (fun a ha => (Finset.mem_filter.mp ha).2) hPg (by dsimp [v]; omega)
  have hCsum := usable_induction k hH1 hH2 hH3 SmallerH4 C (l-u)
    (by omega) (by omega) hC0 hCL hCb hCg (by dsimp [u]; omega)
  have hnorm : (restrictedSumset C).card=(restrictedSumset Q).card := normalize_sum_card Q u hCmin
  have hI : A.filter (fun a => u ≤ a ∧ a ≤ v) = Finset.Icc u (u+3) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨ha,haU,haV⟩; omega
    · intro ha
      exact ⟨hrun (Finset.mem_Icc.mpr (by omega)),by omega⟩
  have hIsum : (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card=5 := by
    rw [hI,four_consecutive_sums]
  have hcount := overlap_count A u v
  change (restrictedSumset P).card+(restrictedSumset Q).card ≤ _ at hcount
  omega

end H4Overlap

namespace H4Boundary

open OMA.R_arxiv_2608_04760_R2_H2_R1.Step2
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H2Proof

lemma interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p ≤ t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (Finset.Icc p (t - p)).card ≤ 2 * (C ∩ Finset.Icc p (t - p)).card) :
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ Finset.Icc p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := Finset.Icc p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p ≤ x ∧ x ≤ t - p := by
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxC, Finset.mem_Icc.mp hxI⟩
  have hF : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · exact (Finset.mem_inter.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyb := hE y hy
      exact Finset.mem_Icc.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, Finset.mem_singleton]
    omega
  have hcap : (E ∩ F).card ≤ (t + 1) % 2 := by
    have hh := Finset.card_le_card hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, Finset.card_singleton] at hh
      omega
    · rw [if_neg ht, Finset.card_empty] at hh
      omega
  have huc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  change I.card ≤ 2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine Finset.mem_image.mpr ⟨t - x,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases Finset.mem_union.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x ≠ t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

lemma interval_capacity (X : Finset ℕ) (a t : ℕ) (ha : 2*a ≤ t)
    (hm : t ∉ restrictedSumset X) :
    2*(X ∩ Finset.Icc a (t-a)).card ≤ t-2*a+1+(t+1)%2 := by
  by_cases hd : (Finset.Icc a (t-a)).card ≤ 2*(X ∩ Finset.Icc a (t-a)).card
  · exact (interval_reflection X a t ha hm hd).2.le
  · rw [Nat.card_Icc] at hd
    omega

lemma split_at_hole (X : Finset ℕ) (d w : ℕ) (hb : ∀ x ∈ X, x ≤ d)
    (hw : w ≤ d) (hwX : w ∉ X) :
    (X ∩ Finset.Icc 0 w).card + (X ∩ Finset.Icc w d).card = X.card := by
  have hu : (X ∩ Finset.Icc 0 w) ∪ (X ∩ Finset.Icc w d) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · tauto
    · intro hx
      by_cases hxw : x ≤ w
      · exact Or.inl ⟨hx, Nat.zero_le _, hxw⟩
      · exact Or.inr ⟨hx, by omega, hb x hx⟩
  have hd : Disjoint (X ∩ Finset.Icc 0 w) (X ∩ Finset.Icc w d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hxX, hxI⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, hyI⟩ := Finset.mem_inter.mp hy
    have hxw := (Finset.mem_Icc.mp hxI).2
    have hwx := (Finset.mem_Icc.mp hyI).1
    have he : x = w := by omega
    exact hwX (he ▸ hxX)
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma boundary_saturation (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card ∨ d+3=2*X.card)
    (hb : ∀ x ∈ X, x ≤ d) (hw : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    (d%2=0 → w%2=0) ∧
    (∀ x, x ≤ w → (x ∈ X ∨ w-x ∈ X) ∧
      (x ∈ X ∧ w-x ∈ X ↔ 2*x=w)) ∧
    (∀ x, w ≤ x → x ≤ d → (x ∈ X ∨ d+w-x ∈ X) ∧
      (x ∈ X ∧ d+w-x ∈ X ↔ 2*x=d+w)) ∧
    2*(X ∩ Finset.Icc 0 w).card=w+1+(w+1)%2 ∧
    2*(X ∩ Finset.Icc w d).card=d-w+1+(d+w+1)%2 := by
  have hL := interval_capacity X 0 w (by omega) hm
  have hU := interval_capacity X w (d+w) (by omega) hm'
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hL hU
  have hsum := split_at_hole X d w hb hw hwX
  have hpar : d%2=0 → w%2=0 := by omega
  have hl : (Finset.Icc 0 w).card ≤ 2*(X ∩ Finset.Icc 0 w).card := by
    rw [Nat.card_Icc]; omega
  have hu : (Finset.Icc w (d+w-w)).card ≤ 2*(X ∩ Finset.Icc w (d+w-w)).card := by
    simp only [Nat.add_sub_cancel]
    rw [Nat.card_Icc]; omega
  have hrl := interval_reflection X 0 w (by omega) hm hl
  have hru := interval_reflection X w (d+w) (by omega) hm' hu
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hrl hru
  refine ⟨hpar, fun x hx => hrl.1 x (by omega) hx, hru.1, hrl.2, ?_⟩
  omega

lemma even_lower_neighbor (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    w%2=0 ∧ w-1 ∈ restrictedSumset X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb hwd hwX hm hm'
  have hp := hs.1 (by omega)
  refine ⟨hp, ?_⟩
  by_contra hn
  have hc := interval_capacity X 0 (w-1) (by omega) hn
  have he : X ∩ Finset.Icc 0 (w-1) = X ∩ Finset.Icc 0 w := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hzero, hxw⟩
      exact ⟨hx, hzero, by omega⟩
    · rintro ⟨hx, _, hxw⟩
      have : x ≠ w := fun h => hwX (h ▸ hx)
      exact ⟨hx, by omega, by omega⟩
  simp only [Nat.sub_zero, Nat.mul_zero] at hc
  rw [he] at hc
  have := hs.2.2.2.1
  omega

lemma even_upper_block (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X)
    (hneigh : w-1 ∉ X) :
    d+w-1 ∉ restrictedSumset X ↔ Finset.Icc ((d+w)/2) d ⊆ X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
  have hp := hs.1 (by omega)
  have hmid : (d+w)/2 ∈ X := by
    have h := hs.2.2.1 ((d+w)/2) (by omega) (by omega)
    exact (h.2.mpr (by omega)).1
  constructor
  · intro hmiss z hz
    obtain ⟨hzlo, hzhi⟩ := Finset.mem_Icc.mp hz
    by_contra hzX
    let S := (Finset.Icc ((d+w)/2) z) \ X
    have hSn : S.Nonempty := ⟨z, Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hzlo, le_rfl⟩, hzX⟩⟩
    let t := S.min' hSn
    have htS := S.min'_mem hSn
    obtain ⟨htI, htX⟩ := Finset.mem_sdiff.mp htS
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp htI
    have htne : t ≠ (d+w)/2 := fun he => htX (by change t ∈ X; rw [he]; exact hmid)
    have hprev : t-1 ∈ X := by
      by_contra hprev
      have hh : t-1 ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by omega), hprev⟩
      have := S.min'_le (t-1) hh
      change t ≤ t-1 at this
      omega
    have hpartner : d+w-t ∈ X := (hs.2.2.1 t (by omega) (by omega)).1.resolve_left htX
    have hsum := add_mem_restrictedSumset hprev hpartner (by omega : t-1 ≠ d+w-t)
    apply hmiss
    convert hsum using 1 <;> omega
  · intro hfull hrepr
    obtain ⟨a, ha, b, hbX, hab, he⟩ := mem_restricted.mp hrepr
    have had := hb a ha
    have hbd := hb b hbX
    have low (x : ℕ) (hx : x ∈ X) (hxl : w-1 ≤ x) : (d+w)/2 ≤ x := by
      by_contra hn
      have hxw : w ≤ x := by
        have : x ≠ w-1 := fun he => hneigh (he ▸ hx)
        omega
      have hy := hfull (show d+w-x ∈ Finset.Icc ((d+w)/2) d from
        Finset.mem_Icc.mpr (by omega))
      have hfix := (hs.2.2.1 x hxw (hb x hx)).2.mp ⟨hx, hy⟩
      omega
    have hla := low a ha (by omega)
    have hlb := low b hbX (by omega)
    omega

lemma strict_even_boundary (X : Finset ℕ) (d : ℕ)
    (hn : 4 ≤ X.card) (hd : d+4=2*X.card)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) (hdX : d ∈ X)
    (hgap : d-1 ∉ X) (hb : ∀ x ∈ X, x ≤ d) :
    3*X.card-6 ≤ (restrictedSumset X).card := by
  classical
  let R := restrictedSumset X
  let H := Finset.range (d+1) \ X
  let W := H.filter (fun w => w ∉ R ∧ d+w ∉ R)
  let D := H.filter (fun w => w ∈ R ∧ d+w ∈ R)
  have hc := H2Proof.gap_count X d (by omega) h0 hdX hb
  change R.card+W.card+2=d+X.card+D.card at hc
  have hmap : ∀ w ∈ W, w-1 ∈ D := by
    intro w hw
    obtain ⟨hwH, hm, hm'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwX⟩ := Finset.mem_sdiff.mp hwH
    have hi := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwX (he ▸ h0)
    have hwd : w ≠ d := fun he => hwX (he ▸ hdX)
    have hw2 : w ≠ 2 := fun he => hwX (he ▸ h2)
    have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
    have hp := hs.1 (by omega)
    have hw4 : 4 ≤ w := by omega
    have hpred : w-1 ∉ X := by
      intro hh
      have hf := (hs.2.1 1 (by omega)).2.mp ⟨h1, hh⟩
      omega
    have hlo := (even_lower_neighbor X d w hd hb (by omega) (by omega) hwX hm hm').2
    have hhi : d+w-1 ∈ R := by
      by_contra hnot
      have hfull := (even_upper_block X d w hd hb (by omega) hwX hm hm' hpred).mp hnot
      exact hgap (hfull (Finset.mem_Icc.mpr (by omega)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), hpred⟩, hlo, by simpa [Nat.add_sub_assoc (by omega : 1 ≤ w)] using hhi⟩
  have hle : W.card ≤ D.card := Finset.card_le_card_of_injOn (fun w => w-1) hmap (by
    intro u hu v hv he
    have hp (w : ℕ) (hw : w ∈ W) : 0 < w := by
      have hh := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      by_contra hn
      have : w=0 := by omega
      exact hh (this ▸ h0)
    have := hp u hu
    have := hp v hv
    change u-1=v-1 at he
    omega)
  change 3*X.card-6 ≤ R.card
  omega


end H4Boundary

namespace OMA.R_arxiv_2608_04760_R2_H2_R1_H4_R1

/-- The seed exclusions (Theorems 32 and 34), given the third regime: a set of size `k ≥ 14` in the large-diameter case `a_{k-2} ≥ 2k - 4`,
with H4 for all sizes `8 ≤ n < k`, generated from both ends (every element other than `0` and the two least
positive ones is a sum of two distinct positive elements, and the same for the reflection `l - A`), whose
seed is `(1, 2)` or `(1, 3)` at either end, or whose prefix is `0, 2, 3, 5, 7, 8, 9`, has `|2^A| ≥ 3k - 7`. -/
def H1 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) →
  ∀ (k : ℕ), 14 ≤ k →
    (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
      X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset X).card) →
    ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
      (∀ u v, u < v → v < k → a u < a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
      2 * (k - 2) ≤ a (k - 2) →
      ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
        (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ OMA.S_arxiv_2608_04760.restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
        z ∈ OMA.S_arxiv_2608_04760.restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
      3 * k - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- The boundary equality classification (Theorem 43): a primitive prefix `P` of size `p ≥ 9`, generated from the
left, with largest element `2p - 4` or `2p - 3`, containing `2p - 6` and `2p - 5`, second seed at least 6
(or 8 when the first is 1), and exactly `3p - 7` restricted sums, is `{0, 1} ∪ [p - 1, 2p - 4]`. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
    (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
    x ∈ P → y ∈ P → 0 < x → x < y → (∀ z ∈ P, 0 < z → x ≤ z) → (∀ z ∈ P, 0 < z → z ≠ x → y ≤ z) →
    ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
    (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ OMA.S_arxiv_2608_04760.restrictedSumset (P.erase 0)) →
    P.gcd id = 1 → (OMA.S_arxiv_2608_04760.restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4)

/-! ## The crossing in both orientations (Lemma 44) -/

namespace CrossingPart

namespace H4Crossing

open OMA.R_arxiv_2608_04760_R2_H2_R1.Step2
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H2Proof H4Boundary H4Induction H4Overlap

lemma sorted_gap (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i j, i<j → j<k → a i<a j) {i j : ℕ} (hij : i ≤ j) (hj : j<k) :
    a i+(j-i) ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ht := ha j (j+1) (by omega) hj
    have hh := ih (by omega)
    omega

lemma sorted_initial_forms (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0)
    (hgen : ∀ x ∈ (Finset.range k).image a, x ≠ 0 → x ≠ a 1 → x ≠ a 2 →
      x ∈ restrictedSumset (((Finset.range k).image a).erase 0)) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have hp (i : ℕ) (hi : 0 < i) (hik : i < k) : 0<a i := by
    have := ha 0 i hi hik
    omega
  have hg (i : ℕ) (hi : 3 ≤ i) (hik : i < k) :
      a i ∈ restrictedSumset (((Finset.range k).image a).erase 0) := by
    exact hgen _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩)
      (by have := hp i (by omega) hik; omega)
      (by have := ha 1 i (by omega) hik; omega)
      (by have := ha 2 i (by omega) hik; omega)
  have hbefore (r x : ℕ) (hr : r < k) (hx : x ∈ (Finset.range k).image a)
      (hx0 : 0<x) (hxr : x<a r) : ∃ i, 1 ≤ i ∧ i < r ∧ a i=x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; simp [he, h0] at hx0
    have hir : i < r := by
      by_contra hn
      rcases eq_or_lt_of_le (by omega : r ≤ i) with he | he
      · rw [he] at hxr; omega
      · have := ha r i he hik; omega
    exact ⟨i, by omega, hir, rfl⟩
  have h3 : a 3=a 1+a 2 := generated_third _ _ _ _ (hp 1 (by omega) (by omega))
    (ha 1 2 (by omega) (by omega)) (hg 3 (by omega) (by omega)) (by
      intro x hx hx0 hx3
      obtain ⟨i, hi, hi3, rfl⟩ := hbefore 3 x (by omega) hx hx0 hx3
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl | rfl <;> tauto)
  refine ⟨h3, generated_fourth _ _ _ _ (hp 1 (by omega) (by omega))
    (ha 1 2 (by omega) (by omega)) (hg 4 (by omega) (by omega))
    (by have := ha 3 4 (by omega) (by omega); omega) ?_⟩
  intro x hx hx0 hx4
  obtain ⟨i, hi, hi4, rfl⟩ := hbefore 4 x (by omega) hx hx0 hx4
  have : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [h3]

lemma crossing_index (a : ℕ → ℕ) (k K : ℕ) (hK : 10 ≤ K) (hKk : K<k)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h6 : 12 ≤ a 6) (hdense : a K+4 ≤ 2*K) :
    ∃ j, 6 ≤ j ∧ j+4 ≤ K ∧ a j=2*j ∧ a (j+1)=2*j+1 ∧
      (a (j+2)=2*j+2 ∨ a (j+2)=2*j+3) := by
  let S := (Finset.Icc 6 K).filter (fun i => 2*i ≤ a i)
  have hS : S.Nonempty := ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h6⟩⟩
  let j := S.max' hS
  have hjS := S.max'_mem hS
  obtain ⟨hjI, hjbig⟩ := Finset.mem_filter.mp hjS
  obtain ⟨hj6, hjK⟩ := Finset.mem_Icc.mp hjI
  change 6 ≤ j at hj6
  change j ≤ K at hjK
  change 2*j ≤ a j at hjbig
  have hgap := sorted_gap a k ha hjK hKk
  have hj4 : j+4 ≤ K := by omega
  have hnext (i : ℕ) (hji : j < i) (hiK : i ≤ K) : a i<2*i := by
    by_contra hn
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩
    have hh := S.le_max' i hiS
    change i ≤ j at hh
    omega
  have hn1 := hnext (j+1) (by omega) (by omega)
  have hn2 := hnext (j+2) (by omega) (by omega)
  have ht1 := ha j (j+1) (by omega) (by omega)
  have ht2 := ha (j+1) (j+2) (by omega) (by omega)
  exact ⟨j, hj6, hj4, by omega, by omega, by omega⟩

lemma sorted_interval (A : Finset ℕ) (a : ℕ → ℕ) (k i j : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (hij : i ≤ j) (hjk : j<k) :
    A.filter (fun x => a i ≤ x ∧ x ≤ a j) = (Finset.Icc i j).image a := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hlo, hhi⟩
    rw [hA] at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hrk := Finset.mem_range.mp hr
    have hir : i ≤ r := by
      by_contra hn
      have := ha r i (by omega) (by omega)
      omega
    have hrj : r ≤ j := by
      by_contra hn
      have := ha j r (by omega) hrk
      omega
    exact ⟨r, ⟨hir, hrj⟩, rfl⟩
  · rintro ⟨r, ⟨hir, hrj⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hA]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
    · rcases eq_or_lt_of_le hir with rfl | hh
      · exact le_rfl
      · exact (ha i r hh (by omega)).le
    · rcases eq_or_lt_of_le hrj with rfl | hh
      · exact le_rfl
      · exact (ha r j hh hjk).le

lemma sorted_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k j : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0) (hj : j<k) :
    A.filter (fun x => x ≤ a j) = (Finset.range (j+1)).image a := by
  have h := sorted_interval A a k 0 j hA ha (by omega) hj
  have he : Finset.Icc 0 j=Finset.range (j+1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  simpa [h0, he] using h

lemma sorted_suffix_card (A : Finset ℕ) (a : ℕ → ℕ) (k i : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (hi : i < k) :
    (A.filter (fun x => a i ≤ x)).card=k-i := by
  have hmax : ∀ x ∈ A, x ≤ a (k-1) := by
    intro x hx
    rw [hA] at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hrk := Finset.mem_range.mp hr
    by_cases he : r=k-1
    · rw [he]
    · exact (ha r (k-1) (by omega) (by omega)).le
  have he : A.filter (fun x => a i ≤ x)=A.filter (fun x => a i ≤ x ∧ x ≤ a (k-1)) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2, hmax x h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [he, sorted_interval A a k i (k-1) hA ha (by omega) (by omega),
    sorted_image_card a k _ ha (by intro r hr; have := Finset.mem_Icc.mp hr; omega), Nat.card_Icc]
  omega

lemma restricted_card_three (u v w : ℕ) :
    (restrictedSumset ({u,v,w} : Finset ℕ)).card ≤ 3 := by
  have hs : restrictedSumset ({u,v,w} : Finset ℕ) ⊆ {u+v,u+w,v+w} := by
    intro z hz
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega
  exact (Finset.card_le_card hs).trans (by
    have h1 := Finset.card_insert_le (u+v) ({u+w,v+w} : Finset ℕ)
    have h2 := Finset.card_le_two (a := u+w) (b := v+w)
    omega)

lemma restricted_card_four (u v w z : ℕ) :
    (restrictedSumset ({u,v,w,z} : Finset ℕ)).card ≤ 6 := by
  have hs : restrictedSumset ({u,v,w,z} : Finset ℕ) ⊆ {u+v,u+w,u+z,v+w,v+z,w+z} := by
    intro t ht
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  exact (Finset.card_le_card hs).trans (by
    calc
      _ ≤ 1+({u+w,u+z,v+w,v+z,w+z} : Finset ℕ).card := by simpa [Nat.add_comm] using Finset.card_insert_le (u+v) ({u+w,u+z,v+w,v+z,w+z} : Finset ℕ)
      _ ≤ 1+(1+({u+z,v+w,v+z,w+z} : Finset ℕ).card) := by have := Finset.card_insert_le (u+w) ({u+z,v+w,v+z,w+z} : Finset ℕ); omega
      _ ≤ 6 := by
        have h1 := Finset.card_insert_le (u+z) ({v+w,v+z,w+z} : Finset ℕ)
        have h2 := Finset.card_insert_le (v+w) ({v+z,w+z} : Finset ℕ)
        have h3 := Finset.card_le_two (a := v+z) (b := w+z)
        omega)

lemma opposite_dense_index (A : Finset ℕ) (a : ℕ → ℕ) (k l x y : ℕ)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hx : x=l-a (k-2)) (hy : y=l-a (k-3))
    (hgen : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ x → z ≠ y →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (htail : l-y+10 ≤ 2*k ∨ l-x-y+12 ≤ 2*k) :
    ∃ K, (K=k-3 ∨ K=k-4) ∧ 10 ≤ K ∧ K < k ∧ a K+4 ≤ 2*K := by
  have hbound (i : ℕ) (hi : i < k) : a i ≤ l := by
    by_cases he : i=k-1
    · simpa [he] using hl.le
    · have := ha i (k-1) (by omega) (by omega); omega
  let b := fun i => l-a (k-1-i)
  have hb : ∀ i j, i < j → j < k → b i < b j := sorted_reflection_strict a k l ha hbound
  have hb0 : b 0=0 := by simp [b, hl]
  have hb1 : b 1=x := by dsimp [b]; rw [show k-1-1=k-2 by omega]; omega
  have hb2 : b 2=y := by dsimp [b]; rw [show k-1-2=k-3 by omega]; omega
  have hbA : (Finset.range k).image b=A.image (fun t => l-t) := by
    rw [hA, sorted_reflection]
  have hbgen : ∀ z ∈ (Finset.range k).image b, z ≠ 0 → z ≠ b 1 → z ≠ b 2 →
      z ∈ restrictedSumset (((Finset.range k).image b).erase 0) := by
    simpa only [hbA, hb1, hb2] using hgen
  have hb3 := (sorted_initial_forms b k (by omega) hb hb0 hbgen).1
  rw [hb1, hb2] at hb3
  have hthird : l-a (k-4)=x+y := by
    simpa only [b, show k-1-3=k-4 by omega] using hb3
  rcases htail with ht | ht
  · refine ⟨k-3, Or.inl rfl, by omega, by omega, ?_⟩
    have := hbound (k-3) (by omega)
    omega
  · refine ⟨k-4, Or.inr rfl, by omega, by omega, ?_⟩
    have := hbound (k-4) (by omega)
    omega

lemma singleton_boundary_odd (P : Finset ℕ) (p d : ℕ) (hp : 9 ≤ p)
    (hcard : P.card=p) (h0 : 0 ∈ P) (hd : d ∈ P) (hb : ∀ z ∈ P, z ≤ d)
    (h1 : 1 ∉ P) (hlast : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hdiam : d=2*p-4 ∨ d=2*p-3) (heq : (restrictedSumset P).card=3*p-7) :
    d=2*p-3 := by
  rcases hdiam with hde | hdo
  · exfalso
    let X := P.image (fun z => d-z)
    have hXcard : X.card=P.card := reflect_card P d hb
    have hXb : ∀ z ∈ X, z ≤ d := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      omega
    have hX0 : 0 ∈ X := Finset.mem_image.mpr ⟨d, hd, by omega⟩
    have hX1 : 1 ∈ X := Finset.mem_image.mpr ⟨2*p-5, hlast.2, by omega⟩
    have hX2 : 2 ∈ X := Finset.mem_image.mpr ⟨2*p-6, hlast.1, by omega⟩
    have hXd : d ∈ X := Finset.mem_image.mpr ⟨0, h0, by omega⟩
    have hXgap : d-1 ∉ X := by
      intro hx
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
      have := hb z hz
      have : z=1 := by omega
      exact h1 (this ▸ hz)
    have hstrict := strict_even_boundary X d (by omega) (by omega) hX0 hX1 hX2 hXd hXgap hXb
    have hrc := reflect_sum_card P d hb
    change (restrictedSumset X).card=(restrictedSumset P).card at hrc
    omega
  · exact hdo

lemma crossing_equality (A : Finset ℕ) (a : ℕ → ℕ) (k l j : ℕ)
    (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card ≤ 3*k-8)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hj : 6 ≤ j) (hjk : j+7 ≤ k) (hc0 : a j=2*j) (hc1 : a (j+1)=2*j+1)
    (hc2 : a (j+2)=2*j+2 ∨ a (j+2)=2*j+3) :
    let P := A.filter (fun z => z ≤ a (j+2))
    P.card=j+3 ∧ P.gcd id=1 ∧
    (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
    (restrictedSumset P).card=3*(j+3)-7 := by
  classical
  let P := A.filter (fun z => z ≤ a (j+2))
  have hmem (i : ℕ) (hi : i < k) : a i ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have h0A : 0 ∈ A := by simpa [h0] using hmem 0 (by omega)
  have hlA : l ∈ A := by simpa [hl] using hmem (k-1) (by omega)
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    by_cases he : i=k-1
    · simpa [he] using hl.le
    · have := ha i (k-1) (by omega) (by omega); omega
  have hPc : P.card=j+3 := by
    dsimp [P]
    rw [sorted_prefix A a k (j+2) hA ha h0 (by omega),
      sorted_image_card a k _ ha (by intro i hi; have := Finset.mem_range.mp hi; omega), Finset.card_range]
  have hPg : P.gcd id=1 := by
    rw [generated_prefix_gcd A (a 1) (a 2) (a (j+2)) (hmem 1 (by omega)) (hmem 2 (by omega))
      (ha 1 (j+2) (by omega) (by omega)).le (ha 2 (j+2) (by omega) (by omega)).le hgen, hg]
  have hP0 : 0 ∈ P := Finset.mem_filter.mpr ⟨h0A, Nat.zero_le _⟩
  have hPd : a (j+2) ∈ P := Finset.mem_filter.mpr ⟨hmem (j+2) (by omega), le_rfl⟩
  have hPb : ∀ z ∈ P, z ≤ a (j+2) := fun z hz => (Finset.mem_filter.mp hz).2
  have hPlow := hH2 P (a (j+2)) (by omega) hP0 hPd hPb hPg (by omega) (by omega)
  have hPgen := generated_prefix A (a 1) (a 2) (a (j+2)) hgen
  refine ⟨hPc, hPg, hPgen, ?_⟩
  change (restrictedSumset P).card=3*(j+3)-7
  suffices hupper : (restrictedSumset P).card ≤ 3*(j+3)-7 by omega
  by_contra hn
  have hstrong : 3*(j+3)-6 ≤ (restrictedSumset P).card := by omega
  let i := if k-j=7 then j-1 else j
  have hi : i=j ∨ i=j-1 ∧ k-j=7 := by dsimp [i]; split_ifs <;> omega
  have hik : i < k := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hji : i ≤ j := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hi2 : 2 ≤ i := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hq8 : 8 ≤ k-i := by dsimp [i]; split_ifs <;> omega
  have hqk : k-i < k := by omega
  let Q := A.filter (fun z => a i ≤ z)
  let T := Q.image (fun z => z-a i)
  have hQc : Q.card=k-i := sorted_suffix_card A a k i hA ha hik
  have hQmin : ∀ z ∈ Q, a i ≤ z := fun z hz => (Finset.mem_filter.mp hz).2
  have hTc : T.card=Q.card := normalize_card Q (a i) hQmin
  have hQT : (restrictedSumset T).card=(restrictedSumset Q).card := normalize_sum_card Q (a i) hQmin
  have hTi : 0 ∈ T := Finset.mem_image.mpr ⟨a i, Finset.mem_filter.mpr ⟨hmem i hik, le_rfl⟩, by omega⟩
  have hTd : l-a i ∈ T := Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlA, hbound _ (hmem i hik)⟩, rfl⟩
  have hTb : ∀ z ∈ T, z ≤ l-a i := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have hb := hbound t (Finset.mem_filter.mp ht).1
    omega
  have hRg : T.gcd id=1 := generated_suffix_gcd A l (a i) (l-a (k-2)) (l-a (k-3))
    h0A hlA (hmem i hik) hbound hg
    (Finset.mem_image.mpr ⟨a (k-2), hmem _ (by omega), rfl⟩)
    (Finset.mem_image.mpr ⟨a (k-3), hmem _ (by omega), rfl⟩)
    (by have := ha i (k-2) (by omega) (by omega); omega)
    (by have := ha i (k-3) (by omega) (by omega); omega) hgenR
  have hTdiam : 2*T.card ≤ l-a i+5 := by
    rw [hTc, hQc]
    rcases hi with he | ⟨he, hq⟩
    · rw [he, hc0]; omega
    · have hprev := ha (j-1) j (by omega) (by omega)
      rw [he]; omega
  have hQlow : 3*(k-i)-7 ≤ (restrictedSumset Q).card := by
    have hh := usable_induction k hH1 hH2 hH3 SmallerH4 T (l-a i)
      (by omega) (by omega) hTi hTd hTb hRg hTdiam
    omega
  let I := A.filter (fun z => a i ≤ z ∧ z ≤ a (j+2))
  have hIe : I=(Finset.Icc i (j+2)).image a := sorted_interval A a k i (j+2) hA ha (by omega) (by omega)
  have hIbound : (restrictedSumset I).card ≤ 3*(j+3-i)-6 := by
    rcases hi with he | ⟨he, hq⟩
    · have heI : I={a j,a (j+1),a (j+2)} := by
        rw [hIe, he]
        ext z
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨r, ⟨hr1,hr2⟩, rfl⟩
          have : r=j ∨ r=j+1 ∨ r=j+2 := by omega
          rcases this with rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨j, by omega, rfl⟩
          · exact ⟨j+1, by omega, rfl⟩
          · exact ⟨j+2, by omega, rfl⟩
      rw [heI]
      have := restricted_card_three (a j) (a (j+1)) (a (j+2))
      omega
    · have heI : I={a (j-1),a j,a (j+1),a (j+2)} := by
        rw [hIe, he]
        ext z
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨r, ⟨hr1,hr2⟩, rfl⟩
          have : r=j-1 ∨ r=j ∨ r=j+1 ∨ r=j+2 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨j-1, by omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
          · exact ⟨j+1, by omega, rfl⟩
          · exact ⟨j+2, by omega, rfl⟩
      rw [heI]
      have := restricted_card_four (a (j-1)) (a j) (a (j+1)) (a (j+2))
      omega
  have hover := overlap_count A (a i) (a (j+2))
  change (restrictedSumset P).card+(restrictedSumset Q).card ≤
    (restrictedSumset A).card+(restrictedSumset I).card at hover
  omega

lemma two_orientation_crossing (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ)
    (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card ≤ 3*k-8)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hy : 6 ≤ a 2) (hseed : a 1=1 → 8 ≤ a 2)
    (htail : l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) :
    ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3) := by
  classical
  have hfirst : 0 < a 1 := by have := ha 0 1 (by omega) (by omega); omega
  have hforms := sorted_initial_forms a k (by omega) ha h0 (by simpa only [← hA] using hgen)
  have h4 : 10 ≤ a 4 := by
    by_cases hx : a 1=1
    · have := hseed hx
      rcases hforms.2 with h | h <;> omega
    · rcases hforms.2 with h | h <;> omega
  have h6 : 12 ≤ a 6 := by
    have := sorted_gap a k ha (show 4 ≤ 6 by omega) (by omega)
    omega
  obtain ⟨K, hK, hK10, hKk, hdense⟩ := opposite_dense_index A a k l
    (l-a (k-2)) (l-a (k-3)) hk hA ha h0 hl rfl rfl hgenR htail
  obtain ⟨j, hj6, hjK, hj0, hj1, hj2⟩ := crossing_index a k K hK10 hKk ha h6 hdense
  have hjk : j+7 ≤ k := by rcases hK with h | h <;> omega
  obtain ⟨hPc, hPg, hPgen, hPeq⟩ := crossing_equality A a k l j hH1 hH2 hH3 SmallerH4
    hk hA ha h0 hl hg hdiam hbad hgen hgenR hj6 hjk hj0 hj1 hj2
  refine ⟨K, j, j+3, hK, hj6, hjK, rfl, by omega, by omega, ?_⟩
  let P := A.filter (fun z => z ≤ a (j+2))
  change P=(Finset.range (j+3)).image a ∧ _
  refine ⟨?_, hPc, hPg, hPgen, by omega, by omega, by omega, hPeq, ?_⟩
  · exact sorted_prefix A a k (j+2) hA ha h0 (by omega)
  · intro hsingleton
    have hmem (i : ℕ) (hi : i < k) : a i ∈ A := by
      rw [hA]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hxne : a 1 ≠ 1 := fun he => hsingleton (he ▸ hmem 1 (by omega))
    refine ⟨by omega, ?_⟩
    apply singleton_boundary_odd P (j+3) (a (j+2)) (by omega) hPc
      (Finset.mem_filter.mpr ⟨by simpa [h0] using hmem 0 (by omega), Nat.zero_le _⟩)
      (Finset.mem_filter.mpr ⟨hmem (j+2) (by omega), le_rfl⟩)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun hz => hsingleton (Finset.mem_filter.mp hz).1) ?_ (by omega) hPeq
    constructor
    · have hmemj : a j ∈ P := Finset.mem_filter.mpr
        ⟨hmem j (by omega), (ha j (j+2) (by omega) (by omega)).le⟩
      convert hmemj using 1 <;> omega
    · have hmemj : a (j+1) ∈ P := Finset.mem_filter.mpr
        ⟨hmem (j+1) (by omega), (ha (j+1) (j+2) (by omega) (by omega)).le⟩
      convert hmemj using 1 <;> omega

end H4Crossing

end CrossingPart

/-! ## The least counterexample argument (Theorem 45 for `k ≥ 14`) -/

namespace MainPart

namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H4Induction

private lemma counterexample_endpoints (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y u v : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2) (hsecond : 2*k ≤ v+4)
    (hxA : x ∈ A) (hyA : y ∈ A) (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (huA : u ∈ A.erase l) (hvA : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hprev : ∀ a ∈ A.erase l, a ≠ v → a ≤ u)
    (hbad : (restrictedSumset A).card < 3*k-7) :
    2*k ≤ l-x+4 ∧
    ((A.erase 0).image (fun a => a-x)).gcd id=1 ∧
    (A.erase l).gcd id=1 ∧
    (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 ∧
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 := by
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hp := peeling k hH1 hH2 hH3 SmallerH4 A l x v hk hc h0 hl hb hg hdiam
    hxP hmin hvA hmax hsecond
  have hn : ¬ (l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) := by
    intro h
    have := hp h
    omega
  have hlower := left_exposure_ge_two A x y hxA hyA hx hxy hmin hnext
  have hupper := right_exposure_ge_two A l u v huA hvA huv hvl hmax hprev
  have hyl := hb y hyA
  have hBpos := gcd_pos_of_pos_mem ((A.erase 0).image (fun a => a-x)) (l-x)
    (Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩) (by omega)
  have hQpos := gcd_pos_of_pos_mem (A.erase l) v hvA (by omega)
  omega

private lemma counterexample_fourth (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2) (hbad : (restrictedSumset A).card < 3*k-7) :
    (((A.erase 0).erase x).image (fun a => a-y)).gcd id=1 ∧ l-y ≤ 2*k-10 := by
  have hn : ¬ (1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) := by
    intro h
    have hh := four_new_branch k hH1 hH2 hH3 SmallerH4 A l x y hk hc h0 hl hb hx hxy
      hxA hyA hthird hfourth hprefix hg he hne h
    omega
  have hpos := gcd_pos_of_pos_mem (((A.erase 0).erase x).image (fun a => a-y)) x
    (Finset.mem_image.mpr ⟨x+y,Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega,hthird⟩⟩,by omega⟩) hx
  omega

private lemma coprime_not_triple (x y : ℕ) (hcop : Nat.gcd x y=1)
    (hne : x ≠ 1 ∨ y ≠ 3) : y ≠ 3*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (by rw [he]; exact dvd_mul_left x 3)
  rw [hcop] at hd
  have hx : x=1 := Nat.eq_one_of_dvd_one hd
  rcases hne with h | h <;> omega

private lemma coprime_three_two (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hcop : Nat.gcd x y=1) (he : 3*x=2*y) : x=2 ∧ y=3 := by
  have hd : x ∣ 2*y := by rw [← he]; exact dvd_mul_left x 3
  have hd2 : x ∣ 2 := (show Nat.Coprime x y from hcop).dvd_of_dvd_mul_right hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

set_option maxHeartbeats 2000000 in
private lemma three_generation_first_seven (a : ℕ → ℕ) (k x y : ℕ) (hk : 7 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hcop : Nat.gcd x y=1)
    (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5) (h56 : a 5<a 6)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) :
    a 5=x+2*y ∧ (a 6=2*(x+y) ∨ (x=2 ∧ y=3 ∧ a 6=9)) := by
  have hn2 := H4Families.coprime_not_double x y hcop hne2
  have hn3 := coprime_not_triple x y hcop hne3
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    clear hb5
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5 : a 5=x+2*y ∨ a 5=2*(x+y) := by omega
  clear hb5 ha5
  have hc6 : a 6=3*x+y ∨ a 6=a 5+x ∨ a 6=a 5+2*x := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hC 6 (by omega) (by omega)
    clear h5
    have hpU : p ≤ 4 := by omega
    have hqL : 4 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have hb6 : a 6=2*y ∨ a 6=x+2*y ∨ a 6=a 5+y-x ∨
      a 6=2*x+2*y ∨ a 6=a 5+y ∨ a 6=a 5+x+y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 6 (by omega) (by omega)
    clear h5 hc6
    have hpU : p ≤ 4 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5' : a 5=x+2*y := by omega
  refine ⟨h5',?_⟩
  by_cases h6 : a 6=2*(x+y)
  · exact Or.inl h6
  · have he : 3*x=2*y := by omega
    have hseed := coprime_three_two x y hx hxy hcop he
    exact Or.inr ⟨hseed.1,hseed.2,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma regular_step_7 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0 < x) (hxy : x < y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q)
    (h7k : 7<k) : a 7=3*(x+y) := by
  have hlt := hstrict 6 7 (by omega) h7k
  have hsA : a 7=1*x+1*y ∨ a 7=1*x+2*y ∨ a 7=1*x+3*y ∨ a 7=2*x+1*y ∨ a 7=2*x+2*y ∨ a 7=2*x+3*y ∨ a 7=3*x+1*y ∨ a 7=3*x+2*y ∨ a 7=3*x+3*y ∨ a 7=3*x+4*y ∨ a 7=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 7 (by omega) h7k
    have hpU : p ≤ 5 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega)))))))))))
  have hsB : a 7+x=1*x+2*y ∨ a 7+x=1*x+3*y ∨ a 7+x=2*x+2*y ∨ a 7+x=2*x+3*y ∨ a 7+x=3*x+2*y ∨ a 7+x=3*x+3*y ∨ a 7+x=3*x+4*y ∨ a 7+x=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 7 (by omega) h7k
    clear hsA
    have hpU : p ≤ 5 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega))))))))
  have hsC : a 7+y=2*x+3*y ∨ a 7+y=3*x+2*y ∨ a 7+y=3*x+3*y ∨ a 7+y=3*x+4*y ∨ a 7+y=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hC 7 (by omega) h7k
    clear hsA hsB
    have hpU : p ≤ 5 := by omega
    have hqL : 4 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega)))))
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · clear hsB hsC
    omega
  · clear hsB
    omega
  · clear hsB
    omega
  · clear hsC
    omega
  · clear hsB hsC
    omega
  · clear hsB
    omega
  · clear hsC
    omega
  · clear hsC
    omega
  · clear hsB hsC
    omega
  · clear hsC
    omega
  · clear hsC
    omega

private lemma three_exposed (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v) :
    ({t+u,t+v,t+w} : Finset ℕ) ⊆ X.image (fun a => t+a) \ restrictedSumset X := by
  have hnot (s : ℕ) (hs : s=t+u ∨ s=t+v ∨ s=t+w) : s ∉ restrictedSumset X := by
    intro hsum
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsum
    have haU := hmin a ha
    have hbV := hnext b hb (by omega)
    by_cases hbEq : b=v
    · have haEq : a=u := by
        by_contra hn
        have := hnext a ha hn
        omega
      subst a
      subst b
      rcases hs with h | h | h <;> omega
    · have hbW := hthird b hb (by omega) hbEq
      rcases hs with h | h | h <;> omega
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  refine Finset.mem_sdiff.mpr ⟨?_,hnot s hs⟩
  rcases hs with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
  · exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
  · exact Finset.mem_image.mpr ⟨w,hw,rfl⟩

private lemma three_exposed_generation (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v)
    (hcard : (X.image (fun a => t+a) \ restrictedSumset X).card ≤ 3) :
    (X.image (fun a => t+a) \ restrictedSumset X).card=3 ∧
    ∀ s ∈ X, s ≠ u → s ≠ v → s ≠ w → t+s ∈ restrictedSumset X := by
  have hsub := three_exposed X t u v w htu huv hvw hu hv hw hmin hnext hthird hne
  have hthree : ({t+u,t+v,t+w} : Finset ℕ).card=3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),Finset.card_singleton]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by rw [← heq,hthree],?_⟩
  intro s hs hsu hsv hsw
  by_contra hn
  have hm : t+s ∈ X.image (fun a => t+a) \ restrictedSumset X :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨s,hs,rfl⟩,hn⟩
  rw [← heq] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  omega

private lemma indexed_le (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) {i j : ℕ} (hi : i<k) (hj : j<k) :
    a i ≤ a j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hn
    have := hs j i (by omega) hi
    omega
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (hs i j h hj).le
    · exact le_rfl

private lemma indexed_tail (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((Finset.range k).image a).filter (fun z => a t ≤ z) = (Finset.Ico t k).image a := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hle⟩
    exact ⟨i,⟨(indexed_le a k hs ht hi).mp hle,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,(indexed_le a k hs ht hi).mpr hti⟩

private lemma indexed_tail_card (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) :
    ((Finset.Ico t k).image a).card=k-t := by
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj he
  have hi := Finset.mem_Ico.mp hi
  have hj := Finset.mem_Ico.mp hj
  have h1 := (indexed_le a k hs hi.2 hj.2).mp he.le
  have h2 := (indexed_le a k hs hj.2 hi.2).mp he.ge
  omega

private lemma indexed_tail_erase (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((Finset.Ico t k).image a).erase (a t) = (Finset.Ico (t+1) k).image a := by
  ext z
  simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_Ico]
  constructor
  · rintro ⟨hn,⟨i,⟨hti,hi⟩,rfl⟩⟩
    have hne : i ≠ t := fun he => hn (congrArg a he)
    exact ⟨i,⟨by omega,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨(hs t i (by omega) hi).ne',⟨i,⟨by omega,hi⟩,rfl⟩⟩

private lemma indexed_tail_count (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    (restrictedSumset ((Finset.Ico t k).image a)).card =
    (restrictedSumset ((Finset.Ico (t+1) k).image a)).card +
    (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card := by
  have h := endpoint_count ((Finset.Ico t k).image a) (a t)
    (Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨le_rfl,ht⟩,rfl⟩)
  rw [indexed_tail_erase a k t hs ht,Finset.image_image] at h
  exact h

private lemma indexed_tail_bound (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) (htk : t+8 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : (((Finset.Ico t k).image a).image (fun z => z-a t)).gcd id=1)
    (hd : 2*(k-t) ≤ a (k-1)-a t+5) :
    3*(k-t)-7 ≤ (restrictedSumset ((Finset.Ico t k).image a)).card := by
  let T := (Finset.Ico t k).image a
  let N := T.image (fun z => z-a t)
  have hmin : ∀ z ∈ T, a t ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    exact (indexed_le a k hs (by omega) hi.2).mpr hi.1
  have hc : N.card=k-t := by rw [normalize_card T (a t) hmin]; exact indexed_tail_card a k t hs
  have h0 : 0 ∈ N := Finset.mem_image.mpr
    ⟨a t,Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,rfl⟩,by omega⟩
  have hl : a (k-1)-a t ∈ N := Finset.mem_image.mpr
    ⟨a (k-1),Finset.mem_image.mpr ⟨k-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩,rfl⟩
  have hb : ∀ z ∈ N, z ≤ a (k-1)-a t := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_Ico.mp hi
    have hh := (indexed_le a k hs hi.2 (by omega)).mpr (show i ≤ k-1 by omega)
    omega
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 N (a (k-1)-a t)
    (by omega) (by omega) h0 hl hb hg (by omega)
  rw [normalize_sum_card T (a t) hmin,hc] at hh
  exact hh

set_option maxHeartbeats 1000000 in
private lemma indexed_three_generation (a : ℕ → ℕ) (k t : ℕ) (htk : t+3<k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hne : a t+a (t+3) ≠ a (t+1)+a (t+2))
    (he : (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card ≤ 3) :
    (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card=3 ∧
    ∀ s, t+4 ≤ s → s<k → ∃ p q, t<p ∧ p<q ∧ q<s ∧ a s+a t=a p+a q := by
  let X := (Finset.Ico (t+1) k).image a
  have hm (i : ℕ) (hi : t+1 ≤ i) (hik : i<k) : a i ∈ X :=
    Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨hi,hik⟩,rfl⟩
  have hlower (r : ℕ) (hr : r<k) (hrX : ∀ i, t+1 ≤ i → i<k → r ≤ i) :
      ∀ z ∈ X, a r ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    exact (indexed_le a k hs hr hi.2).mpr (hrX i hi.1 hi.2)
  have hmin := hlower (t+1) (by omega) (by omega)
  have hnext : ∀ z ∈ X, z ≠ a (t+1) → a (t+2) ≤ z := by
    intro z hz hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    have hni : i ≠ t+1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi.2).mpr (by omega)
  have hthird : ∀ z ∈ X, z ≠ a (t+1) → z ≠ a (t+2) → a (t+3) ≤ z := by
    intro z hz hn1 hn2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    have hni1 : i ≠ t+1 := fun hh => hn1 (congrArg a hh)
    have hni2 : i ≠ t+2 := fun hh => hn2 (congrArg a hh)
    exact (indexed_le a k hs htk hi.2).mpr (by omega)
  have he' : (X.image (fun z => a t+z) \ restrictedSumset X).card ≤ 3 := by
    simpa only [X,Finset.image_image,Function.comp_def] using he
  obtain ⟨hc,hg⟩ := three_exposed_generation X (a t) (a (t+1)) (a (t+2)) (a (t+3))
    (hs t (t+1) (by omega) (by omega)) (hs (t+1) (t+2) (by omega) (by omega))
    (hs (t+2) (t+3) (by omega) htk)
    (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega)) (hm _ (by omega) htk)
    hmin hnext hthird hne he'
  refine ⟨by simpa only [X,Finset.image_image,Function.comp_def] using hc,?_⟩
  intro s hst hsk
  have hz := hg (a s) (hm s (by omega) hsk)
    (hs (t+1) s (by omega) hsk).ne' (hs (t+2) s (by omega) hsk).ne'
    (hs (t+3) s (by omega) hsk).ne'
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  have hp := Finset.mem_Ico.mp hp
  have hq := Finset.mem_Ico.mp hq
  have htp := hs t p (by omega) hp.2
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq.2 hp.2).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk hq.2).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,by omega,hpq,hqs,by omega⟩

set_option maxHeartbeats 1000000 in
private lemma fifth_choices (a : ℕ → ℕ) (k x y : ℕ) (hk : 6 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) :
    a 5=x+2*y ∨ a 5=2*(x+y) := by
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    clear hb5
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  omega

private lemma three_generation_conditions (a : ℕ → ℕ) (k x y : ℕ) (hk : 8 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hbad : (restrictedSumset ((Finset.Ico 1 k).image a)).card+2 < 3*k-7)
    (hbound2 : 3*(k-2)-7 ≤ (restrictedSumset ((Finset.Ico 2 k).image a)).card)
    (hbound3 : 3*(k-3)-7 ≤ (restrictedSumset ((Finset.Ico 3 k).image a)).card) :
    (∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) ∧
    (∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) ∧
    (((Finset.Ico 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((Finset.Ico 2 k).image a)).card=3 ∧
    (((Finset.Ico 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((Finset.Ico 3 k).image a)).card=3 := by
  have hc1 := indexed_tail_count a k 1 hs (by omega)
  norm_num only at hc1
  have he1 : (((Finset.Ico 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((Finset.Ico 2 k).image a)).card ≤ 3 := by omega
  have hn1 : a 1+a 4 ≠ a 2+a 3 := by rw [h1,h2,h3,h4]; omega
  obtain ⟨hcB,hgB⟩ := indexed_three_generation a k 1 (by omega) hs hn1 he1
  have hgB' : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q := by
    simpa only [h1] using hgB
  have h5 := fifth_choices a k x y (by omega) hx hxy hn3 h1 h2 h3 h4
    (hs 4 5 (by omega) (by omega)) hA hgB'
  have hn2' : a 2+a 5 ≠ a 3+a 4 := by rw [h2,h3,h4]; omega
  norm_num only at hcB
  have hc2 := indexed_tail_count a k 2 hs (by omega)
  norm_num only at hc2
  have he2 : (((Finset.Ico 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((Finset.Ico 3 k).image a)).card ≤ 3 := by omega
  obtain ⟨hcC,hgC⟩ := indexed_three_generation a k 2 (by omega) hs hn2' he2
  refine ⟨hgB',?_,hcB,hcC⟩
  simpa only [h2] using hgC

private lemma enumerate (A : Finset ℕ) (k l : ℕ) (hk : 0<k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ z ∈ A, z ≤ l) :
    ∃ a : ℕ → ℕ, (∀ i j, i<j → j<k → a i<a j) ∧
      (Finset.range k).image a=A ∧ a 0=0 ∧ a (k-1)=l := by
  let e := A.orderEmbOfFin hc
  let a := fun i : ℕ => if h : i<k then e ⟨i,h⟩ else 0
  have hs : ∀ i j, i<j → j<k → a i<a j := by
    intro i j hij hj
    have hi : i<k := by omega
    dsimp only [a]
    rw [dif_pos hi,dif_pos hj]
    exact e.strictMono hij
  have he : (Finset.range k).image a=A := by
    ext z
    simp only [Finset.mem_image,Finset.mem_range]
    have hm : z ∈ A ↔ ∃ i : Fin k, e i=z := (Set.ext_iff.mp (A.range_orderEmbOfFin hc) z).symm
    constructor
    · rintro ⟨i,hi,rfl⟩
      apply hm.mpr
      exact ⟨⟨i,hi⟩,by dsimp [a]; rw [dif_pos hi]⟩
    · intro hz
      obtain ⟨i,hi⟩ := hm.mp hz
      exact ⟨i.val,i.isLt,by simpa [a,i.isLt] using hi⟩
  have hz : a 0=0 := by
    have hz := h0
    rw [← he] at hz
    obtain ⟨i,hi,hi0⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hh := (indexed_le a k hs hk hi).mpr (Nat.zero_le i)
    omega
  have ht : a (k-1)=l := by
    have hl' := hl
    rw [← he] at hl'
    obtain ⟨i,hi,hil⟩ := Finset.mem_image.mp hl'
    have hi := Finset.mem_range.mp hi
    have hle := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-1 by omega)
    have hmem : a (k-1) ∈ A := by rw [← he]; exact Finset.mem_image.mpr ⟨k-1,by simp; omega,rfl⟩
    have htop := hb _ hmem
    omega
  exact ⟨a,hs,he,hz,ht⟩

private lemma indexed_generation (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (he : (((Finset.range k).image a).erase 0 \
      restrictedSumset (((Finset.range k).image a).erase 0)).card=2) :
    ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q := by
  let A := (Finset.range k).image a
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hpos : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have h12 := hs 1 2 (by omega) (by omega)
  have hg := (left_generated_iff A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega))
    hpos h12 hmin hnext).mp he
  intro s hsk hsk'
  have hs0 := hs 0 s (by omega) hsk'
  have hs1 := hs 1 s (by omega) hsk'
  have hs2 := hs 2 s (by omega) hsk'
  have hh := hg (a s) (hm s hsk') (by omega) (by omega) (by omega)
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hh
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hu)
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
  have hp := Finset.mem_range.mp hp
  have hq := Finset.mem_range.mp hq
  have hpn := Finset.ne_of_mem_erase hu
  have hp0 : 0<p := by
    by_contra hn
    have hpz : p=0 := by omega
    rw [hpz,h0] at hpn
    exact hpn rfl
  have hppos : 0<a p := by have := hs 0 p hp0 hp; omega
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq hp).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk' hq).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,hp0,hpq,hqs,heq.symm⟩

private lemma indexed_initial (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have h3 : a 3=a 1+a 2 := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 3 (by omega) (by omega)
    have hp1 : p=1 := by omega
    have hq2 : q=2 := by omega
    simpa only [hp1,hq2] using he
  refine ⟨h3,?_⟩
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 4 (by omega) (by omega)
  have h34 := hs 3 4 (by omega) (by omega)
  have hpU : p ≤ 2 := by omega
  have hqL : 2 ≤ q := by omega
  interval_cases p <;> interval_cases q <;> omega

private lemma indexed_tail_primitive (a : ℕ → ℕ) (k t : ℕ) (hk : 4 ≤ k) (ht : t+3 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0)
    (hg : ((Finset.range k).image a).gcd id=1)
    (he : ((((Finset.range k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((Finset.range k).image a).erase (a (k-1)))).card=2) :
    (((Finset.Ico t k).image a).image (fun z => z-a t)).gcd id=1 := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  let x := l-a (k-2)
  let y := l-a (k-3)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact (indexed_le a k hs (Finset.mem_range.mp hi) (by omega)).mpr (by have := Finset.mem_range.mp hi; omega)
  have hR (i : ℕ) (hi : i<k) : l-a i ∈ A.image (fun z => l-z) :=
    Finset.mem_image.mpr ⟨a i,hm i hi,rfl⟩
  have hx0 : 0<x := by have hh := hs (k-2) (k-1) (by omega) (by omega); dsimp [x,l]; omega
  have hxy : x<y := by
    have hh := hs (k-3) (k-2) (by omega) (by omega)
    have hb' := hb _ (hm (k-2) (by omega))
    dsimp [x,y]
    omega
  have hyt : y ≤ l-a t := by
    have hh := (indexed_le a k hs (by omega) (by omega)).mpr (show t ≤ k-3 by omega)
    dsimp [y]
    omega
  have hmin : ∀ z ∈ (A.image (fun z => l-z)).erase 0, x ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (Nat.sub_self _)
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-2 by omega)
    dsimp [x]
    omega
  have hnext : ∀ z ∈ (A.image (fun z => l-z)).erase 0, z ≠ x → y ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (Nat.sub_self _)
    have hni1 : i ≠ k-2 := by intro hi; subst i; exact hn1 rfl
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-3 by omega)
    dsimp [y]
    omega
  have hh := suffix_gcd_of_right_exposure A l (a t) x y
    (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega)) (hm t (by omega)) hb hg
    (hR (k-2) (by omega)) (hR (k-3) (by omega)) hx0 hxy hyt hmin hnext he
  change ((((Finset.range k).image a).filter (fun z => a t ≤ z)).image (fun z => z-a t)).gcd id=1 at hh
  rwa [indexed_tail a k t hs (by omega)] at hh

private lemma indexed_counterexample_endpoints (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 9 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7) :
    2*k ≤ a (k-1)-a 1+4 ∧
    (((Finset.range k).image a).erase 0 \ restrictedSumset (((Finset.range k).image a).erase 0)).card=2 ∧
    ((((Finset.range k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((Finset.range k).image a).erase (a (k-1)))).card=2 := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hmax : ∀ z ∈ A.erase l, z ≤ a (k-2) := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hprev : ∀ z ∈ A.erase l, z ≠ a (k-2) → z ≤ a (k-3) := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    have hni1 : i ≠ k-2 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have huv := hs (k-3) (k-2) (by omega) (by omega)
  have hvl := hs (k-2) (k-1) (by omega) (by omega)
  have hul := hs (k-3) (k-1) (by omega) (by omega)
  have hu : a (k-3) ∈ A.erase l := Finset.mem_erase.mpr ⟨hul.ne,hm (k-3) (by omega)⟩
  have hv : a (k-2) ∈ A.erase l := Finset.mem_erase.mpr ⟨hvl.ne,hm (k-2) (by omega)⟩
  obtain ⟨hr,_,_,heL,heR⟩ := counterexample_endpoints k hH1 hH2 hH3 SmallerH4 A l
    (a 1) (a 2) (a (k-3)) (a (k-2)) hk hc (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega))
    hb hg hd hsecond (hm 1 (by omega)) (hm 2 (by omega)) hx (hs 1 2 (by omega) (by omega))
    hmin hnext hu hv huv hvl hmax hprev hbad
  exact ⟨hr,heL,heR⟩

private lemma indexed_generation_value (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    ∀ z ∈ (Finset.range k).image a, z ≠ 0 → z ≠ a 1 → z ≠ a 2 →
      z ∈ restrictedSumset (((Finset.range k).image a).erase 0) := by
  intro z hz hn0 hn1 hn2
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have hi := Finset.mem_range.mp hi
  have hi0 : i ≠ 0 := by intro h; rw [h,h0] at hn0; exact hn0 rfl
  have hi1 : i ≠ 1 := fun h => hn1 (congrArg a h)
  have hi2 : i ≠ 2 := fun h => hn2 (congrArg a h)
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg i (by omega) hi
  have hm (j : ℕ) (hj : 0<j) (hjk : j<k) : a j ∈ ((Finset.range k).image a).erase 0 := by
    have hpos : 0<a j := by have := hs 0 j hj hjk; omega
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjk,rfl⟩⟩
  exact mem_restricted.mpr ⟨a p,hm p hp (by omega),a q,hm q (by omega) (by omega),
    (hs p q hpq (by omega)).ne,he.symm⟩

end H4Residual

namespace H4Main
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H4Induction H4Residual

private lemma residue_pair_x (x y u v : ℕ) (hx : 0  <  x) (hxy : x  <  y)
    (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (hu : u % (x+y)=0 ∨ u % (x+y)=x ∨ u % (x+y)=y)
    (hv : v % (x+y)=0 ∨ v % (x+y)=x ∨ v % (x+y)=y)
    (hxx : ¬ (u % (x+y)=x ∧ v % (x+y)=x)) :
    (u+v) % (x+y) ≠ (x+x) % (x+y) := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have mxx : (x+x) % (x+y)=x+x := Nat.mod_eq_of_lt (by omega)
  have myy : (y+y) % (x+y)=y-x := by
    have he : y+y=(y-x)+(x+y) := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have myx : (y+x) % (x+y)=0 := by rw [Nat.add_comm y x,Nat.mod_self]
  rw [Nat.add_mod, mxx]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals simp only [hu,hv,Nat.zero_mod,zero_add,add_zero,mx,my,Nat.mod_self,myy,myx] <;> omega

private lemma residue_pair_y (x y u v : ℕ) (hx : 0  <  x) (hxy : x  <  y)
    (hn2 : y ≠ 2*x)
    (hu : u % (x+y)=0 ∨ u % (x+y)=x ∨ u % (x+y)=y)
    (hv : v % (x+y)=0 ∨ v % (x+y)=x ∨ v % (x+y)=y)
    (hxx : ¬ (u % (x+y)=x ∧ v % (x+y)=x))
    (hyy : ¬ (u % (x+y)=y ∧ v % (x+y)=y)) :
    (u+v) % (x+y) ≠ (y+y) % (x+y) := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have myy : (y+y) % (x+y)=y-x := by
    have he : y+y=(y-x)+(x+y) := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have myx : (y+x) % (x+y)=0 := by rw [Nat.add_comm y x,Nat.mod_self]
  rw [Nat.add_mod, myy]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals simp only [hu,hv,Nat.zero_mod,zero_add,add_zero,mx,my,Nat.mod_self,myx] <;> omega

private lemma regular_tail_mod (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y)) (h7 : a 7=3*(x+y))
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q) :
    ∀ s, 6 ≤ s → s < k → a s % (x+y)=0 := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have m4 : a 4 % (x+y)=x := by
    rw [h4,show 2*x+y=x+(x+y) by omega,Nat.add_mod_right,mx]
  have m5 : a 5 % (x+y)=y := by
    rw [h5,show x+2*y=y+(x+y) by omega,Nat.add_mod_right,my]
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs6 hsk
    by_cases hs8 : s < 8
    · interval_cases s <;> simp only [h6,h7,Nat.mul_mod_left]
    have hlarge : 3*(x+y) < a s := by have := hs 7 s (by omega) hsk; omega
    have hr (i : ℕ) (hi : 0 < i) (his : i < s) :
        a i % (x+y)=0 ∨ (a i % (x+y)=x ∧ (i=1 ∨ i=4)) ∨
          (a i % (x+y)=y ∧ (i=2 ∨ i=5)) := by
      by_cases hi6 : i < 6
      · have hiE : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
        rcases hiE with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨by rw [h1,mx],Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨by rw [h2,my],Or.inl rfl⟩)
        · exact Or.inl (by rw [h3,Nat.mod_self])
        · exact Or.inr (Or.inl ⟨m4,Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨m5,Or.inr rfl⟩)
      · exact Or.inl (ih i his (by omega) (by omega))
    have hres (i : ℕ) (hi : 0 < i) (his : i < s) :
        a i % (x+y)=0 ∨ a i % (x+y)=x ∨ a i % (x+y)=y := by
      rcases hr i hi his with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hsr : a s % (x+y)=0 ∨ a s % (x+y)=x ∨ a s % (x+y)=y := by
      obtain ⟨p,q,hp,hpq,hq,he⟩ := hA s (by omega) hsk
      have rp := hr p hp (by omega)
      have rq := hr q (by omega) hq
      by_cases hp0 : a p % (x+y)=0
      · rw [he,Nat.add_mod,hp0,zero_add,Nat.mod_mod]
        exact hres q (by omega) hq
      by_cases hq0 : a q % (x+y)=0
      · rw [he,Nat.add_mod,hq0,add_zero,Nat.mod_mod]
        exact hres p hp (by omega)
      have hpE : p=1 ∨ p=2 ∨ p=4 ∨ p=5 := by omega
      have hqE : q=1 ∨ q=2 ∨ q=4 ∨ q=5 := by omega
      rcases hpE with rfl | rfl | rfl | rfl <;>
        rcases hqE with rfl | rfl | rfl | rfl <;> simp only [h1,h2,h4,h5] at he <;> omega
    rcases hsr with h | h | h
    · exact h
    · obtain ⟨p,q,hp,hpq,hq,he⟩ := hB s (by omega) hsk
      have hxx : ¬ (a p % (x+y)=x ∧ a q % (x+y)=x) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hn := residue_pair_x x y (a p) (a q) hx hxy hn2 hn3
        (hres p (by omega) (by omega)) (hres q (by omega) hq) hxx
      have heq : (a p+a q) % (x+y)=(x+x) % (x+y) := by
        rw [← he,Nat.add_mod,h,mx]
      exact False.elim (hn heq)
    · obtain ⟨p,q,hp,hpq,hq,he⟩ := hC s (by omega) hsk
      have hxx : ¬ (a p % (x+y)=x ∧ a q % (x+y)=x) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hyy : ¬ (a p % (x+y)=y ∧ a q % (x+y)=y) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hn := residue_pair_y x y (a p) (a q) hx hxy hn2
        (hres p (by omega) (by omega)) (hres q (by omega) hq) hxx hyy
      have heq : (a p+a q) % (x+y)=(y+y) % (x+y) := by
        rw [← he,Nat.add_mod,h,my]
      exact False.elim (hn heq)

private lemma triple_exception (a : ℕ → ℕ) (k x y : ℕ)
    (hk : 9 ≤ k) (hx : 0  <  x) (hxy : x < y)
    (hcop : Nat.gcd x y=1) (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (hprimitive : (((Finset.Ico 6 k).image a).image (fun z => z-a 6)).gcd id=1) :
    x=2 ∧ y=3 ∧ a 5=8 ∧ a 6=9 := by
  obtain ⟨h5,h6 | ⟨hx2,hy3,ha6⟩⟩ := three_generation_first_seven a k x y (by omega)
    hx hxy hcop hne2 hne3 h1 h2 h3 h4 (hs 4 5 (by omega) (by omega))
    (hs 5 6 (by omega) (by omega)) hA hB hC
  · have hn2 := H4Families.coprime_not_double x y hcop hne2
    have hn3 := coprime_not_triple x y hcop hne3
    have h7 := regular_step_7 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 hs hA hB hC (by omega)
    have hr := regular_tail_mod a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 h7 hs hA hB hC
    have hd : x+y ∣ (((Finset.Ico 6 k).image a).image (fun z => z-a 6)).gcd id := by
      apply Finset.dvd_gcd
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      have hi := Finset.mem_Ico.mp hi
      exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero (hr i hi.1 hi.2))
        (by rw [h6]; exact dvd_mul_left (x+y) 2)
    rw [hprimitive] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  · exact ⟨hx2,hy3,by omega,ha6⟩

private lemma oriented_residual (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 12 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card  <  3*k-7) :
    (∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q) ∧
    Nat.gcd (a 1) (a 2)=1 ∧ a 3=a 1+a 2 ∧
    (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) ∧
    (a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10) ∧
    (a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12) := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hA0 : 0 ∈ A := h0 ▸ hm 0 (by omega)
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  obtain ⟨_,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 SmallerH4 a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation a k (by omega) h0 hs heL
  have hgenV := indexed_generation_value a k (by omega) h0 hs hgen
  have hcop : Nat.gcd (a 1) (a 2)=1 := by
    rw [← generated_gcd A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega)) hgenV]
    exact hg
  obtain ⟨hthird,hfourth⟩ := indexed_initial a k (by omega) hs hgen
  refine ⟨hgen,hcop,hthird,hfourth,?_,?_⟩
  · intro h4 hne
    have hprefix : ∀ z ∈ A, z < a 1+2*a 2 → z=0 ∨ z=a 1 ∨ z=a 2 ∨ z=a 1+a 2 := by
      intro z hz hz4
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have hi := Finset.mem_range.mp hi
      have hi4 : i < 4 := by
        by_contra hn
        have := (indexed_le a k hs (by omega) hi).mpr (show 4 ≤ i by omega)
        omega
      interval_cases i <;> omega
    exact (counterexample_fourth k hH1 hH2 hH3 SmallerH4 A l (a 1) (a 2) (by omega) hc
      hA0 (hm (k-1) (by omega)) hb hx hxy (hm 1 (by omega)) (hm 2 (by omega))
      (hthird ▸ hm 3 (by omega)) (h4 ▸ hm 4 (by omega)) hprefix hg heL hne hbad).2
  · intro h4 hne2 hne3
    by_cases hshort2 : a (k-1)-a 2 ≤ 2*k-10
    · exact Or.inr (Or.inl hshort2)
    by_cases hshort3 : a (k-1)-a 1-a 2 ≤ 2*k-12
    · exact Or.inr (Or.inr hshort3)
    have hbound2 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 2 (by omega) (by omega) hs
      (indexed_tail_primitive a k 2 (by omega) (by omega) hs h0 hg heR) (by omega)
    have hbound3 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 3 (by omega) (by omega) hs
      (indexed_tail_primitive a k 3 (by omega) (by omega) hs h0 hg heR) (by rw [hthird]; omega)
    have herase : A.erase 0=(Finset.Ico 1 k).image a := by
      simpa only [Nat.Ico_zero_eq_range,h0] using indexed_tail_erase a k 0 hs (by omega)
    have hcount := left_count A hA0
    rw [heL,herase] at hcount
    have hbad1 : (restrictedSumset ((Finset.Ico 1 k).image a)).card+2  <  3*k-7 := by
      have hh : (restrictedSumset A).card  <  3*k-7 := hbad
      rwa [hcount] at hh
    have hn2 := H4Families.coprime_not_double (a 1) (a 2) hcop hne2
    have hn3 := coprime_not_triple (a 1) (a 2) hcop hne3
    obtain ⟨hB,hC,_,_⟩ := three_generation_conditions a k (a 1) (a 2) (by omega) hx hxy hn2 hn3
      rfl rfl hthird h4 hs hgen hbad1 hbound2 hbound3
    exact Or.inl (triple_exception a k (a 1) (a 2) (by omega) hx hxy hcop hne2 hne3
      rfl rfl hthird h4 hs hgen hB hC
      (indexed_tail_primitive a k 6 (by omega) (by omega) hs h0 hg heR))

end H4Main
namespace H4Main
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H4Induction H4Residual

section Assembly
variable
    (hSeeds : ∀ (k : ℕ), 14 ≤ k →
      (∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
        X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (restrictedSumset X).card) →
      ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
        (∀ u v, u  <  v → v  <  k → a u  <  a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
        2 * (k - 2) ≤ a (k - 2) →
        ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
          (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
        (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
        (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
          z ∈ restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
        3 * k - 7 ≤ (restrictedSumset A).card)
    (hBoundary : ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
      (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
      x ∈ P → y ∈ P → 0  <  x → x  <  y → (∀ z ∈ P, 0  <  z → x ≤ z) → (∀ z ∈ P, 0  <  z → z ≠ x → y ≤ z) →
      ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
      (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0)) →
      P.gcd id = 1 → (restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4))
    (hCrossing : ∀ (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ),
      (∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card) →
      (14 ≤ k) →
      (A=(Finset.range k).image a) →
      (∀ i j, i  <  j → j  <  k → a i  <  a j) →
      (a 0=0) →
      (a (k-1)=l) →
      (A.gcd id=1) →
      (2*k ≤ l+2) →
      ((restrictedSumset A).card ≤ 3*k-8) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0)) →
      (6 ≤ a 2) →
      (a 1=1 → 8 ≤ a 2) →
      (l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) →
      ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3))
    (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)

include hSeeds hH1 hH2 hH3 in
private lemma orientation (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (k14 : 14 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card  <  3*k-7) :
    (∀ z ∈ (Finset.range k).image a, z ≠ 0 → z ≠ a 1 → z ≠ a 2 →
      z ∈ restrictedSumset (((Finset.range k).image a).erase 0)) ∧
    (∀ z ∈ ((Finset.range k).image a).image (fun x => a (k-1)-x),
      z ≠ 0 → z ≠ a (k-1)-a (k-2) → z ≠ a (k-1)-a (k-3) →
      z ∈ restrictedSumset ((((Finset.range k).image a).image (fun x => a (k-1)-x)).erase 0)) ∧
    (a (k-1)-a 2+10 ≤ 2*k ∨ a (k-1)-a 1-a 2+12 ≤ 2*k) ∧
    6 ≤ a 2 ∧ (a 1=1 → 8 ≤ a 2) := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  obtain ⟨hr,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation_value a k (by omega) h0 hs
    (indexed_generation a k (by omega) h0 hs heL)
  let b := fun i => l-a (k-1-i)
  have hbs : ∀ i j, i < j → j < k → b i < b j :=
    sorted_reflection_strict a k l hs (fun i hi => hb _ (hm i hi))
  have hb0 : b 0=0 := by dsimp [b,l]; simp
  have hb1 : b 1=l-a (k-2) := by dsimp [b]; congr 2 <;> omega
  have hb2 : b 2=l-a (k-3) := by dsimp [b]; congr 2 <;> omega
  have hB : A.image (fun x => l-x)=(Finset.range k).image b := sorted_reflection a k l
  have hBe : (((Finset.range k).image b).erase 0 \
      restrictedSumset (((Finset.range k).image b).erase 0)).card=2 := by
    rw [← hB,reflection_exposure A l (hm (k-1) (by omega)) hb]
    exact heR
  have hgenB := indexed_generation_value b k (by omega) hb0 hbs
    (indexed_generation b k (by omega) hb0 hbs hBe)
  have hgenR : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0) := by
    simpa only [hB,hb1,hb2] using hgenB
  have hsmall : ¬ (a 1=1 ∧ (a 2=2 ∨ a 2=3)) := by
    intro hn
    have hh := hSeeds k k14 ih A a l hc rfl hs h0 rfl hg hd (by omega)
      (Or.inl hn) hgen hgenR
    exact (Nat.not_le_of_lt hbad) hh
  have hexception : ¬ (a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9) := by
    intro hn
    have hh := hSeeds k k14 ih A a l hc rfl hs h0 rfl hg hd (by omega)
      (Or.inr (Or.inr hn)) hgen hgenR
    exact (Nat.not_le_of_lt hbad) hh
  obtain ⟨_,_,h3,h4,hupper,hlower⟩ := oriented_residual k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  have hne2 : a 1 ≠ 1 ∨ a 2 ≠ 2 := by omega
  have hne3 : a 1 ≠ 1 ∨ a 2 ≠ 3 := by omega
  have htail : l-a 2+10 ≤ 2*k ∨ l-a 1-a 2+12 ≤ 2*k := by
    rcases h4 with h4 | h4
    · rcases hlower h4 hne2 hne3 with hh | hh | hh
      · exact False.elim (hexception ⟨hh.1,hh.2.1,by omega,by omega,hh.2.2.1,hh.2.2.2⟩)
      · left; dsimp [l]; omega
      · right; dsimp [l]; omega
    · have := hupper h4 hne2
      left; dsimp [l]; omega
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  refine ⟨hgen,hgenR,htail,?_,?_⟩
  · change 2*k ≤ l+2 at hd
    rcases htail with htail | htail <;> omega
  · intro hx1
    change 2*k ≤ l+2 at hd
    rcases htail with htail | htail <;> omega

include hBoundary hCrossing hH1 hH2 hH3 in
private lemma canonical_contradiction (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ i j, i < j → j < k → a i < a j)
    (h0 : a 0=0) (hl : a (k-1)=l) (hg : A.gcd id=1) (hd : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card  <  3*k-7)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hy : 6 ≤ a 2) (hseed : a 1=1 → 8 ≤ a 2)
    (htail : l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) : False := by
  obtain ⟨K,j,p,hK,hj6,hjK,hp,hp9,hpk,hP⟩ := hCrossing A a k l ih hk hA hs h0 hl hg hd
    (by omega) hgen hgenR hy hseed htail
  let P := A.filter (fun z => z ≤ a (j+2))
  change P=(Finset.range (j+3)).image a ∧ _ at hP
  obtain ⟨hPA,hPc,hPg,hPgen,haj,haj1,haj2,hPeq,_⟩ := hP
  have hjk : j+3  <  k := by omega
  have hm (i : ℕ) (hi : i  <  k) : a i ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hPm (i : ℕ) (hi : i  <  j+3) : a i ∈ P := by
    rw [hPA]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hP0 : 0 ∈ P := h0 ▸ hPm 0 (by omega)
  have hPb : ∀ z ∈ P, z ≤ a (j+2) := fun z hz => (Finset.mem_filter.mp hz).2
  have hbefore : ∀ z ∈ P, z ≠ a (j+2) → z ≤ 2*p-5 := by
    intro z hz hn
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ j+2 := fun he => hn (congrArg a he)
    have hh := (indexed_le a k hs (by omega) (by omega)).mpr (show i ≤ j+1 by omega)
    omega
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have hmin : ∀ z ∈ P, 0  <  z → a 1 ≤ z := by
    intro z hz hz0
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; rw [he,h0] at hz0; omega
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hnext : ∀ z ∈ P, 0  <  z → z ≠ a 1 → a 2 ≤ z := by
    intro z hz hz0 hn
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; rw [he,h0] at hz0; omega
    have hi1 : i ≠ 1 := fun he => hn (congrArg a he)
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hcanonical := hBoundary P p (a (j+2)) (a 1) (a 2) hp9 hPc hP0
    (hPm (j+2) (by omega)) hPb haj2
    ⟨haj ▸ hPm j (by omega),haj1 ▸ hPm (j+1) (by omega)⟩ hbefore
    (hPm 1 (by omega)) (hPm 2 (by omega)) hx hxy hmin hnext
    (by by_cases hx1 : a 1=1; exact Or.inr ⟨hx1,hseed hx1⟩; exact Or.inl ⟨by omega,hy⟩)
    hPgen hPg hPeq
  have h1P : 1 ∈ P := by rw [hcanonical]; simp
  have h1A : 1 ∈ A := (Finset.mem_filter.mp h1P).1
  have hrun : Finset.Icc (p-1) (p-1+(p-2)-1) ⊆ A := by
    intro z hz
    have hzI : z ∈ Finset.Icc (p-1) (2*p-4) := by
      have hz := Finset.mem_Icc.mp hz
      exact Finset.mem_Icc.mpr (by omega)
    have hzP : z ∈ P := by rw [hcanonical]; exact Finset.mem_union_right _ hzI
    exact (Finset.mem_filter.mp hzP).1
  have hsmall : ∀ z ∈ A, z  <  p-1 → z=0 ∨ z=1 := by
    intro z hz hzlt
    have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hz,by rcases haj2 with h | h <;> omega⟩
    rw [hcanonical] at hzP
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at hzP
    omega
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-1 by omega)
    omega
  have hh := H4Overlap.outer_middle_run k hH1 hH2 hH3 ih A l (p-1) (p-2) (l+2-2*k)
    hc (h0 ▸ hm 0 (by omega)) h1A (hl ▸ hm (k-1) (by omega)) hb
    (by omega) (by omega) (by omega) hrun hsmall (by omega)
  omega

include hSeeds hBoundary hCrossing hH1 hH2 hH3 in
private lemma indexed_step (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 14 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4) :
    3*k-7 ≤ (restrictedSumset ((Finset.range k).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7 := by omega
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  obtain ⟨hleft,hgen,hgenR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  let b := fun i => l-a (k-1-i)
  have hbs : ∀ i j, i < j → j < k → b i < b j :=
    sorted_reflection_strict a k l hs (fun i hi => hb _ (hm i hi))
  have hb0 : b 0=0 := by dsimp [b,l]; simp
  have hbl : b (k-1)=l := by dsimp [b]; simp only [Nat.sub_self,h0,Nat.sub_zero]
  have hb1 : b 1=l-a (k-2) := by dsimp [b]; congr 2 <;> omega
  have hb2 : b 2=l-a (k-3) := by dsimp [b]; congr 2 <;> omega
  have hbsecond : b (k-2)=l-a 1 := by dsimp [b]; congr 2 <;> omega
  have hB : A.image (fun x => l-x)=(Finset.range k).image b := sorted_reflection a k l
  have hbg : ((Finset.range k).image b).gcd id=1 := by
    rw [← hB,reflect_gcd A l (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega)) hb]
    exact hg
  have hbd : 2*k ≤ b (k-1)+2 := by rw [hbl]; exact hd
  have hbsecond' : 2*k ≤ b (k-2)+4 := by rw [hbsecond]; exact hleft
  have hbbad : (restrictedSumset ((Finset.range k).image b)).card < 3*k-7 := by
    rw [← hB,reflect_sum_card A l hb]
    exact hbad
  obtain ⟨hL,hR,_,hy,hseed⟩ := orientation hSeeds hH1 hH2 hH3 k ih a hk h0 hs hg hd hsecond hbad
  obtain ⟨_,_,htail,_,_⟩ := orientation hSeeds hH1 hH2 hH3 k ih b hk hb0 hbs hbg hbd hbsecond' hbbad
  rw [hbl,hb1,hb2] at htail
  exact canonical_contradiction hBoundary hCrossing hH1 hH2 hH3 k ih A a l hk hc rfl hs h0 rfl hg hd
    hbad hL hR hy hseed htail

end Assembly
end H4Main

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

theorem h4_from_fourteen
    (hSeeds : ∀ (k : ℕ), 14 ≤ k →
      (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
        X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (restrictedSumset X).card) →
      ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
        (∀ u v, u < v → v < k → a u < a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
        2 * (k - 2) ≤ a (k - 2) →
        ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
          (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
        (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
        (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
          z ∈ restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
        3 * k - 7 ≤ (restrictedSumset A).card)
    (hBoundary : ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
      (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
      x ∈ P → y ∈ P → 0 < x → x < y → (∀ z ∈ P, 0 < z → x ≤ z) → (∀ z ∈ P, 0 < z → z ≠ x → y ≤ z) →
      ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
      (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0)) →
      P.gcd id = 1 → (restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4))
    (hCrossing : ∀ (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ),
      (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card) →
      (14 ≤ k) →
      (A=(Finset.range k).image a) →
      (∀ i j, i < j → j < k → a i < a j) →
      (a 0=0) →
      (a (k-1)=l) →
      (A.gcd id=1) →
      (2*k ≤ l+2) →
      ((restrictedSumset A).card ≤ 3*k-8) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0)) →
      (6 ≤ a 2) →
      (a 1=1 → 8 ≤ a 2) →
      (l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) →
      ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3))
    (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (hBase : ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), 14 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (restrictedSumset A).card := by
  have hall : ∀ k, ∀ (A : Finset ℕ) (l : ℕ), A.card=k → 8 ≤ k →
      0 ∈ A → l ∈ A → (∀ z ∈ A, z ≤ l) → A.gcd id=1 →
      2*k ≤ l+2 → (∃ z ∈ A, z ≠ l ∧ 2*k ≤ z+4) →
      3*k-7 ≤ (restrictedSumset A).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A l hc hk h0 hl hb hg hd hsecond
      by_cases hk13 : k ≤ 13
      · have hh := hBase A l (by omega) (by omega) h0 hl hb hg (by omega) (by simpa only [hc] using hsecond)
        simpa only [hc] using hh
      have hk14 : 14 ≤ k := by omega
      have smaller : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
          X.card=n → 0 ∈ X → d ∈ X → (∀ z ∈ X, z ≤ d) → X.gcd id=1 →
          2*n ≤ d+2 → (∃ z ∈ X, z ≠ d ∧ 2*n ≤ z+4) →
          3*n-7 ≤ (restrictedSumset X).card := by
        intro n hn hnk X d hX
        exact ih n hnk X d hX hn
      obtain ⟨a,hs,hA,ha0,hal⟩ := H4Residual.enumerate A k l (by omega) hc h0 hl hb
      have hpen : 2*k ≤ a (k-2)+4 := by
        obtain ⟨z,hz,hzn,hzlarge⟩ := hsecond
        rw [← hA] at hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        have hi := Finset.mem_range.mp hi
        have hin : i ≠ k-1 := by intro he; apply hzn; rw [he,hal]
        have hh := (H4Residual.indexed_le a k hs hi (by omega)).mpr (show i ≤ k-2 by omega)
        omega
      have hh := H4Main.indexed_step hSeeds hBoundary hCrossing hH1 hH2 hH3 k smaller a hk14 ha0 hs
        (by rwa [hA]) (by rwa [hal]) hpen
      rwa [hA] at hh
  intro A l hk h0 hl hb hg hd hsecond
  exact hall A.card A l rfl (by omega) h0 hl hb hg hd hsecond

end MainPart

/-! ## Assembly -/

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R2_H2_R1.H4 := by
  intro hS hB g0 hbase
  obtain ⟨g1, g2, g3⟩ := g0
  exact MainPart.h4_from_fourteen (hS g3) hB
    (fun A a k l S hk hA ha h0 hl hg hd hbad hgen hgenR hy hseed htail =>
      CrossingPart.H4Crossing.two_orientation_crossing A a k l g1 g2 g3 S hk hA ha h0 hl hg hd hbad hgen hgenR hy
        hseed htail)
    g1 g2 g3 hbase

end OMA.R_arxiv_2608_04760_R2_H2_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/proofs/arxiv-2402.01471.R2.H4.R1.H4.R1.H1.lean (via LTS Wiki)
namespace SeedCase

namespace H4SmallSuffix
open H4Basic

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2

def four_element_bound (X : Finset ℕ) (hc : X.card = 4) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  have h := two_mul_card_sub_three_le X (by omega)
  omega

def coefficient_injective (x y F : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hlarge : F < y) :
    Set.InjOn (fun p : ℕ × ℕ => p.1*x+p.2*y)
      {p | p.1 ≤ F ∧ p.2 ≤ F} := by
  intro p hp q hq he
  dsimp at hp hq he ⊢
  have hnot (a b c d : ℕ) (ha : a ≤ F) (hb : b ≤ F)
      (hac : a < c) (hdb : d < b)
      (heq : a*x+b*y=c*x+d*y) (hc : c ≤ F) : False := by
    have hmul : (c-a)*x=(b-d)*y := by
      have hca : c-a+a=c := Nat.sub_add_cancel (by omega)
      have hbd : b-d+d=b := Nat.sub_add_cancel (by omega)
      nlinarith
    have hdvd : y ∣ (c-a)*x := by rw [hmul]; exact dvd_mul_left _ _
    have hd : y ∣ c-a := (hcop.symm.dvd_mul_right).mp hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < c-a) hd
    omega
  have hfst : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hh | hh | hh
    · have hv : q.2 < p.2 := by nlinarith
      exact False.elim (hnot p.1 p.2 q.1 q.2 hp.1 hp.2 hh hv he hq.1)
    · exact hh
    · have hv : p.2 < q.2 := by nlinarith
      exact False.elim (hnot q.1 q.2 p.1 p.2 hq.1 hq.2 hh hv he.symm hp.1)
  have hsnd : p.2 = q.2 := by rw [hfst] at he; nlinarith
  exact Prod.ext hfst hsnd

def formal_specialization (V : Finset (ℕ × ℕ)) (x y F : ℕ)
    (hbound : ∀ p ∈ V, p.1 ≤ F ∧ p.2 ≤ F)
    (hsbound : ∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ F ∧ p.2 ≤ F)
    (hinj : Set.InjOn (fun p : ℕ × ℕ => p.1*x+p.2*y) {p | p.1 ≤ F ∧ p.2 ≤ F}) :
    (((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ≤
      (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  let S := ((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))
  have hc : (S.image (fun p => p.1*x+p.2*y)).card = S.card :=
    Finset.card_image_of_injOn (fun p hp q hq he => hinj (hsbound p hp) (hsbound q hq) he)
  have hsub : S.image (fun p => p.1*x+p.2*y) ⊆
      restrictedSumset (V.image (fun p => p.1*x+p.2*y)) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
    have hh := add_mem_restrictedSumset (A := V.image (fun p => p.1*x+p.2*y))
      (Finset.mem_image.mpr ⟨p,hp,rfl⟩) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
      (fun he => hn (hinj (hbound p hp) (hbound q hq) he))
    convert hh using 1 <;> dsimp <;> ring
  have hh := Finset.card_le_card hsub
  rwa [hc] at hh

set_option maxRecDepth 10000 in
def FormalSmallOK5 :
    ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))),
      8 ≤ (((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ∧
      (∀ p ∈ V, p.1 ≤ 5 ∧ p.2 ≤ 5) ∧
      (∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ 5 ∧ p.2 ≤ 5) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CollisionSmallOK5 :
    ∀ x ∈ Finset.Icc 1 5, ∀ y ∈ Finset.Icc (x+1) 5,
      Nat.Coprime x y → ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))),
      let X := V.image (fun p => p.1*x+p.2*y)
      8 ≤ X.sup id → 8 ≤ (restrictedSumset X).card := by
  intro x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> decide

def formal_bound_5 (V : Finset (ℕ × ℕ))
    (hV : V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))))
    (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hcop : Nat.Coprime x y)
    (hdiam : 8 ≤ (V.image (fun p => p.1*x+p.2*y)).sup id) :
    8 ≤ (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  by_cases hy : y ≤ 5
  · exact CollisionSmallOK5 x (Finset.mem_Icc.mpr ⟨hx,by omega⟩)
      y (Finset.mem_Icc.mpr ⟨by omega,hy⟩) hcop V hV hdiam
  · have hf := FormalSmallOK5 V hV
    exact hf.1.trans (formal_specialization V x y 5 hf.2.1 hf.2.2
      (coefficient_injective x y 5 hx (by omega) hcop (by omega)))

set_option maxRecDepth 10000 in
def FormalSmallOK6 :
    ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))),
      11 ≤ (((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ∧
      (∀ p ∈ V, p.1 ≤ 8 ∧ p.2 ≤ 8) ∧
      (∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ 8 ∧ p.2 ≤ 8) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CollisionSmallOK6 :
    ∀ x ∈ Finset.Icc 1 8, ∀ y ∈ Finset.Icc (x+1) 8,
      Nat.Coprime x y → ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))),
      let X := V.image (fun p => p.1*x+p.2*y)
      10 ≤ X.sup id → 11 ≤ (restrictedSumset X).card := by
  intro x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> decide

def formal_bound_6 (V : Finset (ℕ × ℕ))
    (hV : V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))))
    (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hcop : Nat.Coprime x y)
    (hdiam : 10 ≤ (V.image (fun p => p.1*x+p.2*y)).sup id) :
    11 ≤ (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  by_cases hy : y ≤ 8
  · exact CollisionSmallOK6 x (Finset.mem_Icc.mpr ⟨hx,by omega⟩)
      y (Finset.mem_Icc.mpr ⟨by omega,hy⟩) hcop V hV hdiam
  · have hf := FormalSmallOK6 V hV
    exact hf.1.trans (formal_specialization V x y 8 hf.2.1 hf.2.2
      (coefficient_injective x y 8 hx (by omega) hcop (by omega)))

def generated_fifth (A : Finset ℕ) (x y z w v : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w) (hwv : w < v)
    (hA : A = {0,x,y,z,w,v})
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hw : w ∈ restrictedSumset (A.erase 0))
    (hv : v ∈ restrictedSumset (A.erase 0)) :
    z=x+y ∧ ((w=2*x+y ∧ (v=3*x+y ∨ v=x+2*y ∨ v=2*x+2*y ∨ v=3*x+2*y)) ∨
      (w=x+2*y ∧ (v=2*x+2*y ∨ v=x+3*y ∨ v=2*x+3*y))) := by
  have hez := generated_third A x y z hx hxy hz (by
    intro a ha ha0 haz
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  subst z
  have hew := generated_fourth A x y w hx hxy hw hzw (by
    intro a ha ha0 haw
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  refine ⟨rfl,?_⟩
  obtain ⟨a,ha,b,hb,ha0,hab,hbv,he⟩ := generated_pair_earlier A hv
  simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases hew with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def generated_bound_5 (A : Finset ℕ) (x y z w : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hA : A = {0,x,y,z,w}) (hg : A.gcd id = 1)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hdiam : 8 ≤ A.sup id) : 8 ≤ (restrictedSumset A).card := by
  have hcop : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one, ← generated_gcd A x y (by simp [hA]) (by simp [hA]) hgen]
    exact hg
  have hz := hgen z (by simp [hA]) (by omega) (by omega) (by omega)
  have hw := hgen w (by simp [hA]) (by omega) (by omega) (by omega)
  have hez := generated_third A x y z hx hxy hz (by
    intro a ha ha0 haz
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
  subst z
  have hew := generated_fourth A x y w hx hxy hw hzw (by
    intro a ha ha0 haw
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
  rcases hew with rfl | rfl
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_5 ({(0,0),(1,0),(0,1),(1,1),(2,1)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_5 ({(0,0),(1,0),(0,1),(1,1),(1,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh

def generated_bound_6 (A : Finset ℕ) (x y z w v : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hwv : w < v)
    (hA : A = {0,x,y,z,w,v}) (hg : A.gcd id = 1)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hdiam : 10 ≤ A.sup id) : 11 ≤ (restrictedSumset A).card := by
  have hcop : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one, ← generated_gcd A x y (by simp [hA]) (by simp [hA]) hgen]
    exact hg
  have hz := hgen z (by simp [hA]) (by omega) (by omega) (by omega)
  have hw := hgen w (by simp [hA]) (by omega) (by omega) (by omega)
  have hv := hgen v (by simp [hA]) (by omega) (by omega) (by omega)
  obtain ⟨hez,he⟩ := generated_fifth A x y z w v hx hxy hyz hzw hwv hA hz hw hv
  subst z
  rcases he with ⟨rfl,rfl | rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh

def lemma29 (A : Finset ℕ) (a : ℕ → ℕ) (n : ℕ)
    (hn : n=4 ∨ n=5 ∨ n=6) (hc : A.card=n)
    (hA : A=(Finset.range n).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i<j → j<n → a i<a j) (hg : A.gcd id=1)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hdiam : 2*n-2 ≤ A.sup id) : 3*n-7 ≤ (restrictedSumset A).card := by
  rcases hn with rfl | rfl | rfl
  · simpa only [hc] using four_element_bound A hc
  · have he : A={0,a 1,a 2,a 3,a 4} := by
      have hr : Finset.range 5=({0,1,2,3,4} : Finset ℕ) := by decide
      rw [hA,hr]
      simp [hzero]
    exact generated_bound_5 A (a 1) (a 2) (a 3) (a 4)
      (by have := hstrict 0 1 (by decide) (by decide); omega)
      (hstrict 1 2 (by decide) (by decide)) (hstrict 2 3 (by decide) (by decide))
      (hstrict 3 4 (by decide) (by decide)) he hg hgen hdiam
  · have he : A={0,a 1,a 2,a 3,a 4,a 5} := by
      have hr : Finset.range 6=({0,1,2,3,4,5} : Finset ℕ) := by decide
      rw [hA,hr]
      simp [hzero]
    exact generated_bound_6 A (a 1) (a 2) (a 3) (a 4) (a 5)
      (by have := hstrict 0 1 (by decide) (by decide); omega)
      (hstrict 1 2 (by decide) (by decide)) (hstrict 2 3 (by decide) (by decide))
      (hstrict 3 4 (by decide) (by decide)) (hstrict 4 5 (by decide) (by decide)) he hg hgen hdiam

end H4SmallSuffix

namespace H4Density

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

def mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a  ≠  b ∧ a + b = s := by
  constructor
  · intro hs
    obtain ⟨⟨a, b⟩, hp, he⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

def restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

def restricted_pos {A : Finset ℕ} {s : ℕ} (hs : s ∈ restrictedSumset A) : 0 < s := by
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  omega

def restricted_insert (C : Finset ℕ) (l : ℕ) (hl : l ∉ C) :
    restrictedSumset (insert l C) = restrictedSumset C ∪ C.image (fun a => l + a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hla | haC
    · subst a
      have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hn)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbC, rfl⟩)
    · rcases Finset.mem_insert.mp hb with hlb | hbC
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haC, Nat.add_comm _ _⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haC hbC hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem ha) (fun he => hl (he ▸ ha))

def interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p  ≤  t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (Finset.Icc p (t - p)).card  ≤  2 * (C ∩ Finset.Icc p (t - p)).card) :
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ Finset.Icc p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := Finset.Icc p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p  ≤  x ∧ x  ≤  t - p := by
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxC, Finset.mem_Icc.mp hxI⟩
  have hF : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · exact (Finset.mem_inter.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyb := hE y hy
      exact Finset.mem_Icc.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, Finset.mem_singleton]
    omega
  have hcap : (E ∩ F).card  ≤  (t + 1) % 2 := by
    have hh := Finset.card_le_card hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, Finset.card_singleton] at hh
      omega
    · rw [if_neg ht, Finset.card_empty] at hh
      omega
  have huc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  change I.card  ≤  2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine Finset.mem_image.mpr ⟨t - x,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases Finset.mem_union.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x  ≠  t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

def prefix_missing (C : Finset ℕ) (N b : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbN : b  ≤  N) (hmiss : b ∉ restrictedSumset C) :
    b % 2 = 0 ∧ b ∉ C ∧ b / 2 ∈ C ∧
      (C ∩ Finset.Icc 0 b).card = b / 2 + 1 ∧
      (∀ x  ≤  b, x  ≠  b / 2 → (x ∈ C ↔ b - x ∉ C)) := by
  have hd := hdense b hbN
  have hr := interval_reflection C 0 b (by omega) hmiss (by
    rw [Nat.sub_zero, Nat.card_Icc]
    omega)
  simp only [Nat.sub_zero, Nat.mul_zero] at hr
  have hpar : b % 2 = 0 := by omega
  have hnot : b ∉ C := by
    intro hbC
    have hh := add_mem_restrictedSumset h0 hbC (by omega)
    exact hmiss (by simpa only [Nat.zero_add] using hh)
  have hmid : b / 2 ∈ C := ((hr.1 (b / 2) (by omega) (by omega)).2.mpr (by omega)).1
  refine ⟨hpar, hnot, hmid, by omega, ?_⟩
  intro x hxb hne
  have hx := hr.1 x (by omega) hxb
  constructor
  · intro hxC hrC
    have hh := hx.2.mp ⟨hxC, hrC⟩
    omega
  · intro hrC
    exact hx.1.resolve_right hrC

def missing_successor (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : b < N) (hc : 2 * (C ∩ Finset.Icc 0 b).card = b + 2) : b + 1 ∈ C := by
  by_contra hn
  have he : C ∩ Finset.Icc 0 (b + 1) = C ∩ Finset.Icc 0 b := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxB⟩
      refine ⟨hxC, hx0, ?_⟩
      have hne : x  ≠  b + 1 := fun he => hn (he ▸ hxC)
      omega
    · rintro ⟨hxC, hx0, hxB⟩
      exact ⟨hxC, hx0, by omega⟩
  have hd := hdense (b + 1) (by omega)
  rw [he] at hd
  omega

def prefix_split (C : Finset ℕ) (b d : ℕ) (hbd : b  ≤  d) :
    (C ∩ Finset.Icc 0 b).card + (C ∩ Finset.Icc (b + 1) d).card =
      (C ∩ Finset.Icc 0 d).card := by
  have he : C ∩ Finset.Icc 0 d = (C ∩ Finset.Icc 0 b) ∪ (C ∩ Finset.Icc (b + 1) d) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxd⟩
      by_cases hxb : x  ≤  b
      · exact Or.inl ⟨hxC, hx0, hxb⟩
      · exact Or.inr ⟨hxC, by omega, hxd⟩
    · rintro (⟨hxC, hx0, hxb⟩ | ⟨hxC, hxb, hxd⟩)
      · exact ⟨hxC, hx0, by omega⟩
      · exact ⟨hxC, by omega, hxd⟩
  have hd : Disjoint (C ∩ Finset.Icc 0 b) (C ∩ Finset.Icc (b + 1) d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hyI := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

def complementary_interval_count (C : Finset ℕ) (p q t : ℕ) (hpq : p  ≤  q) (hqt : q  ≤  t)
    (hr : ∀ x, p  ≤  x → x  ≤  q → (x ∈ C ↔ t - x ∉ C)) :
    (C ∩ Finset.Icc p q).card + (C ∩ Finset.Icc (t - q) (t - p)).card = q - p + 1 := by
  classical
  let I := Finset.Icc p q
  have he : (I \ C).image (fun x => t - x) = C ∩ Finset.Icc (t - q) (t - p) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxI, hxC⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxp, hxq⟩ := Finset.mem_Icc.mp hxI
      have hyC : t - x ∈ C := by
        by_contra hyC
        exact hxC ((hr x hxp hxq).mpr hyC)
      exact Finset.mem_inter.mpr ⟨hyC, Finset.mem_Icc.mpr (by omega)⟩
    · intro hy
      obtain ⟨hyC, hyI⟩ := Finset.mem_inter.mp hy
      obtain ⟨hyp, hyq⟩ := Finset.mem_Icc.mp hyI
      have hxp : p  ≤  t - y := by omega
      have hxq : t - y  ≤  q := by omega
      have hxy : t - (t - y) = y := by omega
      refine Finset.mem_image.mpr ⟨t - y, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hxp, hxq⟩, ?_⟩, hxy⟩
      intro hxC
      exact ((hr (t - y) hxp hxq).mp hxC) (hxy.symm ▸ hyC)
  have hinj : Set.InjOn (fun x => t - x) (↑(I \ C) : Set ℕ) := by
    intro x hx y hy he
    have hxi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    have hyi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hy).1
    change t - x = t - y at he
    omega
  have hc := Finset.card_image_of_injOn hinj
  rw [he] at hc
  have hd := Finset.card_sdiff_add_card_inter I C
  rw [Finset.inter_comm I C] at hd
  have hI : I.card = q - p + 1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  change (I \ C).card + (C ∩ Finset.Icc p q).card = I.card at hd
  omega

def missing_spacing (C : Finset ℕ) (N b d : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  N)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C) :
    2 * b + 2  ≤  d := by
  have hi := prefix_missing C N b h0 hdense hb (by omega) hbmiss
  have hj := prefix_missing C N d h0 hdense (by omega) hdN hdmiss
  by_contra hn
  have hdb : d  ≤  2 * b := by omega
  have hc := complementary_interval_count C 0 (d - b - 1) d (by omega) (by omega) (by
    intro x hx0 hxb
    apply hj.2.2.2.2 x (by omega)
    omega)
  have hleft : d - (d - b - 1) = b + 1 := by omega
  rw [hleft, Nat.sub_zero] at hc
  have hsplit := prefix_split C b d (by omega)
  have hp := hdense (d - b - 1) (by omega)
  omega

def high_reflection (C : Finset ℕ) (n b u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbn : b < n - 1) (hu : 1  ≤  u) (hub : u  ≤  b)
    (hbmiss : b ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C) :
    (C ∩ Finset.Icc (b + 1) (2 * n - 2 + u - (b + 1))).card = n - b - 1 + u / 2 ∧
    (∀ x, b + 1  ≤  x → x  ≤  2 * n - 2 + u - (b + 1) →
      (x ∈ C ∨ 2 * n - 2 + u - x ∈ C) ∧
      (x ∈ C ∧ 2 * n - 2 + u - x ∈ C ↔ 2 * x = 2 * n - 2 + u)) := by
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hd := hdense (2 * n - 2 + u - (b + 1)) (by omega)
  have hc := prefix_split C b (2 * n - 2 + u - (b + 1)) (by omega)
  have hr := interval_reflection C (b + 1) (2 * n - 2 + u) (by omega) htmiss (by
    rw [Nat.card_Icc]
    omega)
  refine ⟨?_, hr.1⟩
  have he := hr.2
  omega

def reflection_step (C : Finset ℕ) (p t e x : ℕ)
    (hx : p  ≤  x) (hxt : x  ≤  t - p) (hne : 2 * x  ≠  t) (hne' : 2 * x + e  ≠  t)
    (hr : ∀ y, p  ≤  y → y  ≤  t - p →
      (y ∈ C ∨ t - y ∈ C) ∧ (y ∈ C ∧ t - y ∈ C ↔ 2 * y = t))
    (hr' : ∀ y, p  ≤  y → y  ≤  t + e - p →
      (y ∈ C ∨ t + e - y ∈ C) ∧ (y ∈ C ∧ t + e - y ∈ C ↔ 2 * y = t + e)) :
    x ∈ C ↔ x + e ∈ C := by
  have ht : p  ≤  t := by omega
  have hxle : x  ≤  t := by omega
  have h1 := hr x hx hxt
  have h2 := hr' (t - x) (by omega) (by omega)
  have he : t + e - (t - x) = x + e := by omega
  rw [he] at h2
  constructor
  · intro hxC
    have hyC : t - x ∉ C := fun hyC => hne (h1.2.mp ⟨hxC, hyC⟩)
    exact h2.1.resolve_left hyC
  · intro hxC
    have hyC : t - x ∉ C := by
      intro hyC
      have hh := h2.2.mp ⟨hyC, hxC⟩
      omega
    exact h1.1.resolve_right hyC

def parity_interval (C : Finset ℕ) (p r : ℕ) (hp : p ∈ C) (hp1 : p + 1 ∉ C)
    (hstep : ∀ x, p  ≤  x → x + 2  ≤  r → (x ∈ C ↔ x + 2 ∈ C)) :
    ∀ x, p  ≤  x → x  ≤  r → (x ∈ C ↔ x % 2 = p % 2) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxp hxr
    by_cases hx : x = p
    · subst x
      simp only [hp]
    by_cases hx1 : x = p + 1
    · subst x
      simp only [hp1, false_iff]
      omega
    have hx2 : p  ≤  x - 2 := by omega
    have hle : x - 2 + 2 = x := by omega
    have hs := hstep (x - 2) hx2 (by omega)
    rw [hle] at hs
    rw [← hs, ih (x - 2) (by omega) hx2 (by omega)]
    omega

def no_distance_two (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 2  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht2miss : 2 * n - 2 + u + 2 ∉ restrictedSumset C) : False := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 2) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [Nat.add_assoc] using ht2miss)
  change (C ∩ Finset.Icc p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ Finset.Icc p (t + 2 - p)).card = n - b - 1 + (u + 2) / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t + 2 - p →
      (x ∈ C ∨ t + 2 - x ∈ C) ∧ (x ∈ C ∧ t + 2 - x ∈ C ↔ 2 * x = t + 2)) at hr2
  have hw : t + 2 - p ∉ C := by
    intro hw
    have hh := add_mem_restrictedSumset hpC hw (by change p  ≠  t + 2 - p; omega)
    have he : b + 1 + (t + 2 - p) = t + 2 := by dsimp [p]; omega
    exact ht2miss (he ▸ hh)
  have hv : t + 1 - p ∈ C := by
    by_contra hv
    have he : C ∩ Finset.Icc p (t + 2 - p) = C ∩ Finset.Icc p (t - p) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hn1 : x  ≠  t + 1 - p := fun he => hv (he ▸ hxC)
        have hn2 : x  ≠  t + 2 - p := fun he => hw (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have hp1 : p + 1 ∉ C := by
    intro hp1
    have hh := add_mem_restrictedSumset hp1 hv (by omega : p + 1  ≠  t + 1 - p)
    have he : p + 1 + (t + 1 - p) = t + 2 := by omega
    exact ht2miss (he ▸ hh)
  have hmid : d / 2 ∈ C := hdi.2.2.1
  have hpMid : p  ≤  d / 2 := by dsimp [p]; omega
  have hMidSmall : d / 2  ≤  n - 1 := by omega
  have hnotEqual : d / 2  ≠  p := by
    intro he
    have hbne : b  ≠  d / 2 := by dsimp [p] at he; omega
    have hbr := hdi.2.2.2.2 b (by omega) hbne
    have hh : d - b ∈ C := by
      by_contra hh
      exact hbi.2.1 (hbr.mpr hh)
    have hsum : d - b = p + 1 := by dsimp [p] at *; omega
    exact hp1 (hsum ▸ hh)
  by_cases htodd : t % 2 = 1
  · have hpar := parity_interval C p (t + 2 - p) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hmidpar := (hpar (d / 2) hpMid (by dsimp [p, t] at *; omega)).mp hmid
    have hleft : p  ≤  d / 2 - 2 := by omega
    have hright : d / 2 + 2  ≤  t + 2 - p := by dsimp [p, t] at *; omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)
  · have htEven : t % 2 = 0 := by omega
    have hpar := parity_interval C p (t / 2) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hrC : t / 2 ∈ C := ((hr1.2 (t / 2) (by omega) (by omega)).2.mpr (by omega)).1
    have hrpar := (hpar (t / 2) (by omega) (by omega)).mp hrC
    have hmidlt : d / 2 < t / 2 := by dsimp [t] at *; omega
    have hmidpar := (hpar (d / 2) hpMid (by omega)).mp hmid
    have hleft : p  ≤  d / 2 - 2 := by omega
    have hright : d / 2 + 2  ≤  t / 2 := by omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)

def interval_restricted_mem (C : Finset ℕ) (p r z : ℕ)
    (hC : ∀ x, p  ≤  x → x  ≤  r → x ∈ C)
    (hzlo : 2 * p + 1  ≤  z) (hzhi : z  ≤  2 * r - 1) : z ∈ restrictedSumset C := by
  by_cases hz : z  ≤  p + r
  · have hp := hC p (by omega) (by omega)
    have hzp := hC (z - p) (by omega) (by omega)
    have hh := add_mem_restrictedSumset hp hzp (by omega)
    have he : p + (z - p) = z := by omega
    exact he ▸ hh
  · have hzC := hC (z - r) (by omega) (by omega)
    have hr := hC r (by omega) (by omega)
    have hh := add_mem_restrictedSumset hzC hr (by omega)
    have he : z - r + r = z := by omega
    exact he ▸ hh

def adjacent_structure (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    u % 2 = 0 ∧ d = 2 * b + 2 ∧ 2 * n - 2 + u = 3 * b + 2 ∧
      (∀ x  ≤  b / 2, x ∈ C) ∧
      (∀ x, b + 1  ≤  x → x  ≤  3 * (b / 2) + 1 → x ∈ C) := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 1) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [Nat.add_assoc] using ht1miss)
  change (C ∩ Finset.Icc p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ Finset.Icc p (t + 1 - p)).card = n - b - 1 + (u + 1) / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t + 1 - p →
      (x ∈ C ∨ t + 1 - x ∈ C) ∧ (x ∈ C ∧ t + 1 - x ∈ C ↔ 2 * x = t + 1)) at hr2
  have hE : t + 1 - p ∉ C := by
    intro hE
    have hh := add_mem_restrictedSumset hpC hE (by change p  ≠  t + 1 - p; omega)
    have he : b + 1 + (t + 1 - p) = t + 1 := by dsimp [p]; omega
    exact ht1miss (he ▸ hh)
  have huEven : u % 2 = 0 := by
    have he : C ∩ Finset.Icc p (t + 1 - p) = C ∩ Finset.Icc p (t - p) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hne : x  ≠  t + 1 - p := fun he => hE (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have htEven : t % 2 = 0 := by dsimp [t]; omega
  let r := t / 2
  have htr : t = 2 * r := by dsimp [r]; omega
  have hpr : p < r := by omega
  have hpres : ∀ x, p  ≤  x → x  ≤  r → x ∈ C := by
    intro x hxp
    induction x, hxp using Nat.le_induction with
    | base => exact fun _ => hpC
    | succ x hxp ih =>
      intro hxr
      have hxC := ih (by omega)
      have hs := reflection_step C p t 1 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2
      exact hs.mp hxC
  have habs : ∀ x, r + 1  ≤  x → x  ≤  t + 1 - p → x ∉ C := by
    intro x hxr hxt hxC
    have hyC := hpres (t + 1 - x) (by omega) (by omega)
    have hh := (hr2.2 x (by omega) hxt).2.mp ⟨hxC, hyC⟩
    omega
  have hdEq : d = 2 * p := by
    by_contra hn
    have hh := interval_restricted_mem C p r d hpres (by dsimp [p] at *; omega)
      (by dsimp [t] at *; omega)
    exact hdmiss hh
  have hrd : r < d := by
    by_contra hn
    have hdC := hpres d (by omega) (by omega)
    exact hdi.2.1 hdC
  have hEd : t + 1 - p  ≤  d := by
    by_cases hd : d < 2 * n - 2
    · have hd1 := missing_successor C (2 * n - 2) d hdense hd (by omega)
      by_contra hn
      exact habs (d + 1) (by omega) (by omega) hd1
    · dsimp [t, p] at *
      omega
  let q := d - (t + 1 - p)
  have hqeq : q + (t + 1 - p) = d := by dsimp [q]; omega
  have hqbound : q  ≤  d - r - 1 ∧ d - r - 1  ≤  b := by dsimp [p] at *; omega
  have hlowPresent : ∀ x, q  ≤  x → x  ≤  d - r - 1 → x ∈ C := by
    intro x hxq hxr
    have hyAbs := habs (d - x) (by omega) (by omega)
    exact (hdi.2.2.2.2 x (by omega) (by omega)).mpr hyAbs
  have hlowAbsent : ∀ x, d - r  ≤  x → x  ≤  b → x ∉ C := by
    intro x hxlo hxhi hxC
    have hyC := hpres (d - x) (by dsimp [p] at *; omega) (by omega)
    have hh := add_mem_restrictedSumset hxC hyC (by dsimp [p] at *; omega)
    have he : x + (d - x) = d := by omega
    exact hdmiss (he ▸ hh)
  have hq0 : q = 0 := by
    by_contra hnq
    have hqpos : 0 < q := by omega
    have he : C ∩ Finset.Icc 0 b = (C ∩ Finset.Icc 0 (q - 1)) ∪ Finset.Icc q (d - r - 1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hx0, hxb⟩
        by_cases hxq : x < q
        · exact Or.inl ⟨hxC, hx0, by omega⟩
        · have hx : x < d - r := by
            by_contra hn
            exact hlowAbsent x (by omega) hxb hxC
          exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨hxC, hx0, hxq⟩ | ⟨hxq, hxr⟩)
        · exact ⟨hxC, hx0, by omega⟩
        · exact ⟨hlowPresent x hxq hxr, by omega, by omega⟩
    have hdisj : Disjoint (C ∩ Finset.Icc 0 (q - 1)) (Finset.Icc q (d - r - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      have hyI := Finset.mem_Icc.mp hy
      omega
    have hc := congrArg Finset.card he
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hc
    have hpref := hdense (q - 1) (by omega)
    have hcLow := hbi.2.2.2.1
    have hbEven := hbi.1
    clear * - hc hpref hcLow hbEven hqeq hqbound htr hdEq hrd hEd hpt hpr hqpos
    dsimp only [p] at *
    omega
  have htEq : t = 3 * b + 2 := by dsimp [p] at *; omega
  have hrEq : r = 3 * (b / 2) + 1 := by omega
  refine ⟨huEven, by dsimp [p] at hdEq; omega, htEq, ?_, ?_⟩
  · intro x hx
    exact hlowPresent x (by omega) (by dsimp [p] at *; omega)
  · intro x hx hy
    exact hpres x hx (by omega)

def no_adjacent (C : Finset ℕ) (n a b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hamiss : a ∉ restrictedSumset C) (hbmiss : b ∉ restrictedSumset C)
    (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
  have hs := adjacent_structure C n b d u hn h0 hdense (by omega) hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense (by omega) (by omega) hbmiss
  exact hamiss (interval_restricted_mem C 0 (b / 2) a (fun x _ hx => hs.2.2.2.1 x hx)
    (by omega) (by omega))

def spaced_card (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 1  ≤  x ∧ x  ≤  b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 3  ≤  y) :
    B.card  ≤  (b + 2) / 3 := by
  have hi : Set.InjOn (fun x => (x - 1) / 3) (B : Set ℕ) := by
    intro x hx y hy he
    have hxb := hb x hx
    have hyb := hb y hy
    change (x - 1) / 3 = (y - 1) / 3 at he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hh := hs x hx y hy hlt
      omega
    · have hh := hs y hy x hx hgt
      omega
  have hc := Finset.card_le_card_of_injOn (fun x => (x - 1) / 3)
    (t := Finset.range ((b + 2) / 3)) (by
      intro x hx
      have hxb := hb x hx
      apply Finset.mem_range.mpr
      change (x - 1) / 3 < (b + 2) / 3
      omega) hi
  simpa only [Finset.card_range] using hc

def count_three_regions (C : Finset ℕ) (n b l : ℕ) (hc : C.card = n)
    (hl : l ∉ C) (hNl : 2 * n  ≤  l) (hb : b % 2 = 0)
    (hprefix : (C ∩ Finset.Icc 0 b).card = b / 2 + 1)
    (hhigh : (2 * b) / 3  ≤  ((Finset.Icc 1 b).filter
      (fun u => 2 * n - 2 + u ∈ restrictedSumset C)).card) :
    3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card +
      (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card + 3 := by
  let N := 2 * n - 2
  let S := restrictedSumset C
  let L := S ∩ Finset.Icc 1 N
  let D := (Finset.Icc 1 b).filter (fun u => N + u ∈ S)
  let H := D.image (fun u => N + u)
  let T := (C \ Finset.Icc 0 b).image (fun x => l + x)
  have hLow (x : ℕ) (hx : x ∈ L) : x ∈ S ∧ 1  ≤  x ∧ x  ≤  N := by
    obtain ⟨hxS, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxS, Finset.mem_Icc.mp hxI⟩
  have hHigh (x : ℕ) (hx : x ∈ H) : x ∈ S ∧ N < x ∧ x  ≤  N + b := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
    have hi := Finset.mem_Icc.mp huI
    exact ⟨huS, by omega, by omega⟩
  have hTop (x : ℕ) (hx : x ∈ T) : N + b < x ∧ x ∈ restrictedSumset (insert l C) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haC, haI⟩ := Finset.mem_sdiff.mp ha
    have hba : b < a := by
      by_contra hn
      exact haI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨by dsimp [N]; omega, ?_⟩
    exact add_mem_restrictedSumset (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem haC) (fun he => hl (he ▸ haC))
  have hLH : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hi := hLow x hx
    have hj := hHigh x hy
    omega
  have hLT : Disjoint (L ∪ H) T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have ht := hTop x hy
    rcases Finset.mem_union.mp hx with hxL | hxH
    · have hi := hLow x hxL
      omega
    · have hi := hHigh x hxH
      omega
  have hsub : L ∪ H ∪ T ⊆ restrictedSumset (insert l C) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxLH | hxT
    · rcases Finset.mem_union.mp hxLH with hxL | hxH
      · exact restricted_mono (Finset.subset_insert _ _) (hLow x hxL).1
      · exact restricted_mono (Finset.subset_insert _ _) (hHigh x hxH).1
    · exact (hTop x hxT).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hLT, Finset.card_union_of_disjoint hLH] at hcard
  have hHc : H.card = D.card := Finset.card_image_of_injective _ (add_right_injective N)
  have hTc : T.card + (C ∩ Finset.Icc 0 b).card = n := by
    rw [Finset.card_image_of_injective _ (add_right_injective l)]
    simpa only [hc] using Finset.card_sdiff_add_card_inter C (Finset.Icc 0 b)
  have hLc := Finset.card_sdiff_add_card_inter (Finset.Icc 1 N) S
  rw [Nat.card_Icc, Finset.inter_comm (Finset.Icc 1 N) S] at hLc
  change (Finset.Icc 1 N \ S).card + L.card = N + 1 - 1 at hLc
  change (2 * b) / 3  ≤  D.card at hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + (Finset.Icc 1 N \ S).card + 3
  have hn : 1  ≤  n := by omega
  clear * - hcard hHc hTc hLc hhigh hb hprefix hn
  dsimp only [N] at *
  omega

def doubling_card_bound (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 2  ≤  x ∧ x  ≤  b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → 2 * x + 2  ≤  y) :
    2 ^ (B.card + 1)  ≤  b + 2 := by
  have main : ∀ c : ℕ, ∀ D : Finset ℕ, D.card = c → ∀ z : ℕ,
      (∀ x ∈ D, 2  ≤  x ∧ x  ≤  z) →
      (∀ x ∈ D, ∀ y ∈ D, x < y → 2 * x + 2  ≤  y) → 2 ^ (c + 1)  ≤  z + 2 := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro D hc z hz hspace
      by_cases hD : D.Nonempty
      · let m := D.max' hD
        have hm : m ∈ D := D.max'_mem hD
        have hmz := hz m hm
        have hec := Finset.card_erase_of_mem hm
        have hcpos : 0 < c := by simpa only [hc] using Finset.card_pos.mpr hD
        have hrec := ih (D.erase m).card (by omega) (D.erase m) rfl ((m - 2) / 2) (by
          intro x hx
          have hxD := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hstep := hspace x hxD m hm (by omega)
          exact ⟨(hz x hxD).1, by omega⟩) (by
          intro x hx y hy hxy
          exact hspace x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        by_cases hc1 : c = 1
        · rw [hc1]
          norm_num
          omega
        · have hpow : 2 ^ (c + 1) = 2 * 2 ^ ((D.erase m).card + 1) := by
            have he : c = (D.erase m).card + 1 := by omega
            rw [he, pow_succ]
            omega
          rw [hpow]
          have hEpos : 0 < (D.erase m).card := by omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hEpos
          have hxD := Finset.mem_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hxne := Finset.ne_of_mem_erase hx
          have hstep := hspace x hxD m hm (by omega)
          omega
      · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        have hc0 : c = 0 := by simpa only [hDe, Finset.card_empty] using hc.symm
        rw [hc0]
        norm_num
  exact main B.card B rfl b hb hs

def reflected_prefix (C : Finset ℕ) (b : ℕ) (hb : 4  ≤  b) (hbe : b % 2 = 0)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hm : b / 2 ∈ C)
    (hr : ∀ x  ≤  b, x  ≠  b / 2 → (x ∈ C ↔ b - x ∉ C)) :
    C ∩ Finset.Icc 0 b = {0, 1, b / 2} ∪ (C ∩ Finset.Icc 2 (b / 2 - 1)) ∪
      ((Finset.Icc 2 (b / 2 - 1) \ (C ∩ Finset.Icc 2 (b / 2 - 1))).image (fun x => b - x)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    have hxb := (Finset.mem_Icc.mp hxI).2
    by_cases hx0 : x = 0
    · subst x
      simp
    by_cases hx1 : x = 1
    · subst x
      simp
    by_cases hxm : x = b / 2
    · subst x
      simp
    by_cases hxlo : x < b / 2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩
    · apply Finset.mem_union_right
      have hyNot := (hr x hxb hxm).mp hxC
      have hxNotb : x  ≠  b := by
        intro he
        have hy0 : b - x = 0 := by omega
        exact hyNot (hy0.symm ▸ h0)
      have hxNotb1 : x  ≠  b - 1 := by
        intro he
        have hy1 : b - x = 1 := by omega
        exact hyNot (hy1.symm ▸ h1)
      refine Finset.mem_image.mpr ⟨b - x, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by omega), ?_⟩, by omega⟩
      exact fun hh => hyNot (Finset.mem_inter.mp hh).1
  · intro hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_union.mp hxL with hxF | hxC
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h0, Finset.mem_Icc.mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_Icc.mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨hm, Finset.mem_Icc.mpr (by omega)⟩
      · obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hxC
        have hi := Finset.mem_Icc.mp hxI
        exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨hyI, hyN⟩ := Finset.mem_sdiff.mp hy
      have hyb := Finset.mem_Icc.mp hyI
      have hyNot : y ∉ C := fun hyC => hyN (Finset.mem_inter.mpr ⟨hyC, hyI⟩)
      have hxC : b - y ∈ C := by
        by_contra hxN
        exact hyNot ((hr y (by omega) (by omega)).mpr hxN)
      exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩

def restricted_prefix (C : Finset ℕ) (b s : ℕ) (hs : s  ≤  b) :
    s ∈ restrictedSumset (C ∩ Finset.Icc 0 b) ↔ s ∈ restrictedSumset C := by
  constructor
  · intro h
    exact restricted_mono Finset.inter_subset_left h
  · intro h
    obtain ⟨x, hx, y, hy, hn, he⟩ := mem_restricted.mp h
    exact mem_restricted.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩,
      y, Finset.mem_inter.mpr ⟨hy, Finset.mem_Icc.mpr (by omega)⟩, hn, he⟩

def prefix_holes (C : Finset ℕ) (b : ℕ) :
    Finset.Icc 1 b \ restrictedSumset (C ∩ Finset.Icc 0 b) =
      Finset.Icc 1 b \ restrictedSumset C := by
  ext s
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (Finset.mem_Icc.mp hsI).2).mpr h)⟩
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (Finset.mem_Icc.mp hsI).2).mp h)⟩

def power_linear (h : ℕ) (hh : 5  ≤  h) : 6 * h + 2  ≤  2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ]
    omega

def prefix_prefix (C : Finset ℕ) (b t : ℕ) (ht : t  ≤  b) :
    (C ∩ Finset.Icc 0 b) ∩ Finset.Icc 0 t = C ∩ Finset.Icc 0 t := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx, h0, hb⟩, ht⟩
    exact ⟨hx, ht⟩
  · rintro ⟨hx, h0, hxt⟩
    exact ⟨⟨hx, h0, by omega⟩, h0, hxt⟩

def outside_partition_count (C : Finset ℕ) (N l : ℕ) (hl : l ∉ C) (hNl : N < l) :
    (restrictedSumset (insert l C)).card + (Finset.Icc 1 N \ restrictedSumset C).card =
      N + C.card + ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  let S := restrictedSumset C
  let T := C.image (fun x => l + x)
  let L := S ∩ Finset.Icc 1 N
  let H := (S \ T).filter (fun s => N < s)
  have he : S \ T = L ∪ H := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsS, hsT⟩ := Finset.mem_sdiff.mp hs
      by_cases hsn : N < s
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsS, hsT⟩, hsn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hsS, Finset.mem_Icc.mpr ⟨restricted_pos hsS, by omega⟩⟩)
    · intro hs
      rcases Finset.mem_union.mp hs with hsL | hsH
      · obtain ⟨hsS, hsI⟩ := Finset.mem_inter.mp hsL
        have hb := Finset.mem_Icc.mp hsI
        refine Finset.mem_sdiff.mpr ⟨hsS, ?_⟩
        intro hsT
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
        omega
      · exact (Finset.mem_filter.mp hsH).1
  have hd : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hb := Finset.mem_Icc.mp (Finset.mem_inter.mp hs).2
    have htN := (Finset.mem_filter.mp ht).2
    omega
  have hc := Finset.card_sdiff_add_card_inter S T
  have hu := Finset.card_union_add_card_inter S T
  have htc : T.card = C.card := Finset.card_image_of_injective _ (add_right_injective l)
  have hpc := Finset.card_sdiff_add_card_inter (Finset.Icc 1 N) S
  rw [Nat.card_Icc, Finset.inter_comm (Finset.Icc 1 N) S] at hpc
  have hec : (S \ T).card = L.card + H.card := by rw [he, Finset.card_union_of_disjoint hd]
  rw [restricted_insert C l hl]
  change (S ∪ T).card + (Finset.Icc 1 N \ S).card = N + C.card + H.card
  change (Finset.Icc 1 N \ S).card + L.card = N + 1 - 1 at hpc
  omega

def density_support (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card) :
    ∀ x ∈ C, x  ≤  2 * n - 3 := by
  have hp := hdense (2 * n - 3) (by omega)
  have he : C ∩ Finset.Icc 0 (2 * n - 3) = C :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  intro x hx
  have hxI := (Finset.mem_inter.mp (he.symm ▸ hx)).2
  exact (Finset.mem_Icc.mp hxI).2

def one_mem_of_density (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card) : 1 ∈ C := by
  exact missing_successor C (2 * n - 2) 0 hdense (by omega) (by simp [h0])

def prefix_membership (C P : Finset ℕ) (b : ℕ) (hp : C ∩ Finset.Icc 0 b = P)
    (x : ℕ) (hx : x  ≤  b) : x ∈ C ↔ x ∈ P := by
  rw [← hp]
  simp only [Finset.mem_inter, Finset.mem_Icc, Nat.zero_le, hx, and_self, and_true]

def offset_translate_iff (C P : Finset ℕ) (b delta u : ℕ)
    (hp : C ∩ Finset.Icc 0 b = P) (hu : u  ≤  b + delta) :
    u ∈ C.image (fun x => delta + x) ↔ delta  ≤  u ∧ u - delta ∈ P := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hxu : x  ≤  b := by omega
    have hxp := (prefix_membership C P b hp x hxu).mp hx
    have hxEq : u - delta = x := by omega
    exact ⟨by omega, hxEq.symm ▸ hxp⟩
  · rintro ⟨hd, hxP⟩
    have hxC := (prefix_membership C P b hp (u - delta) (by omega)).mpr hxP
    exact Finset.mem_image.mpr ⟨u - delta, hxC, by omega⟩

def offset_outside_card (C D : Finset ℕ) (N l delta : ℕ) (hl : l = N + delta)
    (hD : ∀ u ∈ D, 0 < u ∧ N + u ∈ restrictedSumset C) :
    (D \ C.image (fun x => delta + x)).card  ≤ 
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  apply Finset.card_le_card_of_injOn (fun u => N + u)
  · intro u hu
    dsimp only
    obtain ⟨huD, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := hD u huD
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi.2, ?_⟩, by omega⟩
    intro hsT
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
    exact huT (Finset.mem_image.mpr ⟨x, hx, by omega⟩)
  · intro x hx y hy he
    change N + x = N + y at he
    omega

def odd_high_reflection (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ x ∈ C, x  ≤  2 * n - 3)
    (hmiss : 2 * n - 1 ∉ restrictedSumset C) :
    ∀ x  ≤  2 * n - 1, (x ∈ C ↔ 2 * n - 1 - x ∉ C) := by
  have he : C ∩ Finset.Icc 0 (2 * n - 1) = C := by
    apply Finset.inter_eq_left.mpr
    intro x hx
    have hb := hbound x hx
    exact Finset.mem_Icc.mpr (by omega)
  have hr := interval_reflection C 0 (2 * n - 1) (by omega) hmiss (by
    rw [Nat.sub_zero, he, hc, Nat.card_Icc]
    omega)
  simp only [Nat.sub_zero] at hr
  intro x hx
  have hh := hr.1 x (by omega) hx
  constructor
  · intro hxC hyC
    have hd := hh.2.mp ⟨hxC, hyC⟩
    omega
  · intro hyC
    exact hh.1.resolve_right hyC

def high_descent (C : Finset ℕ) (n t x : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t  ≤  x + 1) (hhi : x  ≤  2 * n - 3)
    (hne : 2 * x  ≠  2 * n - 2 + t) : x + 1 - t ∈ C := by
  have hy : 2 * n - 2 + t - x ∉ C := by
    intro hy
    have hh := add_mem_restrictedSumset hx hy (by omega)
    have he : x + (2 * n - 2 + t - x) = 2 * n - 2 + t := by omega
    exact hmiss (he ▸ hh)
  have hr := odd_high_reflection C n hn hc hbound hfirst (x + 1 - t) (by omega)
  apply hr.mpr
  have he : 2 * n - 1 - (x + 1 - t) = 2 * n - 2 + t - x := by omega
  rwa [he]

def outside_offset_mem (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hs : N + u ∈ restrictedSumset C)
    (hout : u ∉ C.image (fun x => delta + x)) :
    N + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs, ?_⟩, by omega⟩
  intro ht
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
  exact hout (Finset.mem_image.mpr ⟨x, hx, by omega⟩)

def missing_if_no_outside (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hout : u ∉ C.image (fun x => delta + x))
    (hzero : ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card = 0) :
    N + u ∉ restrictedSumset C := by
  intro hs
  have hh := Finset.card_pos.mpr ⟨N + u, outside_offset_mem C N l delta u hl hu hs hout⟩
  omega

def after_missing_next (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : b % 2 = 0) (hbN : b + 3  ≤  N)
    (hc : (C ∩ Finset.Icc 0 b).card = b / 2 + 1) : b + 2 ∈ C ∨ b + 3 ∈ C := by
  by_contra hh
  have hnot2 : b + 2 ∉ C := fun h => hh (Or.inl h)
  have hnot3 : b + 3 ∉ C := fun h => hh (Or.inr h)
  have hsub : C ∩ Finset.Icc (b + 1) (b + 3) ⊆ {b + 1} := by
    intro x hx
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    have hi := Finset.mem_Icc.mp hxI
    have hn2 : x  ≠  b + 2 := fun he => hnot2 (he ▸ hxC)
    have hn3 : x  ≠  b + 3 := fun he => hnot3 (he ▸ hxC)
    exact Finset.mem_singleton.mpr (by omega)
  have hupper : (C ∩ Finset.Icc (b + 1) (b + 3)).card  ≤  1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hsplit := prefix_split C b (b + 3) (by omega)
  have hd := hdense (b + 3) hbN
  omega

def spacing_trace (Q E T : Finset ℕ) (k : ℕ) (R : Finset ℕ → Prop)
    (hT : T ⊆ Q) (hE : E.card  ≤  k)
    (hs : ∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3  ≤  y)
    (htest : ∀ F ∈ T.powerset, F.card  ≤  k →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3  ≤  y) → F.card = k ∧ R F) : R E := by
  classical
  let F := E ∩ T
  have hsub : F ⊆ E := Finset.inter_subset_left
  have hcard : F.card  ≤  k := (Finset.card_le_card hsub).trans hE
  have hf := htest F (Finset.mem_powerset.mpr Finset.inter_subset_right) hcard (by
    intro x hx y hy hxy
    have hmem (z : ℕ) (hz : z ∈ T \ F) : z ∈ Q \ E := by
      obtain ⟨hzT, hzF⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hT hzT, fun hzE => hzF (Finset.mem_inter.mpr ⟨hzE, hzT⟩)⟩
    exact hs x (hmem x hx) y (hmem y hy) hxy)
  have heq : F = E := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact heq ▸ hf.2


def prefixList (b : ℕ) (y : List ℕ) : List ℕ :=
  [0, 1, b / 2] ++ y ++
    ((List.range' 2 (b / 2 - 2)).filter (fun x => !y.contains x)).map (fun x => b - x)

def sumContains (p : List ℕ) (z : ℕ) : Bool :=
  p.any (fun x => p.any (fun y => decide (x ≠ y ∧ x + y = z)))

def prefixValid (b h : ℕ) (p : List ℕ) : Bool :=
  (List.range (b + 1)).all (fun t =>
    decide (t + 2 ≤ 2 * (p.dedup.filter (fun x => decide (x ≤ t))).length)) &&
  (if h = 0 then (List.range 8).all (fun x => decide (p.contains x = ([0,1,3,5,6,7] : List ℕ).contains x)) else if h = 2 then p.contains 2 else
    p.contains 2 || (p.contains 3 && p.contains 4 && p.contains 5)) &&
  decide (((List.range' 1 b).filter (fun z => !sumContains p z)).length = (if h = 0 then 2 else h - 1))

def prefixList_finset (b : ℕ) (hb : 4 ≤ b) (y : List ℕ) :
    (prefixList b y).toFinset = {0, 1, b / 2} ∪ y.toFinset ∪
      ((Finset.Icc 2 (b / 2 - 1) \ y.toFinset).image (fun x => b - x)) := by
  have hr : (List.range' 2 (b / 2 - 2)).toFinset = Finset.Icc 2 (b / 2 - 1) := by
    ext x
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  have hm (x : ℕ) : x ∈ List.range' 2 (b / 2 - 2) ↔ x ∈ Finset.Icc 2 (b / 2 - 1) := by
    rw [← hr, List.mem_toFinset]
  ext x
  simp [prefixList, hm]

def sumContains_iff (p : List ℕ) (z : ℕ) :
    sumContains p z = true ↔ z ∈ restrictedSumset p.toFinset := by
  simp [sumContains, mem_restricted, List.any_eq_true] <;> aesop

def prefixValid_iff (b h : ℕ) (p : List ℕ) :
    prefixValid b h p = true ↔
      (∀ t ∈ Finset.range (b + 1), t + 2 ≤ 2 * (p.toFinset ∩ Finset.Icc 0 t).card) ∧
      (if h = 0 then p.toFinset ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} else if h = 2 then 2 ∈ p.toFinset else
        2 ∈ p.toFinset ∨ (3 ∈ p.toFinset ∧ 4 ∈ p.toFinset ∧ 5 ∈ p.toFinset)) ∧
      (Finset.Icc 1 b \ restrictedSumset p.toFinset).card = (if h = 0 then 2 else h - 1) := by
  have hcount (t : ℕ) : (p.dedup.filter (fun x => decide (x ≤ t))).length =
      (p.toFinset ∩ Finset.Icc 0 t).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_dedup p).filter _)]
    congr 1
    ext x
    simp
  have hholes : ((List.range' 1 b).filter (fun z => !sumContains p z)).length =
      (Finset.Icc 1 b \ restrictedSumset p.toFinset).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range' (s := 1) (n := b)).filter _)]
    congr 1
    ext x
    have hn : sumContains p x = false ↔ x ∉ restrictedSumset p.toFinset := by
      rw [← sumContains_iff]
      cases sumContains p x <;> simp
    simp [List.mem_range'_1, hn]
    omega
  have hexc : ((List.range 8).all (fun x => decide (p.contains x =
      ([0,1,3,5,6,7] : List ℕ).contains x))) = true ↔
      p.toFinset ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hh
      ext x
      by_cases hx : x < 8
      · have he := hh x hx
        have hb : p.contains x = true ↔ ([0,1,3,5,6,7] : List ℕ).contains x = true := by rw [he]
        simpa [show x ≤ 7 by omega] using hb
      · have hx7 : ¬ x ≤ 7 := by omega
        simp [hx7]
        omega
    · intro hh x hx
      have he := Finset.ext_iff.mp hh x
      have hb : p.contains x = true ↔ ([0,1,3,5,6,7] : List ℕ).contains x = true := by
        simpa [show x ≤ 7 by omega] using he
      cases hp : p.contains x <;> cases hq : ([0,1,3,5,6,7] : List ℕ).contains x <;> simp_all
  simp only [prefixValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, hcount, hholes, Finset.mem_range]
  by_cases hz : h = 0
  · simp only [hz, ite_true, hexc, and_assoc]
  · by_cases hh : h = 2 <;> simp [hz, hh, and_assoc]

def prefix_cover_from_list (b h : ℕ) (hb : 4 ≤ b)
    (base domain : List ℕ) (allowed : List (List ℕ))
    (hc : domain.sublists.all (fun y =>
      !prefixValid b h (prefixList b (base ++ y)) ||
        allowed.any (fun a => decide (base ++ y = a))) = true)
    (Z : Finset ℕ) (hZ : Z ⊆ domain.toFinset)
    (hv : let Y := base.toFinset ∪ Z
      let P := ({0, 1, b / 2} : Finset ℕ) ∪ Y ∪
        ((Finset.Icc 2 (b / 2 - 1) \ Y).image (fun x => b - x))
      (∀ t ∈ Finset.range (b + 1), t + 2 ≤ 2 * (P ∩ Finset.Icc 0 t).card) ∧
        (if h = 0 then P ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} else if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧
        (Finset.Icc 1 b \ restrictedSumset P).card = (if h = 0 then 2 else h - 1)) :
    base.toFinset ∪ Z ∈ allowed.map List.toFinset := by
  classical
  let y := domain.filter (fun x => decide (x ∈ Z))
  have hy : y ∈ domain.sublists := List.mem_sublists.mpr List.filter_sublist
  have he : y.toFinset = Z := by
    ext x
    simp only [y, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨List.mem_toFinset.mp (hZ hx), hx⟩⟩
  have hp : (prefixList b (base ++ y)).toFinset =
      {0, 1, b / 2} ∪ (base.toFinset ∪ Z) ∪
      ((Finset.Icc 2 (b / 2 - 1) \ (base.toFinset ∪ Z)).image (fun x => b - x)) := by
    rw [prefixList_finset b hb, List.toFinset_append, he]
  have hvb : prefixValid b h (prefixList b (base ++ y)) = true := by
    rw [prefixValid_iff, hp]
    exact hv
  have hc' := List.all_eq_true.mp hc y hy
  simp only [hvb, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨a, ha, heq⟩ := hc'
  apply List.mem_map.mpr
  refine ⟨a, ha, ?_⟩
  rw [← heq, List.toFinset_append, he]

def traceValid (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ)) : Bool :=
  t.all (fun x => decide (1 ≤ x ∧ x ≤ b) &&
    !(p.any (fun y => decide (delta + y = x)))) &&
  t.sublists.all (fun f =>
    if decide (f.dedup.length ≤ k) &&
      (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y)))
    then decide (f.dedup.length = k) && allowed.any (fun a => decide (f = a))
    else true)

def trace_from_list (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ))
    (hc : traceValid b delta k p t allowed = true) :
    t.toFinset ⊆ Finset.Icc 1 b \ p.toFinset.image (fun x => delta + x) ∧
    ∀ F ∈ t.toFinset.powerset, F.card ≤ k →
      (∀ x ∈ t.toFinset \ F, ∀ y ∈ t.toFinset \ F, x < y → x + 3 ≤ y) →
      F.card = k ∧ F ∈ allowed.map List.toFinset := by
  classical
  simp only [traceValid, Bool.and_eq_true] at hc
  obtain ⟨hcT, hcF⟩ := hc
  constructor
  · intro x hx
    have hh := List.all_eq_true.mp hcT x (List.mem_toFinset.mp hx)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, decide_eq_false_iff_not, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_image, List.mem_toFinset, not_exists,
      not_and] using hh
  · intro F hF hcard hspace
    let f := t.filter (fun x => decide (x ∈ F))
    have hf : f ∈ t.sublists := List.mem_sublists.mpr List.filter_sublist
    have he : f.toFinset = F := by
      ext x
      simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hx => hx.2, fun hx =>
        ⟨List.mem_toFinset.mp (Finset.mem_powerset.mp hF hx), hx⟩⟩
    have hrem (x : ℕ) : x ∈ t.filter (fun x => !f.contains x) ↔ x ∈ t.toFinset \ F := by
      rw [← he]
      simp
    have hsmall : decide (f.dedup.length ≤ k) = true := by
      simpa only [decide_eq_true_eq, ← List.card_toFinset, he] using hcard
    have hsp : (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y))) = true := by
      simpa only [List.all_eq_true, hrem, decide_eq_true_eq] using hspace
    have hh := List.all_eq_true.mp hcF f hf
    simp only [hsmall, hsp, true_and, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true] at hh
    constructor
    · simpa only [← List.card_toFinset, he] using hh.1
    · obtain ⟨a, ha, hfa⟩ := hh.2
      exact List.mem_map.mpr ⟨a, ha, by rw [← hfa, he]⟩



-- A row records a prefix choice, a spacing test set for each displacement
-- 2 through b+1, and the permitted exceptions at displacement 2.
abbrev PrefixRow := List ℕ × List (List ℕ) × List (List ℕ)

abbrev patternAnswer (h b : ℕ) (P E : Finset ℕ) : Prop :=
  if h = 0 then b = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11})
  else (h, b, P, E) ∈ ({(2, 4, {0, 1, 2}, ∅),
        (2, 6, {0, 1, 2, 3}, ∅),
        (2, 8, {0, 1, 2, 4, 5}, ∅),
        (3, 10, {0, 1, 2, 5, 6, 7}, {5}),
        (3, 10, {0, 1, 2, 5, 6, 7}, {6}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {8}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {9}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {5}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {6}),
        (3, 14, {0, 1, 2, 5, 7, 8, 10, 11}, {6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ))

def allPrefixes (b h : ℕ) (rows : List PrefixRow) : Bool :=
  (List.range' 2 (b / 2 - 2)).sublists.all (fun y =>
    !prefixValid b h (prefixList b y) ||
      (rows.map Prod.fst).any (fun a => decide (y = a)))

def allTraces (b h k : ℕ) (rows : List PrefixRow) : Bool :=
  rows.all (fun r =>
    let p := prefixList b r.1
    (List.range' 2 b).all (fun d =>
      traceValid b d k p (r.2.1.getD (d - 2) []) (if d = 2 then r.2.2 else [])) &&
    r.2.2.all (fun e => decide (patternAnswer h b p.toFinset e.toFinset)))

-- A small test set suffices: spacing_trace forces every exceptional
-- element to be inside it. Both parts are checked by kernel reduction.
def patterns_of_checks (b h k : ℕ) (rows : List PrefixRow) (hb : 4 ≤ b)
    (prefixes : allPrefixes b h rows = true) (traces : allTraces b h k rows = true)
    (delta : ℕ) (P E Y : Finset ℕ) (hY : Y ⊆ Finset.Icc 2 (b / 2 - 1))
    (hP : P = {0, 1, b / 2} ∪ Y ∪ ((Finset.Icc 2 (b / 2 - 1) \ Y).image (fun x => b - x)))
    (hdense : ∀ t ∈ Finset.range (b + 1), t + 2 ≤ 2 * (P ∩ Finset.Icc 0 t).card)
    (hbad : if h = 0 then P ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} else if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P))
    (hholes : (Finset.Icc 1 b \ restrictedSumset P).card = (if h = 0 then 2 else h - 1))
    (hd : delta ∈ Finset.Icc 2 (b+1)) (hEc : E.card ≤ k)
    (hs : ∀ x ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    delta = 2 ∧ patternAnswer h b P E := by
  have hsub : Y ⊆ (List.range' 2 (b / 2 - 2)).toFinset := by
    intro i hi
    have hi' := Finset.mem_Icc.mp (hY hi)
    simp only [List.mem_toFinset, List.mem_range'_1]
    omega
  have hcover := prefix_cover_from_list b h hb [] (List.range' 2 (b / 2 - 2))
    (rows.map Prod.fst) prefixes Y hsub (by
      dsimp only
      rw [List.toFinset_nil, Finset.empty_union, ← hP]
      exact ⟨hdense,hbad,hholes⟩)
  rw [List.toFinset_nil, Finset.empty_union] at hcover
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hcover
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  have hrP : (prefixList b r.1).toFinset = P := by
    rw [prefixList_finset b hb, he, hP]
  unfold allTraces at traces
  have ht := Bool.and_eq_true_iff.mp (List.all_eq_true.mp traces r hr)
  have hv := List.all_eq_true.mp ht.1 delta (by
    have hi := Finset.mem_Icc.mp hd
    simp only [List.mem_range'_1]
    omega)
  have ht' := trace_from_list b delta k (prefixList b r.1) (r.2.1.getD (delta - 2) [])
    (if delta = 2 then r.2.2 else []) hv
  rw [hrP] at ht'
  have hex := spacing_trace _ E _ k _ ht'.1 hEc hs ht'.2
  by_cases hd2 : delta = 2
  · rw [if_pos hd2] at hex
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hex
    exact ⟨hd2, hrP ▸ of_decide_eq_true (List.all_eq_true.mp ht.2 e he')⟩
  · simp [hd2] at hex

def rows_2_4 : List PrefixRow :=
  [([],
     [[],[1,2],[1,2],[1,2]], [[]])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_2_4 : allPrefixes 4 2 rows_2_4 = true ∧ allTraces 4 2 0 rows_2_4 = true := by
  constructor <;> decide +kernel

def rows_2_6 : List PrefixRow :=
  [([2],
     [[],[1,2],[1,2],[1,2],[1,2],[1,2]], [[]])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_2_6 : allPrefixes 6 2 rows_2_6 = true ∧ allTraces 6 2 0 rows_2_6 = true := by
  constructor <;> decide +kernel

def rows_2_8 : List PrefixRow :=
  [([2],
     [[],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]], [[]]),
   ([2,3],
     [[7,8],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_2_8 : allPrefixes 8 2 rows_2_8 = true ∧ allTraces 8 2 0 rows_2_8 = true := by
  constructor <;> decide +kernel

def rows_2_10 : List PrefixRow :=
  [([2,3],
     [[9,10],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]], []),
   ([2,4],
     [[8,10],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]], []),
   ([2,3,4],
     [[8,9],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2],[1,2]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_2_10 : allPrefixes 10 2 rows_2_10 = true ∧ allTraces 10 2 0 rows_2_10 = true := by
  constructor <;> decide +kernel

def rows_3_6 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_6 : allPrefixes 6 3 rows_3_6 = true ∧ allTraces 6 3 1 rows_3_6 = true := by
  constructor <;> decide +kernel

def rows_3_8 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_8 : allPrefixes 8 3 rows_3_8 = true ∧ allTraces 8 3 1 rows_3_8 = true := by
  constructor <;> decide +kernel

def rows_3_10 : List PrefixRow :=
  [([2],
     [[5,6],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [[5],[6]]),
   ([3,4],
     [[8,9],[1,2,9,10],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [[8],[9]])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_10 : allPrefixes 10 3 rows_3_10 = true ∧ allTraces 10 3 1 rows_3_10 = true := by
  constructor <;> decide +kernel

def rows_3_12 : List PrefixRow :=
  [([2,5],
     [[5,6],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [[5],[6]]),
   ([3,4,5],
     [[9,10,11],[10,11,12],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_12 : allPrefixes 12 3 rows_3_12 = true ∧ allTraces 12 3 1 rows_3_12 = true := by
  constructor <;> decide +kernel

def rows_3_14 : List PrefixRow :=
  [([2,3],
     [[6,7,8],[7,8,9],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([2,5],
     [[5,6,8],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [[6]]),
   ([2,5,6],
     [[5,6,10,11],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5],
     [[11,12,13],[12,13,14],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5,6],
     [[10,11,12],[11,12,13],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_14 : allPrefixes 14 3 rows_3_14 = true ∧ allTraces 14 3 1 rows_3_14 = true := by
  constructor <;> decide +kernel

def rows_3_16 : List PrefixRow :=
  [([2,3,7],
     [[6,7,8],[7,8,9],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([2,5,6],
     [[5,6,12,13],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([2,5,7],
     [[5,6,11,13],[1,2,6,7],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5],
     [[13,14,15],[14,15,16],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([2,5,6,7],
     [[11,12,13],[12,13,14],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5,6],
     [[12,13,14],[13,14,15],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5,7],
     [[13,14,15],[14,15,16],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], []),
   ([3,4,5,6,7],
     [[11,12,13],[12,13,14],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3],[1,2,3]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_3_16 : allPrefixes 16 3 rows_3_16 = true ∧ allTraces 16 3 1 rows_3_16 = true := by
  constructor <;> decide +kernel

def rows_4_14 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_4_14 : allPrefixes 14 4 rows_4_14 = true ∧ allTraces 14 4 2 rows_4_14 = true := by
  constructor <;> decide +kernel

def rows_4_16 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_4_16 : allPrefixes 16 4 rows_4_16 = true ∧ allTraces 16 4 2 rows_4_16 = true := by
  constructor <;> decide +kernel

def rows_4_18 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_4_18 : allPrefixes 18 4 rows_4_18 = true ∧ allTraces 18 4 2 rows_4_18 = true := by
  constructor <;> decide +kernel

def rows_4_20 : List PrefixRow :=
  []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_4_20 : allPrefixes 20 4 rows_4_20 = true ∧ allTraces 20 4 2 rows_4_20 = true := by
  constructor <;> decide +kernel

def rows_4_22 : List PrefixRow :=
  [([2,5,6,7],
     [[5,6,10,11,12],[1,2,11,12,13],[1,2,3,7,8],[1,2,3,8,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,4,5,8],
     [[8,9,19,20,21],[1,2,20,21,22],[1,2,3,10,11],[1,2,3,11,12],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_4_22 : allPrefixes 22 4 rows_4_22 = true ∧ allTraces 22 4 2 rows_4_22 = true := by
  constructor <;> decide +kernel

def rows_0_14 : List PrefixRow :=
  [([3,5,6],
     [[4,6,10,11,13],[1,2,5,7,11,12],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [[4,11],[6,11]])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_0_14 : allPrefixes 14 0 rows_0_14 = true ∧ allTraces 14 0 2 rows_0_14 = true := by
  constructor <;> decide +kernel

def rows_0_16 : List PrefixRow :=
  [([3,5,6,7],
     [[4,6,11,12,13],[1,2,12,13,14],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_0_16 : allPrefixes 16 0 rows_0_16 = true ∧ allTraces 16 0 2 rows_0_16 = true := by
  constructor <;> decide +kernel

def rows_0_18 : List PrefixRow :=
  [([3,5,6,7],
     [[4,6,13,14,15],[1,2,14,15,16],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8],
     [[4,6,12,13,14],[1,2,13,14,15],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_0_18 : allPrefixes 18 0 rows_0_18 = true ∧ allTraces 18 0 2 rows_0_18 = true := by
  constructor <;> decide +kernel

def rows_0_20 : List PrefixRow :=
  [([3,5,6,7],
     [[4,6,15,16,17],[1,2,16,17,18],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8],
     [[4,6,14,15,16],[1,2,15,16,17],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,9],
     [[4,6,15,16,17],[1,2,16,17,18],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8,9],
     [[4,6,13,14,15],[1,2,14,15,16],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_0_20 : allPrefixes 20 0 rows_0_20 = true ∧ allTraces 20 0 2 rows_0_20 = true := by
  constructor <;> decide +kernel

def rows_0_22 : List PrefixRow :=
  [([3,5,6,7],
     [[4,6,10,11,12],[1,2,11,12,13],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8],
     [[4,6,16,17,18],[1,2,17,18,19],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,9],
     [[4,6,17,18,19],[1,2,18,19,20],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,10],
     [[4,6,17,18,19],[1,2,18,19,20],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8,9],
     [[4,6,15,16,17],[1,2,16,17,18],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8,10],
     [[4,6,16,17,18],[1,2,17,18,19],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,9,10],
     [[4,6,17,18,19],[1,2,18,19,20],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], []),
   ([3,5,6,7,8,9,10],
     [[4,6,14,15,16],[1,2,15,16,17],[1,2,3,6,8],[1,2,3,7,9],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5],[1,2,3,4,5]], [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def checks_0_22 : allPrefixes 22 0 rows_0_22 = true ∧ allTraces 22 0 2 rows_0_22 = true := by
  constructor <;> decide +kernel

set_option maxHeartbeats 2000000 in
def density_patterns (h b delta : ℕ) (P E Y : Finset ℕ)
    (hconfig : (h, b) ∈ ({(2, 4), (2, 6), (2, 8), (2, 10), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14), (3, 16), (4, 14), (4, 16), (4, 18), (4, 20), (4, 22)} : Finset (ℕ × ℕ)))
    (hY : Y ⊆ Finset.Icc 2 (b / 2 - 1))
    (hP : P = {0, 1, b / 2} ∪ Y ∪ ((Finset.Icc 2 (b / 2 - 1) \ Y).image (fun x => b - x)))
    (hdense : ∀ t ∈ Finset.range (b + 1), t + 2  ≤  2 * (P ∩ Finset.Icc 0 t).card)
    (hbad : if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P))
    (hholes : (Finset.Icc 1 b \ restrictedSumset P).card = h - 1)
    (hdelta : delta ∈ Finset.Icc 2 (b + 1))
    (hE : E ⊆ Finset.Icc 1 b \ P.image (fun x => delta + x))
    (hEc : E.card  ≤  h - 2)
    (hspace : ∀ x ∈ (Finset.Icc 1 b \ P.image (fun x => delta + x)) \ E,
      ∀ y ∈ (Finset.Icc 1 b \ P.image (fun x => delta + x)) \ E, x < y → x + 3  ≤  y) :
    delta = 2 ∧ (h, b, P, E) ∈ ({(2, 4, {0, 1, 2}, ∅),
        (2, 6, {0, 1, 2, 3}, ∅),
        (2, 8, {0, 1, 2, 4, 5}, ∅),
        (3, 10, {0, 1, 2, 5, 6, 7}, {5}),
        (3, 10, {0, 1, 2, 5, 6, 7}, {6}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {8}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {9}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {5}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {6}),
        (3, 14, {0, 1, 2, 5, 7, 8, 10, 11}, {6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hconfig
  rcases hconfig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact patterns_of_checks 4 2 0 rows_2_4 (by decide)
      checks_2_4.1 checks_2_4.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 6 2 0 rows_2_6 (by decide)
      checks_2_6.1 checks_2_6.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 8 2 0 rows_2_8 (by decide)
      checks_2_8.1 checks_2_8.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 10 2 0 rows_2_10 (by decide)
      checks_2_10.1 checks_2_10.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 6 3 1 rows_3_6 (by decide)
      checks_3_6.1 checks_3_6.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 8 3 1 rows_3_8 (by decide)
      checks_3_8.1 checks_3_8.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 10 3 1 rows_3_10 (by decide)
      checks_3_10.1 checks_3_10.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 12 3 1 rows_3_12 (by decide)
      checks_3_12.1 checks_3_12.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 14 3 1 rows_3_14 (by decide)
      checks_3_14.1 checks_3_14.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 16 3 1 rows_3_16 (by decide)
      checks_3_16.1 checks_3_16.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 14 4 2 rows_4_14 (by decide)
      checks_4_14.1 checks_4_14.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 16 4 2 rows_4_16 (by decide)
      checks_4_16.1 checks_4_16.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 18 4 2 rows_4_18 (by decide)
      checks_4_18.1 checks_4_18.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 20 4 2 rows_4_20 (by decide)
      checks_4_20.1 checks_4_20.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace
  · exact patterns_of_checks 22 4 2 rows_4_22 (by decide)
      checks_4_22.1 checks_4_22.2 delta P E Y hY hP hdense hbad hholes hdelta hEc hspace

def adjacent_first_present (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    2 * n - 1 ∈ restrictedSumset C := by
  have hh := adjacent_structure C n b d u hn h0 hdense hb hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  apply interval_restricted_mem C (b + 1) (3 * (b / 2) + 1) (2 * n - 1) hh.2.2.2.2
  · omega
  · omega

def high_count_of_spacing (C : Finset ℕ) (N b : ℕ)
    (hs : ∀ u v, 1  ≤  u → u < v → v  ≤  b → N + u ∉ restrictedSumset C →
      N + v ∉ restrictedSumset C → u + 3  ≤  v) :
    (2 * b) / 3  ≤  ((Finset.Icc 1 b).filter (fun u => N + u ∈ restrictedSumset C)).card := by
  let B := (Finset.Icc 1 b).filter (fun u => N + u ∉ restrictedSumset C)
  have hB (u : ℕ) (hu : u ∈ B) : 1  ≤  u ∧ u  ≤  b ∧ N + u ∉ restrictedSumset C := by
    obtain ⟨huI, huR⟩ := Finset.mem_filter.mp hu
    exact ⟨(Finset.mem_Icc.mp huI).1, (Finset.mem_Icc.mp huI).2, huR⟩
  have hc := spaced_card B b (fun u hu => ⟨(hB u hu).1, (hB u hu).2.1⟩) (by
    intro u hu v hv huv
    exact hs u v (hB u hu).1 huv (hB v hv).2.1 (hB u hu).2.2 (hB v hv).2.2)
  have hp := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 b) (p := fun u => N + u ∈ restrictedSumset C)
  rw [Nat.card_Icc] at hp
  change _ + B.card = b + 1 - 1 at hp
  omega

def two_holes_bad_initial (C : Finset ℕ) (n l : ℕ) (hn : 5  ≤  n) (hc : C.card = n)
    (hNl : 2 * n  ≤  l) (hbound : ∀ x ∈ C, x  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (hout : ((restrictedSumset C \ C.image (fun x => l + x)).filter
      (fun s => 2 * n - 2 < s)).card = 0) : False := by
  have hlast : 2 * n - 3 ∈ C := by
    apply (odd_high_reflection C n (by omega) hc hbound hfirst (2 * n - 3) (by omega)).mpr
    have he : 2 * n - 1 - (2 * n - 3) = 2 := by omega
    rwa [he]
  have hs : 2 * n ∈ restrictedSumset C := by
    have hh := add_mem_restrictedSumset h3 hlast (by omega)
    have he : 3 + (2 * n - 3) = 2 * n := by omega
    exact he ▸ hh
  have hsT : 2 * n ∈ C.image (fun x => l + x) := by
    by_contra hh
    have hpos : 0 < ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card := Finset.card_pos.mpr ⟨2 * n, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hs, hh⟩, by omega⟩⟩
    omega
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
  have hl : l = 2 * n := by omega
  have hm := missing_if_no_outside C (2 * n - 2) l 2 4 (by omega) (by omega) (by
    intro hh
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hh
    have he' : x = 2 := by omega
    exact h2 (he' ▸ hx)) hout
  have hh := add_mem_restrictedSumset h5 hlast (by omega)
  have he' : 5 + (2 * n - 3) = 2 * n - 2 + 4 := by omega
  exact hm (he' ▸ hh)

def equality_parameters (h b : ℕ) (hh : 2  ≤  h) (hb : b % 2 = 0)
    (hpow : 2 ^ h  ≤  b + 2) (hbound : b / 6  ≤  h - 1) (h2 : h = 2 → 4  ≤  b) :
    (h, b) ∈ ({(2,4),(2,6),(2,8),(2,10),
      (3,6),(3,8),(3,10),(3,12),(3,14),(3,16),
      (4,14),(4,16),(4,18),(4,20),(4,22)} : Finset (ℕ × ℕ)) := by
  have hlt : h < 5 := by
    by_contra hn
    have hp := power_linear h (by omega)
    omega
  have hcases : h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals
    norm_num at hpow
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_num
    omega

set_option maxHeartbeats 2000000 in
def strict_equality_reduction (C : Finset ℕ) (n l : ℕ) (hn : 3  ≤  n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n  ≤  l)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (heq : (restrictedSumset (insert l C)).card  ≤  3 * n - 4)
    (hbad : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    ∃ h b : ℕ, ∃ P E : Finset ℕ,
      l = 2 * n ∧ 2 * b + 2  ≤  2 * n - 2 ∧ C ∩ Finset.Icc 0 b = P ∧
      (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card = h ∧
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card + 2  ≤  h ∧
      b ∉ restrictedSumset C ∧
      (∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter
        (fun s => 2 * n - 2 < s))) ∧
      (∀ u, 1  ≤  u → u  ≤  b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
        2 * n - 2 + u ∉ restrictedSumset C) ∧
      (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
        (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
        (3,10,{0,1,3,4,5,8},{8}),(3,10,{0,1,3,4,5,8},{9}),
        (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
        (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  classical
  let B := Finset.Icc 1 (2 * n - 2) \ restrictedSumset C
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + B.card = 2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 2  ≤  B.card := by omega
  have hBc : 2  ≤  B.card := by omega
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x  ≤  2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
    have hi := Finset.mem_Icc.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let F := B.erase d
  have hFc : F.card = B.card - 1 := Finset.card_erase_of_mem hdB
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let b := F.max' hFne
  have hbF : b ∈ F := F.max'_mem hFne
  have hbB : b ∈ B := Finset.mem_of_mem_erase hbF
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := Finset.ne_of_mem_erase hbF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hdinfo := prefix_missing C (2 * n - 2) d h0 hdense hdi.1 hdi.2.1 hdi.2.2
  have hbdspace := missing_spacing C (2 * n - 2) b d h0 hdense hbi.1 hbd hdi.2.1 hbi.2.2 hdi.2.2
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hbound := density_support C n (by omega) hc hdense
  let delta := l - (2 * n - 2)
  have hdelta : 2  ≤  delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hfirst (hh : B.card = 2) : 2 * n - 1 ∉ restrictedSumset C := by
    have hzero : H.card = 0 := by omega
    have hm := missing_if_no_outside C (2 * n - 2) l delta 1 hleq (by omega) (by
      intro ht
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega) hzero
    have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rwa [he] at hm
  have hbad2 (hh : B.card = 2) : 2 ∈ C := by
    by_contra h2
    obtain ⟨h3, h4, h5⟩ := hbad.resolve_left h2
    have h6 := add_mem_restrictedSumset h1 h5 (by decide : (1 : ℕ)  ≠  5)
    have hd6 : d  ≠  6 := fun he => hdi.2.2 (he.symm ▸ h6)
    have hn5 : 5  ≤  n := by omega
    exact two_holes_bad_initial C n l hn5 hc hNl hbound (hfirst hh) h2 h3 h5 (by change H.card = 0; omega)
  have hnoadj (u : ℕ) (hu : 1  ≤  u) (hub : u + 1  ≤  b)
      (hm1 : 2 * n - 2 + u ∉ restrictedSumset C)
      (hm2 : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
    by_cases hh : B.card = 2
    · exact hfirst hh (adjacent_first_present C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hub hbi.2.2 hdi.2.2 hm1 hm2)
    · have hcb := Finset.card_erase_of_mem hbF
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase b).card)
      have haF := Finset.mem_of_mem_erase ha
      have hai := hB a (Finset.mem_of_mem_erase haF)
      have hab : a < b := by
        have hle := F.le_max' a haF
        have hne := Finset.ne_of_mem_erase ha
        omega
      exact no_adjacent C n a b d u (by omega) h0 hdense hai.1 hab hbd hdi.2.1 hu hub
        hai.2.2 hbi.2.2 hdi.2.2 hm1 hm2
  have hspacing : ∀ u v, 1  ≤  u → u < v → v  ≤  b →
      2 * n - 2 + u ∉ restrictedSumset C → 2 * n - 2 + v ∉ restrictedSumset C → u + 3  ≤  v := by
    intro u v hu huv hvb huM hvM
    by_contra hh
    have hv : v = u + 1 ∨ v = u + 2 := by omega
    rcases hv with rfl | rfl
    · exact hnoadj u hu hvb huM (by simpa only [Nat.add_assoc] using hvM)
    · exact no_distance_two C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hvb
        hbi.2.2 hdi.2.2 huM (by simpa only [Nat.add_assoc] using hvM)
  have hhigh := high_count_of_spacing C (2 * n - 2) b hspacing
  have hthree := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + B.card + 3 at hthree
  have hsmall : b / 6  ≤  B.card - 1 := by omega
  have hpow : 2 ^ B.card  ≤  b + 2 := by
    have hp := doubling_card_bound F b (by
      intro x hx
      have hxi := hB x (Finset.mem_of_mem_erase hx)
      have hpar := (prefix_missing C (2 * n - 2) x h0 hdense hxi.1 hxi.2.1 hxi.2.2).1
      exact ⟨by omega, F.le_max' x hx⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (Finset.mem_of_mem_erase hx)
      have hyi := hB y (Finset.mem_of_mem_erase hy)
      exact missing_spacing C (2 * n - 2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : F.card + 1 = B.card := by omega
    rwa [he] at hp
  have hconfig := equality_parameters B.card b hBc hbinfo.1 hpow hsmall (by
    intro hh
    have h2 := hbad2 hh
    have h2sum := add_mem_restrictedSumset h0 h2 (by decide : (0 : ℕ)  ≠  2)
    have hb2 : b  ≠  2 := by intro he; exact hbi.2.2 (by simpa only [he, Nat.zero_add] using h2sum)
    omega)
  have hnum : 4  ≤  b ∧ 2 * B.card  ≤  b ∧ (B.card  ≠  2 → 6  ≤  b) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hconfig
    omega
  have hdeltaHi : delta  ≤  b + 1 := by
    by_contra hh
    let D := (Finset.Icc 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
    have he : D \ C.image (fun x => delta + x) = D := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
      intro ht
      have hui := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega
    have hout := offset_outside_card C D (2 * n - 2) l delta hleq (by
      intro u hu
      obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_Icc.mp huI).1, huS⟩)
    rw [he] at hout
    change D.card  ≤  H.card at hout
    change 2 * b / 3  ≤  D.card at hhigh
    omega
  let P := C ∩ Finset.Icc 0 b
  let Q := Finset.Icc 1 b \ P.image (fun x => delta + x)
  let E := Q.filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hQ (u : ℕ) (hu : u ∈ Q) : 1  ≤  u ∧ u  ≤  b ∧ u ∉ C.image (fun x => delta + x) := by
    obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := Finset.mem_Icc.mp huI
    refine ⟨hi.1, hi.2, ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    have hxP : x ∈ P := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
    exact huT (Finset.mem_image.mpr ⟨x, hxP, he⟩)
  have hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ H := by
    intro u hu
    obtain ⟨huQ, huS⟩ := Finset.mem_filter.mp hu
    have hi := hQ u huQ
    exact outside_offset_mem C (2 * n - 2) l delta u hleq hi.1 huS hi.2.2
  have hEc : E.card  ≤  B.card - 2 := by
    have hh := Finset.card_le_card_of_injOn (fun u => 2 * n - 2 + u) hEout (by
      intro x hx y hy he
      change 2 * n - 2 + x = 2 * n - 2 + y at he
      omega)
    omega
  have hEmissing (u : ℕ) (hu : u ∈ Q \ E) : 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huQ, huE⟩ := Finset.mem_sdiff.mp hu
    exact fun hs => huE (Finset.mem_filter.mpr ⟨huQ, hs⟩)
  have hF : F = Finset.Icc 1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (Finset.mem_of_mem_erase hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, F.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
      have hi := Finset.mem_Icc.mp hxI
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  have hform := reflected_prefix C b hnum.1 hbinfo.1 h0 h1 hbinfo.2.2.1 hbinfo.2.2.2.2
  have hpat := density_patterns B.card b delta P E (C ∩ Finset.Icc 2 (b / 2 - 1))
    hconfig Finset.inter_subset_right hform (by
      intro t ht
      rw [prefix_prefix C b t (by have := Finset.mem_range.mp ht; omega)]
      exact hdense t (by have := Finset.mem_range.mp ht; omega)) (by
      by_cases hh : B.card = 2
      · rw [if_pos hh]
        exact (prefix_membership C P b rfl 2 (by omega)).mp (hbad2 hh)
      · rw [if_neg hh]
        have hb6 := hnum.2.2 hh
        simpa only [← prefix_membership C P b rfl 2 (by omega),
          ← prefix_membership C P b rfl 3 (by omega),
          ← prefix_membership C P b rfl 4 (by omega),
          ← prefix_membership C P b rfl 5 (by omega)] using hbad)
    (by rw [prefix_holes, ← hF]; exact hFc) (Finset.mem_Icc.mpr ⟨hdelta, hdeltaHi⟩)
    (Finset.filter_subset _ _) hEc (by
      intro x hx y hy hxy
      have hxi := hQ x (Finset.mem_sdiff.mp hx).1
      have hyi := hQ y (Finset.mem_sdiff.mp hy).1
      exact hspacing x y hxi.1 hxy hyi.2.1 (hEmissing x hx) (hEmissing y hy))
  refine ⟨B.card, b, P, E, by omega, by omega, rfl, rfl, hH, hbi.2.2, hEout, ?_, hpat.2⟩
  intro u hu hub huT huE
  apply hEmissing u
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hu, hub⟩, ?_⟩, huE⟩
  simpa only [hpat.1] using huT

def density_force (C D : Finset ℕ) (N t x : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (ht : t  ≤  N) (hsmall : 2 * (Finset.Icc 0 t \ insert x D).card < t + 2)
    (hD : ∀ d ∈ D, d ∉ C) : x ∈ C := by
  by_contra hn
  have hsub : C ∩ Finset.Icc 0 t ⊆ Finset.Icc 0 t \ insert x D := by
    intro y hy
    obtain ⟨hyC, hyI⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_sdiff.mpr ⟨hyI, ?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with rfl | hyD
    · exact hn hyC
    · exact hD y hyD hyC
  have hc := Finset.card_le_card hsub
  have hd := hdense t ht
  omega

def descent_diagonal (C : Finset ℕ) (n t x : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t  ≤  x + 1) (habs : x + 1 - t ∉ C) :
    2 * x = 2 * n - 2 + t := by
  by_contra hnEq
  exact habs (high_descent C n t x hn hc hbound hfirst hmiss hx hlo (hbound x hx) hnEq)

set_option maxHeartbeats 3000000 in
def equality_rows_impossible (C : Finset ℕ) (n h b : ℕ) (P E : Finset ℕ)
    (hn : 3  ≤  n) (hc : C.card = n) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hbN : 2 * b + 2  ≤  2 * n - 2) (hp : C ∩ Finset.Icc 0 b = P)
    (hholes : (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card = h)
    (hout : ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter
      (fun s => 2 * n - 2 < s)).card + 2  ≤  h)
    (hbmiss : b ∉ restrictedSumset C)
    (hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image
      (fun x => 2 * n + x)).filter (fun s => 2 * n - 2 < s)))
    (hmissing : ∀ u, 1  ≤  u → u  ≤  b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
      2 * n - 2 + u ∉ restrictedSumset C)
    (hrow : (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
      (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
      (3,10,{0,1,3,4,5,8},{8}),(3,10,{0,1,3,4,5,8},{9}),
      (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
      (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ))) : False := by
  have hbound := density_support C n (by omega) hc hdense
  have hnext := after_missing_next C (2 * n - 2) b hdense
  have hzero (hh : h = 2) (u : ℕ) (hu : 0 < u) (hup : u  ≤  b + 2)
      (huT : u ∉ P.image (fun x => 2 + x)) : 2 * n - 2 + u ∉ restrictedSumset C := by
    apply missing_if_no_outside C (2 * n - 2) (2 * n) 2 u (by omega) hu
    · intro ht
      exact huT ((offset_translate_iff C P b 2 u hp hup).mp ht |>.2 |> fun h =>
        Finset.mem_image.mpr ⟨u - 2, h, by have := (offset_translate_iff C P b 2 u hp hup).mp ht; omega⟩)
    · omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals
    have hfirst' := hmissing 1 (by decide) (by decide) (by decide) (by decide)
    have hfirst : 2 * n - 1 ∉ restrictedSumset C := by
      have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      rwa [he] at hfirst'
    have hpm := prefix_membership C _ _ hp
  · have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 := missing_successor C (2 * n - 2) 4 hdense (by omega) (by rw [hp]; decide)
    have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have h7 : 7 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h3)
      omega
    have h6 : 6 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h7
    have h8 : 8 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h4)
      omega
    have h9 : 9 ∈ C := density_force C {3,4,7,8} (2 * n - 2) 9 9 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 h9 (by decide) (by simpa using h4)
    have hn7 : n = 7 := by omega
    have h10 : 10 ∈ C := by
      have hr := odd_high_reflection C n (by omega) hc hbound hfirst 10 (by omega)
      apply hr.mpr
      have he : 2 * n - 1 - 10 = 3 := by omega
      rwa [he]
    have hsub : ({0,1,2,5,6,9,10} : Finset ℕ) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact (hpm 1 (by decide)).mpr (by decide)
      · exact (hpm 2 (by decide)).mpr (by decide)
      · exact h5
      · exact h6
      · exact h9
      · exact h10
    have hle := Finset.card_le_card (show
      Finset.Icc 1 (2 * n - 2) \ restrictedSumset C ⊆
        Finset.Icc 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10} from by
      intro x hx
      obtain ⟨hxI,hxS⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxI, fun hh => hxS (restricted_mono hsub hh)⟩)
    have hsmall : (Finset.Icc 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10}).card = 1 := by rw [hn7]; decide
    omega
  · have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 : 5 ∉ C := by rw [hpm 5 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have hm7 := hzero rfl 7 (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 hh (by decide) (by simpa using h4)
      omega
    have h8 : 8 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h9
    have h11 : 11 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 7 11 (by omega) hc hbound hfirst hm7 hh (by decide) (by simpa using h5)
      omega
    have h10 : 10 ∈ C := density_force C {4,5,6,9,11} (2 * n - 2) 11 10 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 10 (by omega) hc hbound hfirst hm6 h10 (by decide) (by simpa using h5)
    have hn8 : n = 8 := by omega
    apply h11
    have hr := odd_high_reflection C n (by omega) hc hbound hfirst 11 (by omega)
    apply hr.mpr
    have he : 2 * n - 1 - 11 = 4 := by omega
    rwa [he]
  · have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h7 : 7 ∉ C := by rw [hpm 7 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h10 | h11
    · have hdiag := descent_diagonal C n 5 10 (by omega) hc hbound hfirst hm5 h10 (by decide) (by simpa using h6)
      omega
    · have hdiag := descent_diagonal C n 5 11 (by omega) hc hbound hfirst hm5 h11 (by decide) (by simpa using h7)
      omega
  · have hm10 := hmissing 10 (by decide) (by decide) (by decide) (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h12 | h13
    · have hdiag := descent_diagonal C n 10 12 (by omega) hc hbound hfirst hm10 h12 (by decide) (by simpa using h3)
      omega
    · have hdiag := descent_diagonal C n 10 13 (by omega) hc hbound hfirst hm10 h13 (by decide) (by simpa using h4)
      omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega
  · have hm4 := hmissing 4 (by decide) (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by rw [hpm 9 (by decide)]; decide
    have h10 : 10 ∉ C := by rw [hpm 10 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h12 : 12 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 12 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h9)
      omega
    have h13 : 13 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_left h12
    have hd := descent_diagonal C n 4 13 (by omega) hc hbound hfirst hm4 h13 (by decide) (by simpa using h10)
    have hn12 : n = 12 := by omega
    have hm9 := hmissing 9 (by decide) (by decide) (by decide) (by decide)
    have h14 : 14 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 9 14 (by omega) hc hbound hfirst hm9 hh (by decide) (by simpa using h6)
      omega
    have h15 : 15 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 15 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h12)
      omega
    have hh : 15 ∈ C := density_force C {2,6,7,9,10,12,14} (2*n-2) 15 15 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hpm 2 (by decide)]; decide
      · exact h6
      · rw [hpm 7 (by decide)]; decide
      · exact h9
      · exact h10
      · exact h12
      · exact h14)
    exact h15 hh
  · have hm4 := hmissing 4 (by decide) (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by rw [hpm 9 (by decide)]; decide
    have h10 : 10 ∉ C := by rw [hpm 10 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h12 : 12 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 12 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h9)
      omega
    have h13 : 13 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_left h12
    have hd := descent_diagonal C n 4 13 (by omega) hc hbound hfirst hm4 h13 (by decide) (by simpa using h10)
    have hn12 : n = 12 := by omega
    have hm8 := hmissing 8 (by decide) (by decide) (by decide) (by decide)
    have hh := descent_diagonal C n 8 13 (by omega) hc hbound hfirst hm8 h13 (by decide) (by simpa using h6)
    omega
  · have hm6 := hmissing 6 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 6 8 (by omega) hc hbound hfirst hm6 h8 (by decide) (by simpa using h3)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 h8 (by decide) (by simpa using h4)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega

def lemma31 (C : Finset ℕ) (n l : ℕ) (hn : 3  ≤  n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hNl : 2*n  ≤  l)
    (hdense : ∀ t  ≤  2*n-2, t+2  ≤  2*(C ∩ Finset.Icc 0 t).card)
    (hseed : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    3*n-3  ≤  (restrictedSumset (insert l C)).card := by
  have hbound := density_support C n (by omega) hc hdense
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  by_contra hbad
  have heq : (restrictedSumset (insert l C)).card  ≤  3*n-4 := by omega
  obtain ⟨h,b,P,E,hell,hbN,hp,hholes,hout,hbmiss,hEout,hmissing,hrow⟩ :=
    strict_equality_reduction C n l hn hc h0 hl hNl hdense heq hseed
  subst l
  exact equality_rows_impossible C n h b P E hn hc h0 hdense hbN hp hholes hout hbmiss hEout hmissing hrow

-- Lemma 31: the finite predicate is an inline equivalence, with both coverage and validity.

def density_of_indexed (C : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) (hn : 1  ≤  n)
    (hC : C=(Finset.range n).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i<j → j<n → a i<a j)
    (hdense : ∀ i, 0 < i → i<n → a i<2*i) :
    ∀ t  ≤  2*n-2, t+2  ≤  2*(C ∩ Finset.Icc 0 t).card := by
  intro t ht
  let r := (t+1)/2
  have hr : r<n := by dsimp [r]; omega
  have hsub : (Finset.range (r+1)).image a ⊆ C ∩ Finset.Icc 0 t := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_inter.mpr ⟨?_,Finset.mem_Icc.mpr ⟨by omega,?_⟩⟩
    · rw [hC]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
    · by_cases hi0 : i=0
      · simpa only [hi0,hzero] using Nat.zero_le t
      · have hd := hdense i (by omega) (by omega)
        dsimp [r] at hi
        omega
  have hcard : ((Finset.range (r+1)).image a).card = r+1 := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hh | hh | hh
    · have := hstrict i j hh (by omega); omega
    · exact hh
    · have := hstrict j i hh (by omega); omega
  have hh := Finset.card_le_card hsub
  rw [hcard] at hh
  dsimp [r] at hh
  omega

def lemma31_indexed (C : Finset ℕ) (a : ℕ → ℕ) (n l : ℕ)
    (hn : 3  ≤  n) (hc : C.card=n) (hC : C=(Finset.range n).image a)
    (hzero : a 0=0) (hstrict : ∀ i j, i<j → j<n → a i<a j)
    (hdense : ∀ i, 0 < i → i<n → a i<2*i) (hNl : 2*n  ≤  l)
    (hseed : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    3*(n+1)-6  ≤  (restrictedSumset (insert l C)).card := by
  have h0 : 0 ∈ C := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hzero⟩
  have h := lemma31 C n l hn hc h0 hNl
    (density_of_indexed C a n (by omega) hC hzero hstrict hdense) hseed
  omega

-- Lemma 30(6), with spacing stated explicitly for both of its cases.

def exceptional_prefix_sums :
    restrictedSumset ({0,1,3,5,6,7} : Finset ℕ) = Finset.Icc 1 13 \ {2} := by decide

def exceptional_low_coverage (C : Finset ℕ)
    (hprefix : ({0,1,3,5,6,7} : Finset ℕ) ⊆ C) :
    Finset.Icc 1 13 \ {2} ⊆ restrictedSumset C := by
  rw [← exceptional_prefix_sums]
  exact restricted_mono hprefix

-- Lemma 33 includes q=7. This proof uses its particular prefix, with no seven-element induction.

def lemma33_one_hole (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (hholes : (Finset.Icc 1 (2*n-2) \ restrictedSumset C).card ≤ 1) :
    3*(n+1)-5  ≤  (restrictedSumset (insert l C)).card := by
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  have hcount := outside_partition_count C (2*n-2) l hl (by omega)
  by_contra hbad
  have hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter
      (fun s => 2*n-2 < s)).card=0 := by omega
  have hfirst : 2*n-1 ∉ restrictedSumset C := by
    have hh := missing_if_no_outside C (2*n-2) l (l-(2*n-2)) 1
      (by omega) (by decide) (by
        intro hs
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hs
        omega) hout
    have he : 2*n-2+1=2*n-1 := by omega
    rwa [he] at hh
  exact two_holes_bad_initial C n l (by omega) hc hNl hbound hfirst h2 h3 h5 hout

def exceptional_high_two (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (hfirst : 2*n-1 ∉ restrictedSumset C)
    (h2 : 2 ∉ C) (h4 : 4 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (h6 : 6 ∈ C) (h7 : 7 ∈ C) :
    2  ≤  ((restrictedSumset C \ C.image (fun x => l+x)).filter
      (fun s => 2*n-2 < s)).card := by
  have hlast : 2*n-3 ∈ C := by
    apply (odd_high_reflection C n (by omega) hc hbound hfirst (2*n-3) (by omega)).mpr
    have he : 2*n-1-(2*n-3)=2 := by omega
    rwa [he]
  have hs2 : 2*n-2+2 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h3 hlast (by omega)
    convert h using 1 <;> omega
  have hs4 : 2*n-2+4 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h5 hlast (by omega)
    convert h using 1 <;> omega
  have hs5 : 2*n-2+5 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h6 hlast (by omega)
    convert h using 1 <;> omega
  have hs6 : 2*n-2+6 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h7 hlast (by omega)
    convert h using 1 <;> omega
  let delta := l-(2*n-2)
  have hd : 2 ≤ delta := by dsimp [delta]; omega
  have hl : l=2*n-2+delta := by dsimp [delta]; omega
  let H := (restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)
  have hout (u : ℕ) (hu : 0 < u) (hs : 2*n-2+u ∈ restrictedSumset C)
      (hT : u ∉ C.image (fun x => delta+x)) : 2*n-2+u ∈ H :=
    outside_offset_mem C (2*n-2) l delta u hl hu hs hT
  have hp (u v : ℕ) (hu : 2*n-2+u ∈ H) (hv : 2*n-2+v ∈ H) (hne : u ≠ v) : 2 ≤ H.card := by
    have hh := Finset.one_lt_card.mpr ⟨_,hu,_,hv,by omega⟩
    omega
  change 2 ≤ H.card
  by_cases hd2 : delta=2
  · apply hp 4 6 (hout 4 (by decide) hs4 ?_) (hout 6 (by decide) hs6 ?_) (by decide)
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=4 := by omega
      exact h4 (he ▸ hx)
  by_cases hd3 : delta=3
  · apply hp 2 5 (hout 2 (by decide) hs2 ?_) (hout 5 (by decide) hs5 ?_) (by decide)
    · intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
  by_cases hd4 : delta=4
  · apply hp 2 6 (hout 2 (by decide) hs2 ?_) (hout 6 (by decide) hs6 ?_) (by decide)
    · intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
  · apply hp 2 4 (hout 2 (by decide) hs2 ?_) (hout 4 (by decide) hs4 ?_) (by decide)
    all_goals intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega

def unique_outside_missing (C : Finset ℕ) (N l s z : ℕ)
    (hcard : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun x => N<x)).card ≤ 1)
    (hs : s ∈ restrictedSumset C) (hsN : N<s) (hsl : s<l)
    (hzN : N<z) (hz : z ≠ s) (hzout : z ∉ C.image (fun x => l+x)) :
    z ∉ restrictedSumset C := by
  intro hzS
  have hsout : s ∉ C.image (fun x => l+x) := by
    intro hh; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hh; omega
  have htwo := Finset.one_lt_card.mpr ⟨s,Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hs,hsout⟩,hsN⟩,z,Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hzS,hzout⟩,hzN⟩,hz.symm⟩
  change 1 < ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun x => N<x)).card at htwo
  omega

def tail_count (C : Finset ℕ) (n N p : ℕ) (hc : C.card=n) (hp : 0 < p)
    (hpN : p ≤ N) (hbound : ∀ x ∈ C, x ≤ N) :
    (C ∩ Finset.Icc p N).card + (C ∩ Finset.Icc 0 (p-1)).card = n := by
  have hfull : C ∩ Finset.Icc 0 N=C := Finset.inter_eq_left.mpr (by
    intro x hx; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,hbound x hx⟩)
  have hh := prefix_split C (p-1) N (by omega)
  have he : p-1+1=p := by omega
  rw [he,hfull,hc] at hh
  omega

def exceptional_even_sums (C : Finset ℕ) (n : ℕ) (hn : 8 ≤ n)
    (hprog : ∀ x, 5 ≤ x → x ≤ n+1 → x%2=(n+1)%2 → x ∈ C) :
    ∀ d, 14 ≤ d → d ≤ 2*n-2 → d%2=0 → d ∈ restrictedSumset C := by
  intro d hd hdN heven
  let b := d/2+1+(d/2+n)%2
  let a := d-b
  have hab : 5 ≤ a ∧ a<b ∧ b ≤ n+1 ∧ a%2=(n+1)%2 ∧ b%2=(n+1)%2 ∧ a+b=d := by
    dsimp [a,b]
    omega
  have ha := hprog a hab.1 (by omega) hab.2.2.2.1
  have hb := hprog b (by omega) hab.2.2.1 hab.2.2.2.2.1
  exact hab.2.2.2.2.2 ▸ add_mem_restrictedSumset ha hb (by omega)

-- The difficult two-hole case in Lemma 33, with the first high sum present.

def exceptional_two_holes_present (C : Finset ℕ) (n l : ℕ) (hn : 8 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (hfirst : 2*n-1 ∈ restrictedSumset C)
    (hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)).card ≤ 1) :
    ∀ d, 14 ≤ d → d ≤ 2*n-2 → d%2=0 → d ∈ restrictedSumset C := by
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  have h4 : 4 ∉ C := by rw [hm 4 (by decide)]; decide
  have h3 : 3 ∈ C := (hm 3 (by decide)).mpr (by decide)
  have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
  let N := 2*n-2
  have hmiss (u : ℕ) (hu : 2 ≤ u) (hT : N+u ∉ C.image (fun x => l+x)) :
      N+u ∉ restrictedSumset C := by
    apply unique_outside_missing C N l (2*n-1) (N+u) hout hfirst
      (by dsimp [N]; omega) (by omega) (by omega) (by dsimp [N]; omega) hT
  have hlower (p M : ℕ) (hp : p=3 ∨ p=5) (hM : 2*n-3 ≤ M) (hpM : p ≤ M) :
      (C ∩ Finset.Icc p M).card = n-(if p=3 then 2 else 3) := by
    have hlow : C ∩ Finset.Icc 0 (p-1) = if p=3 then {0,1} else {0,1,3} := by
      rcases hp with rfl | rfl
      · rw [← prefix_prefix C 7 2 (by decide),hprefix]; decide
      · rw [← prefix_prefix C 7 4 (by decide),hprefix]; decide
    have hh := tail_count C n M p hc (by omega) hpM (by intro x hx; have := hbound x hx; omega)
    rw [hlow] at hh
    rcases hp with rfl | rfl <;> norm_num at hh ⊢ <;> omega
  have hcase (hL : N+4 ≤ l) : False := by
    have hm2 := hmiss 2 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hm3 := hmiss 3 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hc3 := hlower 3 N (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hr := interval_reflection C 3 (N+3) (by dsimp [N]; omega) hm3 (by
      have he : N+3-3=N := by omega
      rw [he,Nat.card_Icc,hc3]
      dsimp [N]; omega)
    have hN1 : N-1 ∉ C := by
      intro hh
      have hs := add_mem_restrictedSumset h3 hh (by dsimp [N]; omega)
      apply hm2
      convert hs using 1 <;> dsimp [N] <;> omega
    have hh := (hr.1 4 (by decide) (by dsimp [N]; omega)).1
    have he : N+3-4=N-1 := by omega
    rw [he] at hh
    exact h4 (hh.resolve_right hN1)
  have hl3 : l ≤ N+3 := by by_contra hh; exact hcase (by omega)
  have hcase3 (hL : l=N+3) : False := by
    have hm2 := hmiss 2 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hm5 := hmiss 5 (by decide) (by
      intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx))
    have hc3 := hlower 3 (N-1) (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hr := interval_reflection C 3 (N+2) (by dsimp [N]; omega) hm2 (by
      have he : N+2-3=N-1 := by omega
      rw [he,Nat.card_Icc,hc3]
      dsimp [N]; omega)
    have hN2 : N-2 ∉ C := by
      intro hh
      have hs := add_mem_restrictedSumset h7 hh (by dsimp [N]; omega)
      apply hm5
      convert hs using 1 <;> dsimp [N] <;> omega
    have hh := (hr.1 4 (by decide) (by dsimp [N]; omega)).1
    have he : N+2-4=N-2 := by omega
    rw [he] at hh
    exact h4 (hh.resolve_right hN2)
  have hL : l=N+2 := by
    have hh : l ≠ N+3 := hcase3
    dsimp [N] at *
    omega
  have hm4 := hmiss 4 (by decide) (by
    intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
    have he : x=2 := by omega
    exact h2 (he ▸ hx))
  have hm6 := hmiss 6 (by decide) (by
    intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
    have he : x=4 := by omega
    exact h4 (he ▸ hx))
  have hc5 := hlower 5 (N-1) (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hr := interval_reflection C 5 (N+4) (by dsimp [N]; omega) hm4 (by
    have he : N+4-5=N-1 := by omega
    rw [he,Nat.card_Icc,hc5]
    dsimp [N]; omega)
  have hmid : n+1 ∈ C :=
    ((hr.1 (n+1) (by omega) (by dsimp [N]; omega)).2.mpr (by dsimp [N]; omega)).1
  have hprog : ∀ d x, n+1-x=d → 5 ≤ x → x ≤ n+1 → x%2=(n+1)%2 → x ∈ C := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hd hx hxN hpar
      by_cases he : x=n+1
      · exact he ▸ hmid
      have hx2 : x+2 ≤ n+1 := by omega
      have hxc := ih (n+1-(x+2)) (by omega) (x+2) rfl (by omega) hx2 (by omega)
      have hy : N+4-x ∉ C := by
        intro hh
        have hs := add_mem_restrictedSumset hxc hh (by dsimp [N]; omega)
        apply hm6
        convert hs using 1 <;> dsimp [N] <;> omega
      exact ((hr.1 x hx (by dsimp [N]; omega)).1).resolve_right hy
  exact exceptional_even_sums C n hn (fun x hx hxN hp => hprog (n+1-x) x rfl hx hxN hp)

def exceptional_patterns (b delta : ℕ) (P E Y : Finset ℕ)
    (hb : b=14 ∨ b=16 ∨ b=18 ∨ b=20 ∨ b=22)
    (hY : Y ⊆ Finset.Icc 2 (b/2-1))
    (hP : P={0,1,b/2} ∪ Y ∪ ((Finset.Icc 2 (b/2-1) \ Y).image (fun x => b-x)))
    (hdense : ∀ t ∈ Finset.range (b+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card)
    (hprefix : P ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (hholes : (Finset.Icc 1 b \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (b+1))
    (hE : E ⊆ Finset.Icc 1 b \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    b=14 ∧ delta=2 ∧ P={0,1,3,5,6,7,10,12} ∧ (E={4,11} ∨ E={6,11}) := by
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · have hh := patterns_of_checks 14 0 2 rows_0_14 (by decide)
      checks_0_14.1 checks_0_14.2 delta P E Y hY hP hdense hprefix hholes hd hEc hs
    have hm : 14 = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11}) := hh.2
    exact ⟨hm.1, hh.1, hm.2⟩
  · have hh := patterns_of_checks 16 0 2 rows_0_16 (by decide)
      checks_0_16.1 checks_0_16.2 delta P E Y hY hP hdense hprefix hholes hd hEc hs
    have hm : 16 = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11}) := hh.2
    exact ⟨hm.1, hh.1, hm.2⟩
  · have hh := patterns_of_checks 18 0 2 rows_0_18 (by decide)
      checks_0_18.1 checks_0_18.2 delta P E Y hY hP hdense hprefix hholes hd hEc hs
    have hm : 18 = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11}) := hh.2
    exact ⟨hm.1, hh.1, hm.2⟩
  · have hh := patterns_of_checks 20 0 2 rows_0_20 (by decide)
      checks_0_20.1 checks_0_20.2 delta P E Y hY hP hdense hprefix hholes hd hEc hs
    have hm : 20 = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11}) := hh.2
    exact ⟨hm.1, hh.1, hm.2⟩
  · have hh := patterns_of_checks 22 0 2 rows_0_22 (by decide)
      checks_0_22.1 checks_0_22.2 delta P E Y hY hP hdense hprefix hholes hd hEc hs
    have hm : 22 = 14 ∧ P = {0,1,3,5,6,7,10,12} ∧ (E = {4,11} ∨ E = {6,11}) := hh.2
    exact ⟨hm.1, hh.1, hm.2⟩

def doubling_card_bound_fourteen (B : Finset ℕ) (b : ℕ) (hne : B.Nonempty)
    (hb : ∀ x ∈ B, 14 ≤ x ∧ x ≤ b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x<y → 2*x+2 ≤ y) :
    2^(B.card+3) ≤ b+2 := by
  have main : ∀ c, ∀ D : Finset ℕ, D.card=c → D.Nonempty → ∀ z,
      (∀ x ∈ D, 14 ≤ x ∧ x ≤ z) →
      (∀ x ∈ D, ∀ y ∈ D, x<y → 2*x+2 ≤ y) → 2^(c+3) ≤ z+2 := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro D hc hD z hz hspace
      let m := D.max' hD
      have hm : m ∈ D := D.max'_mem hD
      have hmz := hz m hm
      have hec := Finset.card_erase_of_mem hm
      have hcpos : 0 < c := by simpa only [hc] using Finset.card_pos.mpr hD
      by_cases hc1 : c=1
      · rw [hc1]
        norm_num
        omega
      · have hEn : (D.erase m).Nonempty := Finset.card_pos.mp (by omega)
        have hrec := ih (D.erase m).card (by omega) (D.erase m) rfl hEn ((m-2)/2) (by
          intro x hx
          have hxD := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hstep := hspace x hxD m hm (by omega)
          exact ⟨(hz x hxD).1,by omega⟩) (by
          intro x hx y hy hxy
          exact hspace x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        have hpow : 2^(c+3)=2*2^((D.erase m).card+3) := by
          have he : c+3=((D.erase m).card+3)+1 := by omega
          rw [he,pow_succ]
          omega
        rw [hpow]
        omega
  exact main B.card B rfl hne b hb hs

set_option maxHeartbeats 2000000 in
def exceptional_many_holes (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ Finset.Icc 0 t).card)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (heq : (restrictedSumset (insert l C)).card ≤ 3*n-3)
    (hmany : 3 ≤ (Finset.Icc 1 (2*n-2) \ restrictedSumset C).card) : False := by
  classical
  let B := Finset.Icc 1 (2 * n - 2) \ restrictedSumset C
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + B.card = 2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 1  ≤  B.card := by omega
  have hBc : 3  ≤  B.card := hmany
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x  ≤  2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
    have hi := Finset.mem_Icc.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let F := B.erase d
  have hFc : F.card = B.card - 1 := Finset.card_erase_of_mem hdB
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let b := F.max' hFne
  have hbF : b ∈ F := F.max'_mem hFne
  have hbB : b ∈ B := Finset.mem_of_mem_erase hbF
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := Finset.ne_of_mem_erase hbF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hdinfo := prefix_missing C (2 * n - 2) d h0 hdense hdi.1 hdi.2.1 hdi.2.2
  have hbdspace := missing_spacing C (2 * n - 2) b d h0 hdense hbi.1 hbd hdi.2.1 hbi.2.2 hdi.2.2
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hbound := density_support C n (by omega) hc hdense
  let delta := l - (2 * n - 2)
  have hdelta : 2  ≤  delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hnoadj (u : ℕ) (hu : 1  ≤  u) (hub : u+1 ≤ b)
      (hm1 : 2*n-2+u ∉ restrictedSumset C)
      (hm2 : 2*n-2+u+1 ∉ restrictedSumset C) : False := by
    have hcb := Finset.card_erase_of_mem hbF
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase b).card)
    have haF := Finset.mem_of_mem_erase ha
    have hai := hB a (Finset.mem_of_mem_erase haF)
    have hab : a<b := by
      have hle := F.le_max' a haF
      have hne := Finset.ne_of_mem_erase ha
      omega
    exact no_adjacent C n a b d u (by omega) h0 hdense hai.1 hab hbd hdi.2.1 hu hub
      hai.2.2 hbi.2.2 hdi.2.2 hm1 hm2
  have hspacing : ∀ u v, 1  ≤  u → u < v → v  ≤  b →
      2 * n - 2 + u ∉ restrictedSumset C → 2 * n - 2 + v ∉ restrictedSumset C → u + 3  ≤  v := by
    intro u v hu huv hvb huM hvM
    by_contra hh
    have hv : v = u + 1 ∨ v = u + 2 := by omega
    rcases hv with rfl | rfl
    · exact hnoadj u hu hvb huM (by simpa only [Nat.add_assoc] using hvM)
    · exact no_distance_two C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hvb
        hbi.2.2 hdi.2.2 huM (by simpa only [Nat.add_assoc] using hvM)
  have hhigh := high_count_of_spacing C (2 * n - 2) b hspacing
  have hthree := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + B.card + 3 at hthree
  have hsmall : b/6 ≤ B.card := by omega
  have h2miss : 2 ∉ restrictedSumset C := by
    rw [← restricted_prefix C 7 2 (by decide),hprefix]
    decide
  have h2B : 2 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),h2miss⟩
  have hdlarge : 14 ≤ d := by
    by_contra hh
    have hd2 : d ≠ 2 := by
      intro he
      have hb2 := B.le_max' b hbB
      have hbinfo := prefix_missing C (2*n-2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
      omega
    have hcov := exceptional_low_coverage C (by
      intro x hx
      exact (Finset.mem_inter.mp (hprefix.symm ▸ hx)).1)
    exact hdi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hd2⟩))
  have h2F : 2 ∈ F := Finset.mem_erase.mpr ⟨by omega,h2B⟩
  have hFc2 := Finset.card_erase_of_mem h2F
  have hpow : 2^(B.card+1) ≤ b+2 := by
    have hp := doubling_card_bound_fourteen (F.erase 2) b (Finset.card_pos.mp (by omega)) (by
      intro x hx
      have hxF := Finset.mem_of_mem_erase hx
      have hxi := hB x (Finset.mem_of_mem_erase hxF)
      have hx2 := Finset.ne_of_mem_erase hx
      have hx14 : 14 ≤ x := by
        by_contra hh
        have hcov := exceptional_low_coverage C (by
          intro z hz
          exact (Finset.mem_inter.mp (hprefix.symm ▸ hz)).1)
        exact hxi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hx2⟩))
      exact ⟨hx14,F.le_max' x hxF⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hyi := hB y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      exact missing_spacing C (2*n-2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : (F.erase 2).card+3=B.card+1 := by omega
    rwa [he] at hp
  have hh3 : B.card=3 := by
    by_contra hh
    have hp := power_linear (B.card+1) (by omega)
    omega
  have hnum : b=14 ∨ b=16 ∨ b=18 ∨ b=20 ∨ b=22 := by
    rw [hh3] at hpow hsmall
    norm_num at hpow
    have heven := hbinfo.1
    omega
  have hb14 : 14 ≤ b := by omega
  have hdeltaHi : delta  ≤  b + 1 := by
    by_contra hh
    let D := (Finset.Icc 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
    have he : D \ C.image (fun x => delta + x) = D := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
      intro ht
      have hui := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega
    have hout := offset_outside_card C D (2 * n - 2) l delta hleq (by
      intro u hu
      obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_Icc.mp huI).1, huS⟩)
    rw [he] at hout
    change D.card  ≤  H.card at hout
    change 2 * b / 3  ≤  D.card at hhigh
    omega
  let P := C ∩ Finset.Icc 0 b
  let Q := Finset.Icc 1 b \ P.image (fun x => delta + x)
  let E := Q.filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hQ (u : ℕ) (hu : u ∈ Q) : 1  ≤  u ∧ u  ≤  b ∧ u ∉ C.image (fun x => delta + x) := by
    obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := Finset.mem_Icc.mp huI
    refine ⟨hi.1, hi.2, ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    have hxP : x ∈ P := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
    exact huT (Finset.mem_image.mpr ⟨x, hxP, he⟩)
  have hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ H := by
    intro u hu
    obtain ⟨huQ, huS⟩ := Finset.mem_filter.mp hu
    have hi := hQ u huQ
    exact outside_offset_mem C (2 * n - 2) l delta u hleq hi.1 huS hi.2.2
  have hEc : E.card  ≤  2 := by
    have hh := Finset.card_le_card_of_injOn (fun u => 2 * n - 2 + u) hEout (by
      intro x hx y hy he
      change 2 * n - 2 + x = 2 * n - 2 + y at he
      omega)
    omega
  have hEmissing (u : ℕ) (hu : u ∈ Q \ E) : 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huQ, huE⟩ := Finset.mem_sdiff.mp hu
    exact fun hs => huE (Finset.mem_filter.mpr ⟨huQ, hs⟩)
  have hF : F = Finset.Icc 1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (Finset.mem_of_mem_erase hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, F.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
      have hi := Finset.mem_Icc.mp hxI
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  have hform := reflected_prefix C b (by omega) hbinfo.1 h0 h1 hbinfo.2.2.1 hbinfo.2.2.2.2
  have hpat := exceptional_patterns b delta P E (C ∩ Finset.Icc 2 (b/2-1)) hnum
    Finset.inter_subset_right hform (by
      intro t ht
      rw [prefix_prefix C b t (by have := Finset.mem_range.mp ht; omega)]
      exact hdense t (by have := Finset.mem_range.mp ht; omega))
    (by change (C ∩ Finset.Icc 0 b) ∩ Finset.Icc 0 7=_
        rw [prefix_prefix C b 7 (by omega)]
        exact hprefix)
    (by rw [prefix_holes,← hF]; omega)
    (Finset.mem_Icc.mpr ⟨hdelta,hdeltaHi⟩) (Finset.filter_subset _ _) hEc (by
      intro x hx y hy hxy
      have hxi := hQ x (Finset.mem_sdiff.mp hx).1
      have hyi := hQ y (Finset.mem_sdiff.mp hy).1
      exact hspacing x y hxi.1 hxy hyi.2.1 (hEmissing x hx) (hEmissing y hy))
  have hmissing (u : ℕ) (hu : u ∈ (Finset.Icc 1 14 \ ({0,1,3,5,6,7,10,12} : Finset ℕ).image (fun x => 2+x)) \ E) :
      2*n-2+u ∉ restrictedSumset C := by
    apply hEmissing u
    change u ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E
    rwa [hpat.1,hpat.2.1,hpat.2.2.1]
  have hfirst : 2*n-1 ∉ restrictedSumset C := by
    have hh : 2*n-2+1 ∉ restrictedSumset C := hmissing 1 (by
      rcases hpat.2.2.2 with he | he <;> rw [he] <;> decide)
    have he : 2*n-2+1=2*n-1 := by omega
    rwa [he] at hh
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  rcases hpat.2.2.2 with he | he
  · have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
    have hs := hmissing 6 (by rw [he]; decide)
    have hh := high_descent C n 6 7 (by omega) hc hbound hfirst hs h7
      (by decide) (by omega) (by omega)
    exact h2 hh
  · have h5 : 5 ∈ C := (hm 5 (by decide)).mpr (by decide)
    have hs := hmissing 4 (by rw [he]; decide)
    have hh := high_descent C n 4 5 (by omega) hc hbound hfirst hs h5
      (by decide) (by omega) (by omega)
    exact h2 hh

def lemma33 (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ Finset.Icc 0 t).card)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7}) :
    3*(n+1)-5  ≤  (restrictedSumset (insert l C)).card := by
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h0 : 0 ∈ C := (hm 0 (by decide)).mpr (by decide)
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  have h4 : 4 ∉ C := by rw [hm 4 (by decide)]; decide
  have h3 : 3 ∈ C := (hm 3 (by decide)).mpr (by decide)
  have h5 : 5 ∈ C := (hm 5 (by decide)).mpr (by decide)
  have h6 : 6 ∈ C := (hm 6 (by decide)).mpr (by decide)
  have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
  have hbound := density_support C n (by omega) hc hdense
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  let B := Finset.Icc 1 (2*n-2) \ restrictedSumset C
  by_cases hone : B.card ≤ 1
  · exact lemma33_one_hole C n l hn hc hNl hbound h2 h3 h5 hone
  by_contra hbad
  have heq : (restrictedSumset (insert l C)).card ≤ 3*n-3 := by omega
  by_cases hmany : 3 ≤ B.card
  · exact exceptional_many_holes C n l hn hc h0 hl hNl hdense hprefix heq hmany
  have hBc : B.card=2 := by omega
  have hcount := outside_partition_count C (2*n-2) l hl (by omega)
  have hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)).card ≤ 1 := by
    change (restrictedSumset (insert l C)).card+B.card = _ at hcount
    omega
  have hcov := exceptional_low_coverage C (by
    intro x hx
    exact (Finset.mem_inter.mp (hprefix.symm ▸ hx)).1)
  have hB (x : ℕ) (hx : x ∈ B) : 1 ≤ x ∧ x ≤ 2*n-2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI,hxS⟩ := Finset.mem_sdiff.mp hx
    exact ⟨(Finset.mem_Icc.mp hxI).1,(Finset.mem_Icc.mp hxI).2,hxS⟩
  have hlarge (x : ℕ) (hx : x ∈ B) (hx2 : x ≠ 2) : 14 ≤ x := by
    have hi := hB x hx
    by_contra hh
    exact hi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hx2⟩))
  have hn8 : 8 ≤ n := by
    by_contra hh
    have hsub : B ⊆ {2} := by
      intro x hx
      have hi := hB x hx
      by_contra hx2
      have h14 := hlarge x hx (by simpa using hx2)
      omega
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton,hBc] at hh
    omega
  by_cases hfirst : 2*n-1 ∈ restrictedSumset C
  · have heven := exceptional_two_holes_present C n l hn8 hc hNl hbound hprefix hfirst hout
    have hsub : B ⊆ {2} := by
      intro x hx
      by_contra hx2
      have hi := hB x hx
      have h14 := hlarge x hx (by simpa using hx2)
      have hp := prefix_missing C (2*n-2) x h0 hdense (by omega) hi.2.1 hi.2.2
      exact hi.2.2 (heven x h14 hi.2.1 hp.1)
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton,hBc] at hh
    omega
  · have hh := exceptional_high_two C n l hn hc hNl hbound hfirst h2 h4 h3 h5 h6 h7
    omega

end H4Density

namespace H4Density

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

-- The exact adjacent-missing classification in Lemma 30(5).
end H4Density


namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

-- Theorems 32 and 34: the common choice of suffix, including the repair at seven.
def seven_suffix_repair (k t : ℕ) (hk : 14  ≤  k) (ht : 5  ≤  t) (htk : t+2  ≤  k) :
    let i := if k-t+2=7 then t-3 else t-2
    0  <  i ∧ i < t ∧ 4 ≤ k-i ∧ k-i < k ∧ k-i ≠ 7 ∧
      (t+1-i=3 ∨ t+1-i=4) ∧
      (k-t+2=7 → k-i=8) := by
  dsimp only
  split_ifs <;> omega

-- Equation (32.1), valid for both suffix choices.
def suffix_diameter (k i l ai : ℕ) (hi : i < k) (hl : 2*k ≤ l+2)
    (hai : ai < 2*i) : 2*(k-i)-1  ≤  l-ai := by omega

def restricted_card_le_choose (X : Finset ℕ) :
    (restrictedSumset X).card  ≤  X.card.choose 2 := by
  have hsub : restrictedSumset X ⊆ (X.powersetCard 2).image (fun Y => Y.sum id) := by
    intro s hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    refine Finset.mem_image.mpr ⟨{a,b},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨ha,hb⟩
    · simp [hn]
    · simp [hn]
  have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  simpa only [Finset.card_powersetCard] using hh

-- The overlap calculation used at the end of both seed theorems.
def seed_gluing (A : Finset ℕ) (u v : ℕ) (huv : u ≤ v)
    (hp : 3  ≤  (A.filter (fun a => a ≤ v)).card)
    (hq : 4  ≤  (A.filter (fun a => u ≤ a)).card)
    (hoverlap : (A.filter (fun a => u ≤ a ∧ a ≤ v)).card=3 ∨
      (A.filter (fun a => u ≤ a ∧ a ≤ v)).card=4)
    (hP : 3*(A.filter (fun a => a ≤ v)).card-6  ≤ 
      (restrictedSumset (A.filter (fun a => a ≤ v))).card)
    (hQ : 3*(A.filter (fun a => u ≤ a)).card-7  ≤ 
      (restrictedSumset (A.filter (fun a => u ≤ a))).card) :
    3*A.card-7  ≤  (restrictedSumset A).card := by
  let P := A.filter (fun a => a ≤ v)
  let Q := A.filter (fun a => u ≤ a)
  let I := A.filter (fun a => u ≤ a ∧ a ≤ v)
  have hunion : P ∪ Q=A := by
    ext a
    simp only [P,Q,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
    · intro ha
      by_cases h : a ≤ v
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,by omega⟩
  have hinter : P ∩ Q=I := by
    ext a
    simp only [P,Q,I,Finset.mem_inter,Finset.mem_filter]
    tauto
  have hc := Finset.card_union_add_card_inter P Q
  rw [hunion,hinter] at hc
  have hcount := H4Overlap.overlap_count A u v
  have hI := restricted_card_le_choose I
  change (restrictedSumset P).card+(restrictedSumset Q).card  ≤ 
    (restrictedSumset A).card+(restrictedSumset I).card at hcount
  change 3*P.card-6  ≤  (restrictedSumset P).card at hP
  change 3*Q.card-7  ≤  (restrictedSumset Q).card at hQ
  change 3 ≤ P.card at hp
  change 4 ≤ Q.card at hq
  change I.card=3 ∨ I.card=4 at hoverlap
  have hthree : Nat.choose 3 2=3 := by decide
  have hfour : Nat.choose 4 2=6 := by decide
  rcases hoverlap with hs | hs <;> rw [hs] at hI hc <;> simp only [hthree,hfour] at hI <;> omega

-- All suffix invocations have an explicit smaller-cardinality assumption.
def generated_suffix_bound (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7  ≤  (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (a : ℕ → ℕ)
    (hn : 4 ≤ X.card) (hnk : X.card < k) (hseven : X.card ≠ 7)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ z ∈ X, z ≤ d) (hg : X.gcd id=1)
    (hA : X=(Finset.range X.card).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i < j → j < X.card → a i < a j)
    (hgen : ∀ z ∈ X, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (X.erase 0))
    (hdiam : 2*X.card-2 ≤ d) : 3*X.card-7  ≤  (restrictedSumset X).card := by
  by_cases hbig : 8 ≤ X.card
  · exact H4Induction.usable_induction k hH1 hH2 hH3 SmallerH4 X d hbig hnk h0 hd hb hg (by omega)
  · have hsmall : X.card=4 ∨ X.card=5 ∨ X.card=6 := by omega
    have hmax : d ≤ X.sup id := Finset.le_sup (f := id) hd
    exact H4SmallSuffix.lemma29 X a X.card hsmall rfl hA hzero hstrict hg hgen (by omega)

-- Equation (34.1), separating the exceptional density input from the endpoint count.
def exceptional_prefix_gain (P : Finset ℕ) (t : ℕ) (ht : 7 ≤ t)
    (h0 : 0 ∈ P) (hmin : ∀ a ∈ P.erase 0, 2 ≤ a)
    (hexposed : (P.erase 0 \ restrictedSumset (P.erase 0)).card=2)
    (hB : 3*t-5  ≤  (restrictedSumset ((P.erase 0).image (fun a => a-2))).card) :
    3*(t+1)-6  ≤  (restrictedSumset P).card := by
  have hc := normalized_left_count P 2 h0 hmin
  rw [hexposed] at hc
  omega

end H4Seeds

namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

def index_le_iff (a : ℕ → ℕ) (k i j : ℕ)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hi : i < k) (hj : j < k) :
    a i ≤ a j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hh
    have := hs j i (by omega) hi
    omega
  · intro h
    rcases eq_or_lt_of_le h with rfl | h
    · omega
    · exact (hs i j h hj).le

def indexed_card (a : ℕ → ℕ) (k : ℕ) (J : Finset ℕ)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hJ : ∀ j ∈ J, j < k) :
    (J.image a).card=J.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  have h1 := (index_le_iff a k i j hs (hJ i hi) (hJ j hj)).mp he.le
  have h2 := (index_le_iff a k j i hs (hJ j hj) (hJ i hi)).mp he.ge
  omega

def indexed_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (ht : t < k) :
    A.filter (fun x => x ≤ a t)=(Finset.range (t+1)).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hle⟩
    rw [hA] at hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact ⟨i,Finset.mem_range.mpr (by have := (index_le_iff a k i t hs hi ht).mp hle; omega),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hi := Finset.mem_range.mp hi
    refine ⟨?_,(index_le_iff a k i t hs (by omega) ht).mpr (by omega)⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_suffix (A : Finset ℕ) (a : ℕ → ℕ) (k i : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (hi : i < k) :
    A.filter (fun x => a i ≤ x)=(Finset.Icc i (k-1)).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hle⟩
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    exact ⟨j,Finset.mem_Icc.mpr ⟨(index_le_iff a k i j hs hi hj).mp hle,by omega⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨?_,(index_le_iff a k i j hs hi (by omega)).mpr hj.1⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_overlap (A : Finset ℕ) (a : ℕ → ℕ) (k i t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hit : i ≤ t) (ht : t < k) :
    A.filter (fun x => a i ≤ x ∧ x ≤ a t)=(Finset.Icc i t).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hlo,hhi⟩
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    exact ⟨j,Finset.mem_Icc.mpr ⟨(index_le_iff a k i j hs (by omega) hj).mp hlo,
      (index_le_iff a k j t hs hj ht).mp hhi⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨?_,(index_le_iff a k i j hs (by omega) (by omega)).mpr hj.1,
      (index_le_iff a k j t hs (by omega) ht).mpr hj.2⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_reflected_suffix (A : Finset ℕ) (a : ℕ → ℕ) (k i l : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hi : i < k) (hlast : a (k-1)=l) :
    ((A.filter (fun x => a i ≤ x)).image (fun x => l-x)) =
      (Finset.range (k-i)).image (fun j => l-a (k-1-j)) := by
  rw [indexed_suffix A a k i hA hs hi,Finset.image_image]
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨k-1-j,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-j)=j := by omega
    simp only [he,Function.comp_apply]
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_range.mp hj
    exact ⟨k-1-j,Finset.mem_Icc.mpr (by omega),rfl⟩

end H4Seeds

namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

-- The common unbounded suffix argument in Theorems 32 and 34.
set_option maxHeartbeats 2000000 in
def seed_cut_bound (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l t : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (ht : 5 ≤ t) (htk : t+2 ≤ k) (hlow : ∀ j, 2 ≤ j → j < t → a j < 2*j)
    (hprefix : 3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card)
    (hgen : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  let i := if k-t+2=7 then t-3 else t-2
  have hi := seven_suffix_repair k t hk ht htk
  change 0  <  i ∧ i < t ∧ 4 ≤ k-i ∧ k-i < k ∧ k-i ≠ 7 ∧
    (t+1-i=3 ∨ t+1-i=4) ∧ (k-t+2=7 → k-i=8) at hi
  have hi2 : i ≤ k-3 := by omega
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ x ∈ A, x ≤ l := by
    intro x hx
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have h0 : 0 ∈ A := hzero ▸ ha 0 (by omega)
  have hl : l ∈ A := hlast ▸ ha (k-1) (by omega)
  let P := A.filter (fun x => x ≤ a t)
  let Q := A.filter (fun x => a i ≤ x)
  let X := Q.image (fun x => l-x)
  let d := l-a i
  let R := A.image (fun x => l-x)
  have hPc : P.card=t+1 := by
    change (A.filter (fun x => x ≤ a t)).card=t+1
    rw [indexed_prefix A a k t hA hs (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range]
  have hQc : Q.card=k-i := by
    change (A.filter (fun x => a i ≤ x)).card=k-i
    rw [indexed_suffix A a k i hA hs (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_Icc.mp hj; omega),Nat.card_Icc]
    omega
  have hXc : X.card=k-i := by
    rw [reflect_card Q l (by intro x hx; exact hbound x (Finset.mem_filter.mp hx).1),hQc]
  have hX : X=R.filter (fun x => x ≤ d) := by
    ext x
    simp only [X,Q,R,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,⟨hz,hzi⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by dsimp [d]; omega⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzi⟩
      have hzl := hbound z hz
      have hil := hbound (a i) (ha i (by omega))
      exact ⟨z,⟨hz,by dsimp [d] at hzi; omega⟩,rfl⟩
  have hxR : l-a (k-2) ∈ R := Finset.mem_image.mpr ⟨a (k-2),ha (k-2) (by omega),rfl⟩
  have hyR : l-a (k-3) ∈ R := Finset.mem_image.mpr ⟨a (k-3),ha (k-3) (by omega),rfl⟩
  have hxD : l-a (k-2) ≤ d := by
    have hh := (index_le_iff a k i (k-2) hs (by omega) (by omega)).mpr (by omega)
    dsimp [d]; omega
  have hyD : l-a (k-3) ≤ d := by
    have hh := (index_le_iff a k i (k-3) hs (by omega) (by omega)).mpr hi2
    dsimp [d]; omega
  have hXg : X.gcd id=1 := by
    rw [hX,generated_prefix_gcd R (l-a (k-2)) (l-a (k-3)) d hxR hyR hxD hyD hgen]
    exact (reflect_gcd A l h0 hl hbound).trans hg
  have hX0 : 0 ∈ X := by
    have hil := hbound (a i) (ha i (by omega))
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hil⟩,by omega⟩
  have hXd : d ∈ X := Finset.mem_image.mpr ⟨a i,Finset.mem_filter.mpr ⟨ha i (by omega),by omega⟩,rfl⟩
  have hXbound : ∀ x ∈ X, x ≤ d := by
    intro x hx
    rw [hX] at hx
    exact (Finset.mem_filter.mp hx).2
  let b := fun j => l-a (k-1-j)
  have hbimage : X=(Finset.range X.card).image b := by
    rw [hXc]
    exact indexed_reflected_suffix A a k i l hA hs (by omega) hlast
  have hbzero : b 0=0 := by dsimp [b]; rw [hlast]; omega
  have hbstrict : ∀ u v, u < v → v < X.card → b u < b v := by
    intro u v huv hv
    rw [hXc] at hv
    have hh := hs (k-1-v) (k-1-u) (by omega) (by omega)
    have hbu := hbound (a (k-1-u)) (ha (k-1-u) (by omega))
    dsimp [b]
    omega
  have hbgen : ∀ z ∈ X, z ≠ 0 → z ≠ b 1 → z ≠ b 2 → z ∈ restrictedSumset (X.erase 0) := by
    rw [hX]
    have he1 : k-1-1=k-2 := by omega
    have he2 : k-1-2=k-3 := by omega
    simpa only [b,he1,he2] using generated_prefix R (l-a (k-2)) (l-a (k-3)) d hgen
  have hdiam : 2*X.card-2 ≤ d := by
    have hh := suffix_diameter k i l (a i) (by omega) hlarge (hlow i (by dsimp [i]; split_ifs <;> omega) hi.2.1)
    rw [hXc]
    omega
  have hXsum := generated_suffix_bound k hH1 hH2 hH3 SmallerH4 X d b
    (by omega) (by omega) (by omega) hX0 hXd hXbound hXg hbimage hbzero hbstrict hbgen hdiam
  have hQsum : 3*Q.card-7 ≤ (restrictedSumset Q).card := by
    have he := reflect_sum_card Q l (by intro x hx; exact hbound x (Finset.mem_filter.mp hx).1)
    change (restrictedSumset X).card=(restrictedSumset Q).card at he
    rw [he,hXc,← hQc] at hXsum
    exact hXsum
  have hIc : (A.filter (fun x => a i ≤ x ∧ x ≤ a t)).card=t+1-i := by
    rw [indexed_overlap A a k i t hA hs (by omega) (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_Icc.mp hj; omega),Nat.card_Icc]
  have hglue := seed_gluing A (a i) (a t)
    ((index_le_iff a k i t hs (by omega) (by omega)).mpr (by omega))
    (by change 3 ≤ P.card; omega) (by change 4 ≤ Q.card; omega)
    (by rw [hIc]; exact hi.2.2.2.2.2.1)
    (by change 3*P.card-6 ≤ _; rw [hPc]; exact hprefix) hQsum
  rwa [hc] at hglue

end H4Seeds

namespace H4Seeds

-- The least index used in both seed proofs. The start index is one or two.
def first_density_failure (a : ℕ → ℕ) (k r m : ℕ)
    (hrm : r  ≤  m) (hmk : m ≤ k-2)
    (hinitial : ∀ i, r ≤ i → i < m → a i < 2*i)
    (hsecond : 2*(k-2) ≤ a (k-2)) :
    ∃ t, m ≤ t ∧ t ≤ k-2 ∧ 2*t ≤ a t ∧ ∀ i, r ≤ i → i < t → a i < 2*i := by
  have hex : ∃ t, m ≤ t ∧ t ≤ k-2 ∧ 2*t ≤ a t := ⟨k-2,hmk,le_rfl,hsecond⟩
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  refine ⟨t,ht.1,ht.2.1,ht.2.2,?_⟩
  intro i hir hit
  by_cases him : i < m
  · exact hinitial i hir him
  · have hh := Nat.find_min hex hit
    by_contra hbad
    exact hh ⟨by omega,by omega,by omega⟩

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

def range_insert_last (t : ℕ) : Finset.range (t+1)=insert t (Finset.range t) := by
  ext i
  simp only [Finset.mem_range,Finset.mem_insert]
  omega

def indexed_prefix_insert (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (ht : t < k) :
    A.filter (fun x => x ≤ a t)=insert (a t) ((Finset.range t).image a) := by
  rw [indexed_prefix A a k t hA hs ht,range_insert_last,Finset.image_insert]

def indexed_generation_initial (A : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have h01 := hs 0 1 (by decide) (by omega)
  have h12 := hs 1 2 (by decide) (by omega)
  have h23 := hs 2 3 (by decide) (by omega)
  have h34 := hs 3 4 (by decide) (by omega)
  have hz := hgen (a 3) (ha 3 (by omega)) (by omega) (by omega) (by omega)
  have hw := hgen (a 4) (ha 4 (by omega)) (by omega) (by omega) (by omega)
  have he3 := generated_third A (a 1) (a 2) (a 3) (by omega) h12 hz (by
    intro z hz hz0 hz3
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj3 : j < 3 := by
      by_contra hh
      have := (index_le_iff a k 3 j hs (by omega) hj).mpr (by omega)
      omega
    interval_cases j <;> simp_all)
  refine ⟨he3,?_⟩
  apply generated_fourth A (a 1) (a 2) (a 4) (by omega) h12 hw (by omega)
  intro z hz hz0 hz4
  rw [hA] at hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have hj := Finset.mem_range.mp hj
  have hj4 : j < 4 := by
    by_contra hh
    have := (index_le_iff a k 4 j hs (by omega) hj).mpr (by omega)
    omega
  interval_cases j <;> simp_all

def indexed_exposure_two (A : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  apply (left_generated_iff A (a 1) (a 2) (ha 1 (by omega)) (ha 2 (by omega))
    (by have := hs 0 1 (by decide) (by omega); omega)
    (hs 1 2 (by decide) (by omega)) ?_ ?_).mpr hgen
  · intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    exact (index_le_iff a k 1 j hs (by omega) hj).mpr (by omega)
  · intro z hz hz1
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    have hj1 : j ≠ 1 := by intro hh; subst j; exact hz1 rfl
    exact (index_le_iff a k 2 j hs (by omega) hj).mpr (by omega)

def dense_prefix_gain (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ) (ht : 3 ≤ t) (htk : t < k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlow : ∀ j, 0  <  j → j < t → a j < 2*j) (hlarge : 2*t ≤ a t)
    (hseed : 2 ∈ (Finset.range t).image a ∨
      (3 ∈ (Finset.range t).image a ∧ 4 ∈ (Finset.range t).image a ∧ 5 ∈ (Finset.range t).image a)) :
    3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card := by
  rw [indexed_prefix_insert A a k t hA hs htk]
  exact H4Density.lemma31_indexed _ a t (a t) ht
    (by rw [indexed_card a k _ hs (by intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range])
    rfl hzero (by intro i j hij hj; exact hs i j hij (by omega)) hlow hlarge hseed

set_option maxHeartbeats 2000000 in
def theorem32 (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2)) (hseed : a 1=1 ∧ (a 2=2 ∨ a 2=3))
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have hi := indexed_generation_initial A a k (by omega) hA hs hzero hleft
  by_cases h7 : a 2=3 ∧ a 4=7
  · have h3 : a 3=4 := by omega
    have he := indexed_exposure_two A a k (by omega) hA hs hzero hleft
    apply H4Induction.four_new_branch k hH1 hH2 hH3 SmallerH4 A l 1 3 (by omega) hc
      (hzero ▸ ha 0 (by omega)) (hlast ▸ ha (k-1) (by omega)) hbound
      (by decide) (by decide) (hseed.1 ▸ ha 1 (by omega)) (h7.1 ▸ ha 2 (by omega))
      (by simpa using h3 ▸ ha 3 (by omega)) (by simpa using h7.2 ▸ ha 4 (by omega))
      ?_ hg he (by decide) (Or.inr (by omega))
    intro z hz hz7
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj4 : j < 4 := by
      by_contra hh
      have hh := (index_le_iff a k 4 j hs (by omega) hj).mpr (by omega)
      omega
    interval_cases j <;> simp_all
  have hinitial : ∀ j, 1 ≤ j → j < 5 → a j < 2*j := by
    intro j hj hj5
    interval_cases j <;> omega
  obtain ⟨t,ht,htk,htlarge,hlow⟩ := first_density_failure a k 1 5 (by decide) (by omega) hinitial hsecond
  have hp : 2 ∈ (Finset.range t).image a ∨
      (3 ∈ (Finset.range t).image a ∧ 4 ∈ (Finset.range t).image a ∧ 5 ∈ (Finset.range t).image a) := by
    have hm (j : ℕ) (hj : j < t) : a j ∈ (Finset.range t).image a :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    rcases hseed.2 with h2 | h2
    · left; exact h2 ▸ hm 2 (by omega)
    · right
      have h3 : a 3=4 := by omega
      have h4 : a 4=5 := by omega
      exact ⟨h2 ▸ hm 2 (by omega),h3 ▸ hm 3 (by omega),h4 ▸ hm 4 (by omega)⟩
  have hprefix := dense_prefix_gain A a k t (by omega) (by omega) hA hs hzero hlow htlarge hp
  exact seed_cut_bound k hH1 hH2 hH3 SmallerH4 A a l t hk hc hA hs hzero hlast hg hlarge
    ht (by omega) (fun j hj hjt => hlow j (by omega) hjt) hprefix hright

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

def normalized_positive_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ) (ht : t < k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (hzero : a 0=0) :
    (((A.filter (fun x => x ≤ a t)).erase 0).image (fun x => x-a 1)) =
      (Finset.range t).image (fun j => a (j+1)-a 1) := by
  rw [indexed_prefix A a k t hA hs ht]
  ext z
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨x,⟨hx0,j,hj,rfl⟩,rfl⟩
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro he; subst j; exact hx0 hzero
    refine ⟨j-1,Finset.mem_range.mpr (by omega),?_⟩
    have he : j-1+1=j := by omega
    rw [he]
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_range.mp hj
    refine ⟨a (j+1),⟨?_,j+1,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩
    have hh := hs 0 (j+1) (by omega) (by omega)
    omega

set_option maxHeartbeats 2000000 in
def exceptional_indexed_prefix_gain (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (ht : 7 ≤ t) (htk : t < k) (hA : A=(Finset.range k).image a)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hzero : a 0=0)
    (hseed : a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9)
    (hlow : ∀ j, 2 ≤ j → j < t → a j < 2*j) (hlarge : 2*t ≤ a t)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hseed
  let P := A.filter (fun x => x ≤ a t)
  let b := fun j => a (j+1)-2
  let C := (Finset.range (t-1)).image b
  have hb0 : b 0=0 := by dsimp [b]; omega
  have hbs : ∀ u v, u < v → v < t → b u < b v := by
    intro u v huv hv
    have hh := hs (u+1) (v+1) (by omega) (by omega)
    have hlo := (index_le_iff a k 1 (u+1) hs (by omega) (by omega)).mpr (by omega)
    dsimp [b]; omega
  have hCb : C.card=t-1 := by
    rw [indexed_card b t _ hbs (by intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range]
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hb0⟩
  have hb5 : b 5=7 := by dsimp [b]; omega
  have hCprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7} := by
    have he : C ∩ Finset.Icc 0 7=C.filter (fun x => x ≤ b 5) := by
      ext x; simp [Finset.mem_inter,Finset.mem_Icc,Finset.mem_filter,hb5]
    rw [he,indexed_prefix C b (t-1) 5 rfl (by intro u v huv hv; exact hbs u v huv (by omega)) (by omega)]
    have hr : Finset.range 6=({0,1,2,3,4,5} : Finset ℕ) := by decide
    rw [hr]
    simp [b,h1,h2,h3,h4,h5,h6]
  have hCdense := H4Density.density_of_indexed C b (t-1) (by omega) rfl hb0
    (by intro u v huv hv; exact hbs u v huv (by omega)) (by
      intro j hj hjt
      have hh := hlow (j+1) (by omega) (by omega)
      dsimp [b]
      omega)
  have hBt : b (t-1)=a t-2 := by
    have he : t-1+1=t := by omega
    dsimp [b]
    rw [he]
  have hBsum := H4Density.lemma33 C (t-1) (b (t-1)) (by omega) hCb
    (by rw [hBt]; omega) hCdense hCprefix
  have hB : ((P.erase 0).image (fun x => x-2))=insert (b (t-1)) C := by
    have hh := normalized_positive_prefix A a k t htk hA hs hzero
    rw [h1] at hh
    change ((P.erase 0).image (fun x => x-2))=(Finset.range t).image b at hh
    rw [hh]
    have he : t=(t-1)+1 := by omega
    conv_lhs => rw [he,range_insert_last,Finset.image_insert]
  have hnorm : 3*t-5  ≤  (restrictedSumset ((P.erase 0).image (fun x => x-2))).card := by
    rw [hB]
    omega
  have hPimage : P=(Finset.range (t+1)).image a := indexed_prefix A a k t hA hs htk
  have hPgen := generated_prefix A (a 1) (a 2) (a t) hgen
  have hEx := indexed_exposure_two P a (t+1) (by omega) hPimage
    (by intro u v huv hv; exact hs u v huv (by omega)) hzero hPgen
  have hP0 : 0 ∈ P := by
    rw [hPimage]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hzero⟩
  have hmin : ∀ z ∈ P.erase 0, 2 ≤ z := by
    intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hPimage] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    have hh := (index_le_iff a k 1 j hs (by omega) (by omega)).mpr (by omega)
    omega
  exact exceptional_prefix_gain P t ht hP0 hmin hEx hnorm

set_option maxHeartbeats 2000000 in
lemma theorem34 (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2))
    (hseed : a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9)
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  have hinitial : ∀ j, 2 ≤ j → j < 7 → a j < 2*j := by
    intro j hj hj7
    interval_cases j <;> omega
  obtain ⟨t,ht,htk,htlarge,hlow⟩ := first_density_failure a k 2 7 (by decide) (by omega) hinitial hsecond
  have hprefix := exceptional_indexed_prefix_gain A a k t ht (by omega) hA hs hzero hseed hlow htlarge hleft
  exact seed_cut_bound k hH1 hH2 hH3 SmallerH4 A a l t hk hc hA hs hzero hlast hg hlarge
    (by omega) (by omega) hlow hprefix hright

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic

set_option maxHeartbeats 2000000 in
lemma theorem32_either_orientation (k : ℕ) (hH1 : H4Regimes.H1) (hH2 : H4Regimes.H2) (hH3 : H4Regimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2))
    (hseed : (a 1=1 ∧ (a 2=2 ∨ a 2=3)) ∨
      (l-a (k-2)=1 ∧ (l-a (k-3)=2 ∨ l-a (k-3)=3)))
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  rcases hseed with hseed | hseed
  · exact theorem32 k hH1 hH2 hH3 SmallerH4 A a l hk hc hA hs hzero hlast hg hlarge hsecond hseed hleft hright
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have h0 : 0 ∈ A := hzero ▸ ha 0 (by omega)
  have hl : l ∈ A := hlast ▸ ha (k-1) (by omega)
  by_cases hsmall : l-a 1+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l (a 1) (by omega) h0 hl hbound hg (by omega) (by
      intro z hz hz0
      rw [hA] at hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      have hj := Finset.mem_range.mp hj
      have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
      exact (index_le_iff a k 1 j hs (by omega) hj).mpr (by omega)) (by omega)
    rwa [hc] at hh
  let R := A.image (fun x => l-x)
  let b := fun j => l-a (k-1-j)
  have hRc : R.card=k := (reflect_card A l hbound).trans hc
  have hRimage : R=(Finset.range k).image b := by
    change A.image (fun x => l-x)=_
    rw [hA]
    exact sorted_reflection a k l
  have hbs := sorted_reflection_strict a k l hs (fun j hj => hbound (a j) (ha j hj))
  have hb0 : b 0=0 := by dsimp [b]; rw [hlast]; omega
  have hblast : b (k-1)=l := by dsimp [b]; rw [Nat.sub_self,hzero]; omega
  have hRg : R.gcd id=1 := (reflect_gcd A l h0 hl hbound).trans hg
  have hb1 : b 1=l-a (k-2) := by
    dsimp [b]
    have he : k-1-1=k-2 := by omega
    rw [he]
  have hb2 : b 2=l-a (k-3) := by
    dsimp [b]
    have he : k-1-2=k-3 := by omega
    rw [he]
  have hbpen : b (k-2)=l-a 1 := by
    dsimp [b]
    have he : k-1-(k-2)=1 := by omega
    rw [he]
  have hbpre : b (k-3)=l-a 2 := by
    dsimp [b]
    have he : k-1-(k-3)=2 := by omega
    rw [he]
  have hRtwice : R.image (fun x => l-x)=A := reflect_twice A l hbound
  have hRleft : ∀ z ∈ R, z ≠ 0 → z ≠ b 1 → z ≠ b 2 → z ∈ restrictedSumset (R.erase 0) := by
    simpa only [hb1,hb2] using hright
  have hRright : ∀ z ∈ R.image (fun x => l-x), z ≠ 0 → z ≠ l-b (k-2) → z ≠ l-b (k-3) →
      z ∈ restrictedSumset ((R.image (fun x => l-x)).erase 0) := by
    rw [hRtwice,hbpen,hbpre,Nat.sub_sub_self (hbound (a 1) (ha 1 (by omega))),
      Nat.sub_sub_self (hbound (a 2) (ha 2 (by omega)))]
    exact hleft
  have hh := theorem32 k hH1 hH2 hH3 SmallerH4 R b l hk hRc hRimage hbs hb0 hblast hRg hlarge
    (by rw [hbpen]; omega) (by simpa only [hb1,hb2] using hseed) hRleft hRright
  have he := reflect_sum_card A l hbound
  change (restrictedSumset R).card=(restrictedSumset A).card at he
  rwa [he] at hh

end H4Seeds

theorem provedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H4_R1.H1 := by
  intro r3 k hk S A a l hc hA hs hz hlast hg hlarge hsecond hseed hleft hright
  rcases hseed with h | h | h
  · exact H4Seeds.theorem32_either_orientation k OMA.R_arxiv_2608_04760_R2_H2_R1.Step1.proved OMA.R_arxiv_2608_04760_R2_H2_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond (Or.inl h) hleft hright
  · exact H4Seeds.theorem32_either_orientation k OMA.R_arxiv_2608_04760_R2_H2_R1.Step1.proved OMA.R_arxiv_2608_04760_R2_H2_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond (Or.inr h) hleft hright
  · exact H4Seeds.theorem34 k OMA.R_arxiv_2608_04760_R2_H2_R1.Step1.proved OMA.R_arxiv_2608_04760_R2_H2_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond h hleft hright

end SeedCase

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/proofs/arxiv-2402.01471.R2.H4.R1.H4.R1.H2.lean (via LTS Wiki)

namespace H4Boundary

open OMA.R_arxiv_2608_04760_R2_H2_R1.Step2
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2 H4Basic H2Proof

lemma boundary_fibers (X : Finset ℕ) (d : ℕ) (hdp : 0 < d)
    (h0 : 0 ∈ X) (hdX : d ∈ X) (hb : ∀ x ∈ X, x ≤ d)
    (hd : d+4=2*X.card ∨ d+3=2*X.card) :
    let R := restrictedSumset X
    let H := Finset.range (d+1) \ X
    let W := H.filter (fun w => w ∉ R ∧ d+w ∉ R)
    let D := H.filter (fun w => w ∈ R ∧ d+w ∈ R)
    R.card+W.card+2=d+X.card+D.card ∧ W.card ≤ 2 ∧
    (R.card+7=3*X.card →
      (d+3=2*X.card → W.card=2 ∧ D=∅) ∧
      (d+4=2*X.card → (W.card=1 ∧ D=∅) ∨ (W.card=2 ∧ D.card=1))) := by
  classical
  dsimp only
  have hc := H2Proof.gap_count X d hdp h0 hdX hb
  have hw := H2Proof.gap_bound X d hdp hdX hb (by omega)
  dsimp only at hc
  refine ⟨hc, hw, ?_⟩
  intro he
  constructor
  · intro hodd
    constructor
    · omega
    · apply Finset.card_eq_zero.mp; omega
  · intro heven
    by_cases hone : ((Finset.range (d+1) \ X).filter
        (fun w => w ∉ restrictedSumset X ∧ d+w ∉ restrictedSumset X)).card=1
    · left
      exact ⟨hone, Finset.card_eq_zero.mp (by omega)⟩
    · right
      constructor <;> omega

theorem rotation_local
    (M v c : Int) (hM : 2 <= M) (hv : 1 <= v) (hvM : v < M)
    (hvc : v < c) (hc : c <= M)
    (h2 : v + M + 1 <= 2*c) (h3 : 3*c <= v + 2*M + 1)
    (sparse :
      ((if v+c <= M then 1 else 0) : Int) +
      (if 2*M+1 <= v+2*c then 1 else 0) +
      (if And (2*M+1 <= v+3*c) (v+3*c <= 3*M+1) then 1 else 0) +
      (if Or (v+4*c <= 3*M+1) (4*M+2 <= v+4*c) then 1 else 0) +
      (if Or (v+5*c <= 3*M+1) (And (4*M+2 <= v+5*c) (v+5*c <= 5*M+2)) then 1 else 0)
      <= 1) :
    And (And (2*M+1 <= v+3*c) (v+3*c <= 3*M+1))
    (Or (And (4*M+2 <= v+6*c) (v+6*c <= 5*M+2)) (6*M+3 <= v+6*c)) := by
  omega

lemma rotation_windows (M t : ℤ) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hu : t < 4*(2*M+1)) :
    t%(2*M+1) ≤ M ↔ t ≤ M ∨
      (2*M+1 ≤ t ∧ t ≤ 3*M+1) ∨
      (4*M+2 ≤ t ∧ t ≤ 5*M+2) ∨
      (6*M+3 ≤ t ∧ t ≤ 7*M+3) := by
  have hmod (q : ℤ) (hlo : q*(2*M+1) ≤ t) (hhi : t < (q+1)*(2*M+1)) :
      t%(2*M+1)=t-q*(2*M+1) := by
    have he : (t-q*(2*M+1))%(2*M+1)=t%(2*M+1) := by
      simp [Int.sub_emod, Int.mul_emod]
    rw [Int.emod_eq_of_lt (by nlinarith) (by nlinarith)] at he
    exact he.symm
  by_cases h1 : t < 2*M+1
  · rw [hmod 0 (by omega) (by omega)]
    omega
  by_cases h2 : t < 4*M+2
  · rw [hmod 1 (by omega) (by omega)]
    omega
  by_cases h3 : t < 6*M+3
  · rw [hmod 2 (by omega) (by omega)]
    omega
  · rw [hmod 3 (by omega) (by omega)]
    omega

lemma rotation_predicates (M v c : ℤ) (hM : 2 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hvc : v < c) (hc : c ≤ M)
    (h2 : v+M+1 ≤ 2*c) (h3 : 3*c ≤ v+2*M+1) :
    ((v+c)%(2*M+1) ≤ M ↔ v+c ≤ M) ∧
    ((v+2*c)%(2*M+1) ≤ M ↔ 2*M+1 ≤ v+2*c) ∧
    ((v+3*c)%(2*M+1) ≤ M ↔ 2*M+1 ≤ v+3*c ∧ v+3*c ≤ 3*M+1) ∧
    ((v+4*c)%(2*M+1) ≤ M ↔ v+4*c ≤ 3*M+1 ∨ 4*M+2 ≤ v+4*c) ∧
    ((v+5*c)%(2*M+1) ≤ M ↔ v+5*c ≤ 3*M+1 ∨
      (4*M+2 ≤ v+5*c ∧ v+5*c ≤ 5*M+2)) ∧
    ((v+6*c)%(2*M+1) ≤ M ↔
      (4*M+2 ≤ v+6*c ∧ v+6*c ≤ 5*M+2) ∨ 6*M+3 ≤ v+6*c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rotation_windows M _ (by omega) (by omega) (by omega)]
    omega

lemma rotation_constraints (M v c : ℤ) (hM : 2 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c ≤ M)
    (hneg1 : ¬ (v-c)%(2*M+1) ≤ M)
    (hneg2 : (v-2*c)%(2*M+1) ≤ M)
    (hneg3 : (v-3*c)%(2*M+1) ≤ M) :
    v<c ∧ v+M+1 ≤ 2*c ∧ 3*c ≤ v+2*M+1 := by
  have hvc : v<c := by
    by_contra hn
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hneg1
    omega
  have hshift2 : (v-2*c+(2*M+1))%(2*M+1)=(v-2*c)%(2*M+1) := by
    simp [Int.add_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hshift2
  have h2 : v+M+1 ≤ 2*c := by omega
  refine ⟨hvc, h2, ?_⟩
  by_contra hn
  have hshift3 : (v-3*c+2*(2*M+1))%(2*M+1)=(v-3*c)%(2*M+1) := by
    simp [Int.add_emod, Int.mul_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hshift3
  omega

lemma rotation_semantic (B : Set ℤ) (M v c : ℤ) (hM : 3 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c ≤ M)
    (hcoord : ∀ z, z ∈ B ↔ (v+z*c)%(2*M+1) ≤ M)
    (hneg1 : -1 ∉ B) (hneg2 : -2 ∈ B) (hneg3 : -3 ∈ B)
    (hsparse : ∀ i ∈ B, ∀ j ∈ B, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i=j) :
    ∀ z, 1 ≤ z → z ≤ 6 → (z ∈ B ↔ z=3 ∨ z=6) := by
  have hn1 : ¬ (v-c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg1
  have hn2 : (v-2*c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg2
  have hn3 : (v-3*c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg3
  obtain ⟨hvc, h2, h3⟩ := rotation_constraints M v c (by omega) hv hvM hc0 hc hn1 hn2 hn3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rotation_predicates M v c (by omega) hv hvM hvc hc h2 h3
  have hi (i : ℤ) (hi : 1 ≤ i ∧ i ≤ 5) (hbi : (v+i*c)%(2*M+1) ≤ M)
      (j : ℤ) (hj : 1 ≤ j ∧ j ≤ 5) (hbj : (v+j*c)%(2*M+1) ≤ M) : i=j :=
    hsparse i ((hcoord i).mpr hbi) j ((hcoord j).mpr hbj) hi.1 hi.2 hj.1 hj.2
  have sp : ((if v+c ≤ M then 1 else 0) : ℤ) +
      (if 2*M+1 ≤ v+2*c then 1 else 0) +
      (if 2*M+1 ≤ v+3*c ∧ v+3*c ≤ 3*M+1 then 1 else 0) +
      (if v+4*c ≤ 3*M+1 ∨ 4*M+2 ≤ v+4*c then 1 else 0) +
      (if v+5*c ≤ 3*M+1 ∨ (4*M+2 ≤ v+5*c ∧ v+5*c ≤ 5*M+2) then 1 else 0) ≤ 1 := by
    have h12 := hi 1 (by omega) (j := 2) (hj := by omega)
    have h13 := hi 1 (by omega) (j := 3) (hj := by omega)
    have h14 := hi 1 (by omega) (j := 4) (hj := by omega)
    have h15 := hi 1 (by omega) (j := 5) (hj := by omega)
    have h23 := hi 2 (by omega) (j := 3) (hj := by omega)
    have h24 := hi 2 (by omega) (j := 4) (hj := by omega)
    have h25 := hi 2 (by omega) (j := 5) (hj := by omega)
    have h34 := hi 3 (by omega) (j := 4) (hj := by omega)
    have h35 := hi 3 (by omega) (j := 5) (hj := by omega)
    have h45 := hi 4 (by omega) (j := 5) (hj := by omega)
    simp only [one_mul, e1, e2, e3, e4, e5] at h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    split_ifs <;> omega
  obtain ⟨hr3, hr6⟩ := rotation_local M v c (by omega) hv hvM hvc hc h2 h3 sp
  have hb3 : (3:ℤ) ∈ B := (hcoord 3).mpr (e3.mpr hr3)
  have hb6 : (6:ℤ) ∈ B := (hcoord 6).mpr (e6.mpr hr6)
  intro z hz1 hz6
  constructor
  · intro hz
    by_cases he : z=6
    · exact Or.inr he
    · exact Or.inl (hsparse z hz 3 hb3 hz1 (by omega) (by omega) (by omega))
  · rintro (rfl | rfl) <;> assumption

lemma rotation_reverse (M t : ℤ) (hM : 0 ≤ M) :
    (M-t)%(2*M+1) ≤ M ↔ t%(2*M+1) ≤ M := by
  let r := t%(2*M+1)
  have hr0 : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hrd : r < 2*M+1 := Int.emod_lt_of_pos t (by omega)
  have he : (M-t)%(2*M+1)=(M-r)%(2*M+1) := by
    simp [r, Int.sub_emod]
  rw [he]
  change (M-r)%(2*M+1) ≤ M ↔ r ≤ M
  by_cases hr : r ≤ M
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have hs : (M-r+(2*M+1))%(2*M+1)=(M-r)%(2*M+1) := by simp
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hs
    omega

lemma rotation_orient (B : Set ℤ) (M v c : ℤ) (hM : 3 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c < 2*M+1)
    (hcoord : ∀ z, z ∈ B ↔ (v+z*c)%(2*M+1) ≤ M)
    (hneg1 : -1 ∉ B) (hneg2 : -2 ∈ B) (hneg3 : -3 ∈ B)
    (hsparse : ∀ i ∈ B, ∀ j ∈ B, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i=j) :
    ∀ z, 1 ≤ z → z ≤ 6 → (z ∈ B ↔ z=3 ∨ z=6) := by
  by_cases hsmall : c ≤ M
  · exact rotation_semantic B M v c hM hv hvM hc0 hsmall hcoord hneg1 hneg2 hneg3 hsparse
  · apply rotation_semantic B M (M-v) (2*M+1-c) hM (by omega) (by omega)
      (by omega) (by omega) ?_ hneg1 hneg2 hneg3 hsparse
    intro z
    have he : (M-v+z*(2*M+1-c))%(2*M+1)=(M-(v+z*c))%(2*M+1) := by
      have heq : M-v+z*(2*M+1-c) = M-(v+z*c)+z*(2*M+1) := by ring
      rw [heq]
      simp [Int.add_emod]
    rw [he, rotation_reverse M _ (by omega)]
    exact hcoord z

lemma cyclic_progression_coordinates (M : ℕ) (B : Finset (ZMod (2*M+1)))
    (e : ZMod (2*M+1)) (s : (ZMod (2*M+1))ˣ) (v : ℕ)
    (hv : v ≤ M) (hzero : e+(v : ZMod (2*M+1))*(s : ZMod (2*M+1))=0)
    (hprog : ∀ x, x ∈ B ↔ ∃ i : ℕ, i ≤ M ∧ e+(i : ZMod (2*M+1))*(s : ZMod (2*M+1))=x) :
    ∀ z : ℤ, (z : ZMod (2*M+1)) ∈ B ↔
      ((v : ℤ)+z*((↑s⁻¹ : ZMod (2*M+1)).val : ℤ))%(2*(M : ℤ)+1) ≤ M := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  intro z
  let c := (↑s⁻¹ : ZMod (2*M+1))
  let x := (v : ZMod (2*M+1))+(z : ZMod (2*M+1))*c
  have hcoord : (z : ZMod (2*M+1)) ∈ B ↔ x.val ≤ M := by
    rw [hprog]
    constructor
    · rintro ⟨i, hi, he⟩
      have hx : x=(i : ZMod (2*M+1)) := by
        dsimp [x, c]
        have hz := congrArg (fun y : ZMod (2*M+1) => y*(↑s⁻¹ : ZMod (2*M+1))) hzero
        have hh := congrArg (fun y : ZMod (2*M+1) => y*(↑s⁻¹ : ZMod (2*M+1))) he
        have hmul : (↑s : ZMod (2*M+1))*(↑s⁻¹ : ZMod (2*M+1))=1 := by simp
        simp only [add_mul, mul_assoc, hmul, mul_one, zero_mul] at hz hh
        linear_combination hz - hh
      rw [hx, ZMod.val_natCast_of_lt (by omega)]
      exact hi
    · intro hx
      refine ⟨x.val, hx, ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp [x, c]
      have hm : (↑s⁻¹ : ZMod (2*M+1))*(↑s : ZMod (2*M+1))=1 := by simp
      calc
        e+((v : ZMod (2*M+1))+(z : ZMod (2*M+1))*(↑s⁻¹ : ZMod (2*M+1)))*(↑s : ZMod (2*M+1)) =
            (e+(v : ZMod (2*M+1))*(↑s : ZMod (2*M+1)))+(z : ZMod (2*M+1))*((↑s⁻¹ : ZMod (2*M+1))*(↑s : ZMod (2*M+1))) := by ring
        _ = (z : ZMod (2*M+1)) := by rw [hzero, hm]; ring
  have hcast : ((((v : ℤ)+z*(c.val : ℤ)) : ℤ) : ZMod (2*M+1))=x := by
    dsimp [x]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hval := congrArg (fun u : ZMod (2*M+1) => (u.val : ℤ)) hcast
  rw [ZMod.val_intCast] at hval
  rw [hcoord]
  change x.val ≤ M ↔ ((v : ℤ)+z*(c.val : ℤ))%(2*(M : ℤ)+1) ≤ M
  push_cast at hval
  omega

lemma cyclic_half_obstruction (M : ℕ) (hM : 3 ≤ M)
    (B : Finset (ZMod (2*M+1))) (e : ZMod (2*M+1)) (s : (ZMod (2*M+1))ˣ)
    (hprog : ∀ x, x ∈ B ↔ ∃ i : ℕ, i ≤ M ∧ e+(i : ZMod (2*M+1))*(s : ZMod (2*M+1))=x)
    (h0 : 0 ∈ B) (he : e ≠ 0) (hlast : e+(M : ZMod (2*M+1))*(s : ZMod (2*M+1)) ≠ 0)
    (h1 : -1 ∉ B) (h2 : -2 ∈ B) (h3 : -3 ∈ B)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ B → (j : ZMod (2*M+1)) ∈ B → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 → ((z : ZMod (2*M+1)) ∈ B ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  obtain ⟨v, hv, hz⟩ := (hprog 0).mp h0
  have hv0 : 1 ≤ v := by
    by_contra hn
    have : v=0 := by omega
    exact he (by simpa [this] using hz)
  have hvM : v < M := by
    by_contra hn
    have : v=M := by omega
    exact hlast (by simpa [this] using hz)
  let c := (↑s⁻¹ : ZMod (2*M+1)).val
  have hc0 : 1 ≤ c := by
    have hne : (↑s⁻¹ : ZMod (2*M+1)) ≠ 0 := Units.ne_zero _
    have hval : c ≠ 0 := by
      intro h
      apply hne
      apply ZMod.val_injective (2*M+1)
      simpa only [ZMod.val_zero] using h
    omega
  have hcd : c < 2*M+1 := ZMod.val_lt _
  have hcoord := cyclic_progression_coordinates M B e s v hv hz hprog
  have hh := rotation_orient {z : ℤ | (z : ZMod (2*M+1)) ∈ B}
    (M : ℤ) (v : ℤ) (c : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
    hcoord (by simpa using h1) (by simpa using h2) (by simpa using h3) (by
      intro i hi j hj hi0 hi5 hj0 hj5
      have h := hsparse i.toNat j.toNat (by omega) (by omega) (by omega) (by omega)
        (by
          have he : (i.toNat : ZMod (2*M+1))=(i : ZMod (2*M+1)) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
          exact he.symm ▸ hi)
        (by
          have he : (j.toNat : ZMod (2*M+1))=(j : ZMod (2*M+1)) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j)]
          exact he.symm ▸ hj)
      omega)
  intro z hz1 hz6
  have h := hh (z : ℤ) (by omega) (by omega)
  simp only [Set.mem_setOf_eq, Int.cast_natCast] at h
  constructor
  · intro hz
    have := h.mp hz
    omega
  · intro hz
    exact h.mpr (by omega)

lemma reflected_member (X : Finset ℕ) (d x : ℕ) (hb : ∀ z ∈ X, z ≤ d) (hx : x ≤ d) :
    d-x ∈ X.image (fun z => d-z) ↔ x ∈ X := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    have := hb z hz
    have : z=x := by omega
    exact this ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

lemma reflected_sum_member (X : Finset ℕ) (d s : ℕ)
    (hb : ∀ z ∈ X, z ≤ d) (hs : s ≤ 2*d) :
    2*d-s ∈ restrictedSumset (X.image (fun z => d-z)) ↔ s ∈ restrictedSumset X := by
  rw [restricted_reflect X d hb]
  exact reflected_member (restrictedSumset X) (2*d) s (by
    intro z hz
    have h := H2Proof.sumset_subset X d hb hz
    have := (Finset.mem_Icc.mp h).2
    omega) hs

lemma even_upper_neighbor (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    d+w+1 ∈ restrictedSumset X ∧
    (w+1 ∉ X → (w+1 ∉ restrictedSumset X ↔ Finset.Icc 0 (w/2) ⊆ X)) := by
  let Y := X.image (fun x => d-x)
  have hYc : Y.card=X.card := reflect_card X d hb
  have hYb : ∀ z ∈ Y, z ≤ d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hvX : d-w ∉ Y := fun hh => hwX ((reflected_member X d w hb (by omega)).mp hh)
  have hvm : d-w ∉ restrictedSumset Y := by
    have he : 2*d-(d+w)=d-w := by omega
    rw [← he, reflected_sum_member X d (d+w) hb (by omega)]
    exact hm'
  have hvm' : d+(d-w) ∉ restrictedSumset Y := by
    have he : 2*d-w=d+(d-w) := by omega
    rw [← he, reflected_sum_member X d w hb (by omega)]
    exact hm
  have hlow := even_lower_neighbor Y d (d-w) (by omega) hYb (by omega) (by omega) hvX hvm hvm'
  have hp : w%2=0 := by omega
  constructor
  · have he : 2*d-(d+w+1)=d-w-1 := by omega
    apply (reflected_sum_member X d (d+w+1) hb (by omega)).mp
    rw [he]
    exact hlow.2
  · intro hnext
    have hYnext : d-w-1 ∉ Y := by
      have he : d-(w+1)=d-w-1 := by omega
      rw [← he, reflected_member X d (w+1) hb (by omega)]
      exact hnext
    have hh := even_upper_block Y d (d-w) (by omega) hYb (by omega) hvX hvm hvm' hYnext
    have he : 2*d-(w+1)=d+(d-w)-1 := by omega
    rw [← he, reflected_sum_member X d (w+1) hb (by omega)] at hh
    rw [hh]
    constructor
    · intro hfull x hx
      have hxw := (Finset.mem_Icc.mp hx).2
      apply (reflected_member X d x hb (by omega)).mp
      exact hfull (Finset.mem_Icc.mpr (by omega))
    · intro hfull y hy
      obtain ⟨hyl, hyd⟩ := Finset.mem_Icc.mp hy
      have hx : d-y ∈ X := hfull (Finset.mem_Icc.mpr (by omega))
      exact Finset.mem_image.mpr ⟨d-y, hx, by omega⟩

lemma prefix_split (C : Finset ℕ) (b d : ℕ) (hbd : b ≤ d) :
    (C ∩ Finset.Icc 0 b).card + (C ∩ Finset.Icc (b + 1) d).card =
      (C ∩ Finset.Icc 0 d).card := by
  have he : C ∩ Finset.Icc 0 d = (C ∩ Finset.Icc 0 b) ∪ (C ∩ Finset.Icc (b + 1) d) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxd⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hxC, hx0, hxb⟩
      · exact Or.inr ⟨hxC, by omega, hxd⟩
    · rintro (⟨hxC, hx0, hxb⟩ | ⟨hxC, hxb, hxd⟩)
      · exact ⟨hxC, hx0, by omega⟩
      · exact ⟨hxC, by omega, hxd⟩
  have hd : Disjoint (C ∩ Finset.Icc 0 b) (C ∩ Finset.Icc (b + 1) d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hyI := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

lemma interval_restricted_mem (C : Finset ℕ) (p r z : ℕ)
    (hC : ∀ x, p ≤ x → x ≤ r → x ∈ C)
    (hzlo : 2 * p + 1 ≤ z) (hzhi : z ≤ 2 * r - 1) : z ∈ restrictedSumset C := by
  by_cases hz : z ≤ p + r
  · have hp := hC p (by omega) (by omega)
    have hzp := hC (z - p) (by omega) (by omega)
    have hh := add_mem_restrictedSumset hp hzp (by omega)
    have he : p + (z - p) = z := by omega
    exact he ▸ hh
  · have hzC := hC (z - r) (by omega) (by omega)
    have hr := hC r (by omega) (by omega)
    have hh := add_mem_restrictedSumset hzC hr (by omega)
    have he : z - r + r = z := by omega
    exact he ▸ hh

set_option maxHeartbeats 1600000 in
lemma terminal_single_fiber (X : Finset ℕ) (m : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hmissing : 2*m-2 ∉ restrictedSumset X)
    (hupper : 4*m-2 ∉ restrictedSumset X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (hD : ∀ z, z < 2*m → z ∉ X → z ∈ restrictedSumset X →
      2*m+z ∈ restrictedSumset X → False) :
    X=Finset.Icc 0 (m-1) ∪ {2*m-1,2*m} := by
  have hwX := hgap (2*m-2) (by omega) (by omega)
  have hs := boundary_saturation X (2*m) (2*m-2) (Or.inl (by omega)) hbound (by omega)
    hwX hmissing (by
      have he : 2*m+(2*m-2)=4*m-2 := by omega
      rw [he]
      exact hupper)
  have hmid : m-1 ∈ X := ((hs.2.1 (m-1) (by omega)).2.mpr (by omega)).1
  have hsmall (z : ℕ) (hz : z ≤ 5) : z ∈ X := by
    have hpart := (hs.2.1 z (by omega)).1
    exact hpart.resolve_right (hgap (2*m-2-z) (by omega) (by omega))
  have hex : ∃ z, z ≤ m ∧ z ∉ X := by
    by_contra hn
    push_neg at hn
    have h1 := hn (m-2) (by omega)
    have h2 := hn m (by omega)
    have hh := add_mem_restrictedSumset h1 h2 (by omega : m-2 ≠ m)
    exact hmissing (by convert hh using 1 <;> omega)
  obtain ⟨z, hz, hzX⟩ := hex
  let S := Finset.Icc 0 m \ X
  have hSn : S.Nonempty := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hzX⟩⟩
  let a := S.min' hSn-1
  have hmin := S.min'_mem hSn
  obtain ⟨hminI, hminX⟩ := Finset.mem_sdiff.mp hmin
  have hminb := (Finset.mem_Icc.mp hminI).2
  have hmin6 : 6 ≤ S.min' hSn := by
    by_contra hn
    exact hminX (hsmall _ (by omega))
  have ha5 : 5 ≤ a := by dsimp [a]; omega
  have ham : a ≤ m-1 := by dsimp [a]; omega
  have ha1 : a+1 ∉ X := by
    have he : a+1=S.min' hSn := by dsimp [a]; omega
    rw [he]
    exact hminX
  have hfull (x : ℕ) (hx : x ≤ a) : x ∈ X := by
    by_contra hn
    have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hn⟩
    have hh := S.min'_le x hxS
    dsimp [a] at hx
    omega
  have hhalf_gap : ∀ x, a < x → x < m-1 → x ∉ X := by
    by_contra hn
    push_neg at hn
    obtain ⟨b, hab, hbm, hb⟩ := hn
    let T := (X ∩ Finset.Icc (a+1) (m-2))
    have hTn : T.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_Icc.mpr (by omega)⟩⟩
    let beta := T.min' hTn
    have hbeta := T.min'_mem hTn
    obtain ⟨hbetaX, hbetaI⟩ := Finset.mem_inter.mp hbeta
    obtain ⟨hbetal, hbetau⟩ := Finset.mem_Icc.mp hbetaI
    change a+1 ≤ beta at hbetal
    change beta ≤ m-2 at hbetau
    change beta ∈ X at hbetaX
    have hbeta2 : a+2 ≤ beta := by
      have hne : beta ≠ a+1 := fun he => ha1 (he ▸ hbetaX)
      omega
    have hempty (x : ℕ) (hax : a < x) (hxb : x < beta) : x ∉ X := by
      intro hx
      have hxT : x ∈ T := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
      have hh := T.min'_le x hxT
      change beta ≤ x at hh
      omega
    let z := 2*m-2-beta
    have hzb : m ≤ z ∧ z < 2*m-2 := by dsimp [z]; omega
    have hzX : z ∉ X := by
      intro hz
      have hf := (hs.2.1 beta (by omega)).2.mp ⟨hbetaX, hz⟩
      omega
    have htop : X ∩ Finset.Icc (z+1) (2*m-2)=Finset.Icc (z+1) (2*m-3-a) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hxl, hxu⟩
        refine ⟨hxl, ?_⟩
        by_contra hn
        have hy := hfull (2*m-2-x) (by omega)
        have hf := (hs.2.1 x hxu).2.mp ⟨hx, hy⟩
        dsimp [z] at hxl
        omega
      · rintro ⟨hxl, hxu⟩
        refine ⟨?_, hxl, by omega⟩
        have hy := hempty (2*m-2-x) (by omega) (by dsimp [z] at hxl; omega)
        exact (hs.2.1 x (by omega)).1.resolve_right hy
    have hz1 : z+1 ∈ X := by
      have hh : z+1 ∈ X ∩ Finset.Icc (z+1) (2*m-2) := by
        rw [htop]
        exact Finset.mem_Icc.mpr (by dsimp [z]; omega)
      exact (Finset.mem_inter.mp hh).1
    have hzupper : 2*m+z ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset hz1 hfinal.1 (by dsimp [z]; omega : z+1 ≠ 2*m-1)
      convert hh using 1 <;> omega
    have hzmiss : z ∉ restrictedSumset X := fun hz => hD z (by omega) hzX hz hzupper
    have hsplit := prefix_split X z (2*m-2) (by omega)
    rw [htop, Nat.card_Icc] at hsplit
    have hcount := hs.2.2.2.1
    have hcap := interval_capacity X 0 z (by omega) hzmiss
    simp only [Nat.sub_zero, Nat.mul_zero] at hcap
    have hbetabig : 2*a+2 ≤ beta := by dsimp [z] at hsplit hcap; omega
    have hbX : 2*a-1 ∉ X := hempty (2*a-1) (by omega) (by omega)
    have hbR : 2*a-1 ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-1) (by omega)) (by omega : a ≠ a-1)
      convert hh using 1 <;> omega
    have hbmiss : 2*m+(2*a-1) ∉ restrictedSumset X := hD (2*a-1) (by omega) hbX hbR
    have hbefore : X ∩ Finset.Icc 0 (2*a-2)=Finset.Icc 0 a := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hx0, hxu⟩
        refine ⟨hx0, ?_⟩
        by_contra hn
        exact hempty x (by omega) (by omega) hx
      · rintro ⟨hx0, hxa⟩
        exact ⟨hfull x hxa, hx0, by omega⟩
    have hall : X ∩ Finset.Icc 0 (2*m)=X := by
      apply Finset.inter_eq_left.mpr
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbound x hx⟩
    have hbc := prefix_split X (2*a-2) (2*m) (by omega)
    rw [hbefore, hall, Nat.card_Icc, hcard] at hbc
    have he : 2*a-2+1=2*a-1 := by omega
    rw [he] at hbc
    have href := interval_reflection X (2*a-1) (2*m+(2*a-1)) (by omega) hbmiss (by
      simp only [Nat.add_sub_cancel]
      rw [Nat.card_Icc]
      omega)
    have hcontra := (href.1 (2*m-2) (by omega) (by omega)).1
    have hearg : 2*m+(2*a-1)-(2*m-2)=2*a+1 := by omega
    rw [hearg] at hcontra
    exact hcontra.elim hwX (hempty (2*a+1) (by omega) (by omega))
  have hcanonical : a=m-1 := by
    by_contra hn
    have ha2 : a ≠ m-2 := by
      intro he
      exact ha1 (by convert hmid using 1 <;> omega)
    have ham3 : a ≤ m-3 := by omega
    have hmiddle (x : ℕ) (hx1 : m-1 ≤ x) (hx2 : x ≤ 2*m-3-a) : x ∈ X := by
      by_cases he : x=m-1
      · exact he ▸ hmid
      have hy := hhalf_gap (2*m-2-x) (by omega) (by omega)
      exact (hs.2.1 x (by omega)).1.resolve_right hy
    let v := m-1-a
    have hv : 2 ≤ v := by dsimp [v]; omega
    have hmav : m=a+v+1 := by dsimp [v]; omega
    by_cases hsmall : v ≤ a
    · have hbX := hhalf_gap (a+v-1) (by omega) (by omega)
      have hbR : a+v-1 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (v-1) (by omega)) (by omega : a ≠ v-1)
        convert hh using 1 <;> omega
      have hbU : 2*m+(a+v-1) ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset hmid hfinal.1 (by omega : m-1 ≠ 2*m-1)
        convert hh using 1 <;> omega
      exact hD (a+v-1) (by omega) hbX hbR hbU
    by_cases hlarge : a+2 ≤ v
    · have hbX := hhalf_gap (2*a-1) (by omega) (by omega)
      have hbR : 2*a-1 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-1) (by omega)) (by omega : a ≠ a-1)
        convert hh using 1 <;> omega
      have hbU := interval_restricted_mem X (m-1) (2*m-3-a) (2*m+(2*a-1)) hmiddle (by omega) (by omega)
      exact hD (2*a-1) (by omega) hbX hbR hbU
    · have hve : v=a+1 := by omega
      have hbX := hhalf_gap (2*a-3) (by omega) (by omega)
      have hbR : 2*a-3 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-3) (by omega)) (by omega : a ≠ a-3)
        convert hh using 1 <;> omega
      have hbU : 2*m+(2*a-3) ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hmiddle (3*a) (by omega) (by omega))
          (hmiddle (3*a+1) (by omega) (by omega)) (by omega : 3*a ≠ 3*a+1)
        convert hh using 1 <;> omega
      exact hD (2*a-3) (by omega) hbX hbR hbU
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hxb := hbound x hx
    by_cases hxl : x ≤ m-1
    · exact Or.inl ⟨Nat.zero_le _, hxl⟩
    right
    by_contra hn
    have hxw : x ≤ 2*m-2 := by omega
    have hy := hfull (2*m-2-x) (by omega)
    have hf := (hs.2.1 x hxw).2.mp ⟨hx, hy⟩
    omega
  · rintro (⟨_, hx⟩ | rfl | rfl)
    · exact hfull x (by omega)
    · exact hfinal.1
    · exact hfinal.2

set_option maxHeartbeats 2000000 in
lemma two_even_fibers_impossible (X : Finset ℕ) (m w : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (hw : 4 ≤ w) (hwd : w ≤ 2*m-4)
    (h1 : 1 ∈ X) (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hwX : w ∉ X) (hwR : w ∉ restrictedSumset X) (hwU : 2*m+w ∉ restrictedSumset X)
    (htR : 2*m-2 ∉ restrictedSumset X) (htU : 4*m-2 ∉ restrictedSumset X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (hD : ∀ z, z < 2*m → z ∉ X → z ∈ restrictedSumset X →
      2*m+z ∈ restrictedSumset X → z=w-1) : False := by
  have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
  have hp := hs.1 (by omega)
  let a := w/2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hwa : w=2*a := by dsimp [a]; omega
  have hnextX : w+1 ∉ X := by
    intro hh
    have he : 2*m+w-(w+1)=2*m-1 := by omega
    have hf := (hs.2.2.1 (w+1) (by omega) (by omega)).2.mp ⟨hh, by rw [he]; exact hfinal.1⟩
    omega
  have hn := even_upper_neighbor X (2*m) w (by omega) hbound (by omega) (by omega) hwX hwR hwU
  have hnextR : w+1 ∉ restrictedSumset X := by
    intro hh
    have he := hD (w+1) (by omega) hnextX hh (by simpa [Nat.add_assoc] using hn.1)
    omega
  have hfull (x : ℕ) (hx : x ≤ a) : x ∈ X :=
    (hn.2 hnextX).mp hnextR (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx⟩)
  have hempty (x : ℕ) (hax : a < x) (hxw : x ≤ 2*a+1) : x ∉ X := by
    by_cases he : x=2*a+1
    · simpa only [he, ← hwa] using hnextX
    intro hx
    have hy := hfull (w-x) (by omega)
    have hf := (hs.2.1 x (by omega)).2.mp ⟨hx, hy⟩
    omega
  have htX := hgap (2*m-2) (by omega) (by omega)
  have ht := boundary_saturation X (2*m) (2*m-2) (Or.inl (by omega)) hbound (by omega)
    htX htR (by
      have he : 2*m+(2*m-2)=4*m-2 := by omega
      rw [he]
      exact htU)
  have hmid : m-1 ∈ X := ((ht.2.1 (m-1) (by omega)).2.mpr (by omega)).1
  have hma : 2*a+2 ≤ m-1 := by
    have hami : a < m-1 := by omega
    by_contra hn
    exact hempty (m-1) hami (by omega) hmid
  have hme : m-1=2*a+2 := by
    by_contra he
    have hbig : 2*a+2 < m-1 := by omega
    have hsmallX : 2*a+2 ∈ X := by
      have hf := (hs.2.2.1 (2*a+2) (by omega) (by omega)).1
      have harg : 2*m+w-(2*a+2)=2*m-2 := by omega
      rw [harg] at hf
      exact hf.resolve_right htX
    let z := 2*m-4-2*a
    have hzb : m ≤ z ∧ z < 2*m-2 := by dsimp [z]; omega
    have hzX : z ∉ X := by
      intro hz
      have harg : 2*m-2-(2*a+2)=z := by dsimp [z]; omega
      have hf := (ht.2.1 (2*a+2) (by omega)).2.mp ⟨hsmallX, by rw [harg]; exact hz⟩
      omega
    have htop : X ∩ Finset.Icc (z+1) (2*m-2)=Finset.Icc (z+1) (2*m-3-a) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hxl, hxu⟩
        refine ⟨hxl, ?_⟩
        by_contra hn
        have hy := hfull (2*m-2-x) (by omega)
        have hf := (ht.2.1 x hxu).2.mp ⟨hx, hy⟩
        dsimp [z] at hxl
        omega
      · rintro ⟨hxl, hxu⟩
        refine ⟨?_, hxl, by omega⟩
        have hy := hempty (2*m-2-x) (by omega) (by dsimp [z] at hxl; omega)
        exact (ht.2.1 x (by omega)).1.resolve_right hy
    have hz1 : z+1 ∈ X := by
      have hh : z+1 ∈ X ∩ Finset.Icc (z+1) (2*m-2) := by
        rw [htop]
        exact Finset.mem_Icc.mpr (by dsimp [z]; omega)
      exact (Finset.mem_inter.mp hh).1
    have hzU : 2*m+z ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset hz1 hfinal.1 (by dsimp [z]; omega : z+1 ≠ 2*m-1)
      convert hh using 1 <;> omega
    have hzR : z ∉ restrictedSumset X := by
      intro hh
      have hf := hD z (by omega) hzX hh hzU
      dsimp [z] at hf
      omega
    have hsplit := prefix_split X z (2*m-2) (by omega)
    rw [htop, Nat.card_Icc] at hsplit
    have hcount := ht.2.2.2.1
    have hzc : (Finset.Icc 0 z).card ≤ 2*(X ∩ Finset.Icc 0 z).card := by
      rw [Nat.card_Icc]
      dsimp [z] at hsplit ⊢
      omega
    have hzr := interval_reflection X 0 z (by omega) hzR (by simpa using hzc)
    have hzmid : z/2 ∈ X := ((hzr.1 (z/2) (by omega) (by omega)).2.mpr (by dsimp [z]; omega)).1
    have hum : m+a ∈ X := ((hs.2.2.1 (m+a) (by omega) (by omega)).2.mpr (by omega)).1
    have hh := add_mem_restrictedSumset hzmid hum (by dsimp [z]; omega : z/2 ≠ m+a)
    apply htR
    convert hh using 1 <;> dsimp [z] <;> omega
  have hmiddle (x : ℕ) (hx1 : 2*a+2 ≤ x) (hx2 : x ≤ 3*a+3) : x ∈ X := by
    by_cases he : x=2*a+2
    · convert hmid using 1 <;> omega
    have hy := hempty (2*m-2-x) (by omega) (by omega)
    exact (ht.2.1 x (by omega)).1.resolve_right hy
  have ha5 : 5 ≤ a := by
    by_contra hn
    exact hgap (3*a+3) (by omega) (by omega) (hmiddle (3*a+3) (by omega) le_rfl)
  have hbX := hempty (2*a-3) (by omega) (by omega)
  have hbR : 2*a-3 ∈ restrictedSumset X := by
    have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-3) (by omega)) (by omega : a ≠ a-3)
    convert hh using 1 <;> omega
  have hbU : 2*m+(2*a-3) ∈ restrictedSumset X := by
    have hh := add_mem_restrictedSumset (hmiddle (3*a) (by omega) (by omega))
      (hmiddle (3*a+3) (by omega) (by omega)) (by omega : 3*a ≠ 3*a+3)
    convert hh using 1 <;> omega
  have hf := hD (2*a-3) (by omega) hbX hbR hbU
  omega

set_option maxHeartbeats 800000 in
lemma even_equality_reflected (X : Finset ℕ) (m : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (heq : (restrictedSumset X).card+1=3*m) :
    X=Finset.Icc 0 (m-1) ∪ {2*m-1,2*m} := by
  classical
  let R := restrictedSumset X
  let W := (Finset.range (2*m+1) \ X).filter (fun z => z ∉ R ∧ 2*m+z ∉ R)
  let D := (Finset.range (2*m+1) \ X).filter (fun z => z ∈ R ∧ 2*m+z ∈ R)
  have hf := boundary_fibers X (2*m) (by omega) h0 hfinal.2 hbound (Or.inl (by omega))
  have hcases : (W.card=1 ∧ D=∅) ∨ (W.card=2 ∧ D.card=1) := hf.2.2 (by omega) |>.2 (by omega)
  have wi (w : ℕ) (hw : w ∈ W) : 4 ≤ w ∧ w ≤ 2*m-2 ∧ w%2=0 ∧ w ∉ X ∧ w ∉ R ∧ 2*m+w ∉ R := by
    obtain ⟨hwH, hwR, hwU⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwX⟩ := Finset.mem_sdiff.mp hwH
    have hwle := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwX (he ▸ h0)
    have hw2 : w ≠ 2 := fun he => hwX (he ▸ h2)
    have hwd : w ≠ 2*m := fun he => hwX (he ▸ hfinal.2)
    have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
    have hp := hs.1 (by omega)
    exact ⟨by omega, by omega, hp, hwX, hwR, hwU⟩
  have pred_hole (w : ℕ) (hw : w ∈ W) : w-1 ∉ X := by
    obtain ⟨hw4, hwd, hp, hwX, hwR, hwU⟩ := wi w hw
    intro hh
    have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
    have hf := (hs.2.1 1 (by omega)).2.mp ⟨h1, hh⟩
    omega
  have pred_double (w : ℕ) (hw : w ∈ W) (hwd : w ≤ 2*m-4) : w-1 ∈ D := by
    obtain ⟨hw4, _, hp, hwX, hwR, hwU⟩ := wi w hw
    have hn := pred_hole w hw
    have hlo := (even_lower_neighbor X (2*m) w (by omega) hbound (by omega) (by omega) hwX hwR hwU).2
    have hhi : 2*m+w-1 ∈ R := by
      by_contra hnot
      have hfull := (even_upper_block X (2*m) w (by omega) hbound (by omega) hwX hwR hwU hn).mp hnot
      exact hgap (2*m-2) (by omega) (by omega) (hfull (Finset.mem_Icc.mpr (by omega)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩, hlo, ?_⟩
    have he : 2*m+(w-1)=2*m+w-1 := by omega
    rw [he]
    exact hhi
  rcases hcases with ⟨hW, hD⟩ | ⟨hW, hD⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0<W.card by omega)
    obtain ⟨hw4, hwd, hp, hwX, hwR, hwU⟩ := wi w hw
    have hwe : w=2*m-2 := by
      by_contra hn
      have hh := pred_double w hw (by omega)
      rw [hD] at hh
      simpa using hh
    apply terminal_single_fiber X m hm hcard hbound hfinal
    · simpa only [hwe] using hwR
    · have he : 2*m+w=4*m-2 := by omega
      simpa only [he] using hwU
    · exact hgap
    · intro z hz hzX hzR hzU
      have hh : z ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hzX⟩, hzR, hzU⟩
      rw [hD] at hh
      simpa using hh
  · obtain ⟨w, hw, v, hv, hwv⟩ : ∃ w ∈ W, ∃ v ∈ W, w<v := by
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1<W.card)
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact ⟨u, hu, v, hv, hh⟩
      · exact ⟨v, hv, u, hu, hh⟩
    obtain ⟨hw4, hwd, hwp, hwX, hwR, hwU⟩ := wi w hw
    obtain ⟨hv4, hvd, hvp, hvX, hvR, hvU⟩ := wi v hv
    have hwd4 : w ≤ 2*m-4 := by omega
    have hpred := pred_double w hw hwd4
    have huniq (z : ℕ) (hz : z ∈ D) : z=w-1 := Finset.card_le_one.mp hD.le z hz _ hpred
    have hve : v=2*m-2 := by
      by_contra hn
      have he := huniq (v-1) (pred_double v hv (by omega))
      omega
    exfalso
    apply two_even_fibers_impossible X m w hm hcard hbound hw4 hwd4 h1 hfinal hwX hwR hwU
    · simpa only [hve] using hvR
    · have he : 2*m+v=4*m-2 := by omega
      simpa only [he] using hvU
    · exact hgap
    · intro z hz hzX hzR hzU
      exact huniq z (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hzX⟩, hzR, hzU⟩)

lemma strict_even_boundary_reflected (P : Finset ℕ) (d : ℕ)
    (hn : 4 ≤ P.card) (hd : d+4=2*P.card)
    (h0 : 0 ∈ P) (h1 : 1 ∉ P) (hd2 : d-2 ∈ P) (hd1 : d-1 ∈ P) (hdP : d ∈ P)
    (hb : ∀ z ∈ P, z ≤ d) : 3*P.card-6 ≤ (restrictedSumset P).card := by
  let X := P.image (fun z => d-z)
  have hc : X.card=P.card := reflect_card P d hb
  have hr : (restrictedSumset X).card=(restrictedSumset P).card := reflect_sum_card P d hb
  have hXb : ∀ z ∈ X, z ≤ d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hXgap : d-1 ∉ X := by rwa [reflected_member P d 1 hb (by omega)]
  have hh := strict_even_boundary X d (by omega) (by omega)
    (Finset.mem_image.mpr ⟨d, hdP, by omega⟩)
    (Finset.mem_image.mpr ⟨d-1, hd1, by omega⟩)
    (Finset.mem_image.mpr ⟨d-2, hd2, by omega⟩)
    (Finset.mem_image.mpr ⟨0, h0, by omega⟩) hXgap hXb
  omega

lemma even_boundary_equality (P : Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hcard : P.card=p)
    (h0 : 0 ∈ P) (hd : 2*p-4 ∈ P) (hb : ∀ z ∈ P, z ≤ 2*p-4)
    (hfinal : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hseed : 1 ∉ P ∨ (1 ∈ P ∧ ∀ z, 2 ≤ z → z ≤ 7 → z ∉ P))
    (heq : (restrictedSumset P).card=3*p-7) :
    P={0,1} ∪ Finset.Icc (p-1) (2*p-4) := by
  rcases hseed with h1 | ⟨h1, hgap⟩
  · have hh := strict_even_boundary_reflected P (2*p-4) (by omega) (by omega) h0 h1
      (by convert hfinal.1 using 1 <;> omega) (by convert hfinal.2 using 1 <;> omega) hd hb
    omega
  let X := P.image (fun z => 2*p-4-z)
  have hXc : X.card=p := (reflect_card P (2*p-4) hb).trans hcard
  have hr : (restrictedSumset X).card=(restrictedSumset P).card := reflect_sum_card P (2*p-4) hb
  have hXb : ∀ z ∈ X, z ≤ 2*(p-2) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hXgap (z : ℕ) (hz1 : 2*(p-2)-7 ≤ z) (hz2 : z ≤ 2*(p-2)-2) : z ∉ X := by
    intro hz
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hz
    have := hb x hx
    exact hgap x (by omega) (by omega) hx
  have he := even_equality_reflected X (p-2) (by omega) (by omega) hXb
    (Finset.mem_image.mpr ⟨2*p-4, hd, by omega⟩)
    (Finset.mem_image.mpr ⟨2*p-5, hfinal.2, by omega⟩)
    (Finset.mem_image.mpr ⟨2*p-6, hfinal.1, by omega⟩)
    ⟨Finset.mem_image.mpr ⟨1, h1, by omega⟩, Finset.mem_image.mpr ⟨0, h0, by omega⟩⟩
    hXgap (by omega)
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  by_cases hx : x ≤ 2*p-4
  · have hh := reflected_member P (2*p-4) x hb hx
    change 2*p-4-x ∈ X ↔ x ∈ P at hh
    rw [he] at hh
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hh
    rw [← hh]
    omega
  · have hn : x ∉ P := fun h => hx (hb x h)
    simp only [hn, false_iff]
    omega

lemma canonical_boundary_sums (p : ℕ) (hp : 9 ≤ p) :
    restrictedSumset ({0,1} ∪ Finset.Icc (p-1) (2*p-4)) =
      {1} ∪ Finset.Icc (p-1) (2*p-3) ∪ Finset.Icc (2*p-1) (4*p-9) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_restricted_lt.mp hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha hb ⊢
    omega
  · intro hz
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hz
    rcases hz with (hz | hz) | hz
    · subst z
      exact add_mem_restrictedSumset (by simp) (by simp) (by omega : (0:ℕ) ≠ 1)
    · by_cases hzl : z ≤ 2*p-4
      · have hzP : z ∈ ({0,1} ∪ Finset.Icc (p-1) (2*p-4) : Finset ℕ) :=
          Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))
        have hh := add_mem_restrictedSumset (by simp : 0 ∈ ({0,1} ∪ Finset.Icc (p-1) (2*p-4) : Finset ℕ)) hzP (by omega)
        simpa using hh
      · have he : z=1+(2*p-4) := by omega
        rw [he]
        exact add_mem_restrictedSumset (by simp) (Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))) (by omega)
    · exact interval_restricted_mem _ (p-1) (2*p-4) z
        (fun x hxl hxu => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hxl,hxu⟩)) (by omega) (by omega)

lemma odd_double_cancel (L : ℕ) [NeZero L] (hodd : L % 2 = 1) (x y : ZMod L)
    (he : x + x = y + y) : x = y := by
  have hh : (x - y) + (x - y) = 0 := by linear_combination he
  have hv := H2Proof.double_val (x - y) 0 hh
  simp only [ZMod.val_zero, Nat.zero_add] at hv
  have hz : (x - y).val = 0 := by omega
  have hz' : x - y = 0 := by
    apply ZMod.val_injective L
    simpa only [ZMod.val_zero] using hz
  exact sub_eq_zero.mp hz'

lemma cyclic_reflection_or (L : ℕ) [NeZero L] (B : Finset (ZMod L))
    (hc : B.card = L / 2 + 1) (s : ZMod L)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) (x : ZMod L) :
    x ∈ B ∨ s - x ∈ B := by
  classical
  have hh := (H2Proof.cyclic_reflection L B hc s hs).1 x
  by_cases hx : x ∈ B
  · exact Or.inl hx
  · right
    by_contra hy
    rw [if_neg hx, if_neg hy] at hh
    split_ifs at hh <;> omega

lemma cyclic_shift_present (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hxa : x ≠ a) : x + (b + b - (a + a)) ∈ B := by
  have hy : a + a - x ∉ B := by
    intro hy
    have he := ha x hx (a + a - x) hy (by abel)
    have hh : x + x = a + a := by linear_combination he
    exact hxa (odd_double_cancel L hodd x a hh)
  have hh := (cyclic_reflection_or L B hc (b + b) hb (a + a - x)).resolve_left hy
  have he : b + b - (a + a - x) = x + (b + b - (a + a)) := by abel
  rwa [he] at hh

lemma odd_translation (n : ℕ) [NeZero n] (hodd : n%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u v : ZMod n)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y) :
    ∀ x, (if x+(v+v-(u+u)) ∈ B then (1:ℤ) else 0) - (if x ∈ B then 1 else 0) =
      (if x=u+u-v then 1 else 0) - (if x=u then 1 else 0) := by
  classical
  intro x
  have h1 := (H2Proof.cyclic_reflection n B hc (u+u) hu).1 x
  have h2 := (H2Proof.cyclic_reflection n B hc (v+v) hv).1 (u+u-x)
  have e1 : x+x=u+u ↔ x=u := ⟨odd_double_cancel n hodd x u, fun h => by rw [h]⟩
  have e2 : (u+u-x)+(u+u-x)=v+v ↔ x=u+u-v := by
    constructor
    · intro h
      have he := odd_double_cancel n hodd (u+u-x) v h
      linear_combination -he
    · intro h
      rw [h]
      abel
  have ea : v+v-(u+u-x)=x+(v+v-(u+u)) := by abel
  simp only [e1] at h1
  simp only [e2, ea] at h2
  omega

lemma odd_constant_classes (n h : ℕ) [NeZero n] (f : ZMod n → ℤ) (u v : ZMod n)
    (hstep : (h : ZMod n)=v+v-(u+u))
    (hclass : u.val%(n.gcd h)=v.val%(n.gcd h))
    (hd : ∀ x, f (x+(h : ZMod n))-f x=
      (if x=u+u-v then 1 else 0)-(if x=u then 1 else 0)) :
    ∀ x y, x.val%(n.gcd h)=y.val%(n.gcd h) →
      x.val%(n.gcd h) ≠ u.val%(n.gcd h) → f x=f y := by
  classical
  let q := n.gcd h
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero (NeZero.ne n))
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h
  have hqh : q ∣ h := Nat.gcd_dvd_right n h
  have hexc : (u+u-v).val%q=u.val%q := by
    rw [residue_eq_cast hqn] at hclass ⊢
    simp only [map_add, map_sub]
    linear_combination hclass
  let F := fun x : ZMod n => if x.val%q=u.val%q then (0:ℤ) else f x
  have hFp : Function.Periodic F (h : ZMod n) := by
    intro x
    have hshift := residue_add_multiple hqn x h hqh
    dsimp [F]
    rw [hshift]
    by_cases hx : x.val%q=u.val%q
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      have hn1 : x ≠ u+u-v := fun he => hx (he ▸ hexc)
      have hn2 : x ≠ u := fun he => hx (by rw [he])
      have hh := hd x
      rw [if_neg hn1, if_neg hn2] at hh
      omega
  have hFq := periodic_gcd n h F hFp
  intro x y hxy hx
  change x.val%q=y.val%q at hxy
  change x.val%q ≠ u.val%q at hx
  have hy : y.val%q ≠ u.val%q := by rw [← hxy]; exact hx
  have hh := periodic_residue n q F hFq x y hxy
  simpa only [F, if_neg hx, if_neg hy] using hh

set_option maxHeartbeats 1000000 in
lemma odd_two_missing_structure (n : ℕ) [NeZero n] (hodd : n%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u v : ZMod n) (huv : u ≠ v)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y) :
    let h := v+v-(u+u)
    let q := n.gcd h.val
    let r := n/q
    q%2=1 ∧ r%2=1 ∧ 3 ≤ r ∧ u.val%q=v.val%q ∧
    (∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B)) ∧
    (Finset.univ.filter (fun x : ZMod n => x.val%q=u.val%q ∧ x ∈ B))=
      (Finset.range (r/2+1)).image (fun i : ℕ => v+(i : ZMod n)*h) ∧
    v+(r/2 : ℕ)•h=u := by
  classical
  let h := v+v-(u+u)
  let q := n.gcd h.val
  let r := n/q
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left h.val (Nat.pos_of_ne_zero (NeZero.ne n))
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h.val
  have hqh : q ∣ h.val := Nat.gcd_dvd_right n h.val
  have hqodd : q%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).of_dvd_nat hqn)
  have hrdiv : r ∣ n := ⟨q, (Nat.div_mul_cancel hqn).symm⟩
  have hrodd : r%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).of_dvd_nat hrdiv)
  have horder : addOrderOf h=r := by
    have hh := ZMod.addOrderOf_coe h.val (NeZero.ne n)
    simpa only [ZMod.natCast_zmod_val] using hh
  have hrpos : 0 < r := by rw [← horder]; exact addOrderOf_pos h
  have hnzero : h ≠ 0 := by
    intro hh
    apply huv
    exact odd_double_cancel n hodd u v (by dsimp [h] at hh; linear_combination -hh)
  have hr3 : 3 ≤ r := by
    have hperiod := addOrderOf_nsmul_eq_zero h
    rw [horder] at hperiod
    by_contra hn
    have he : r=1 := by omega
    rw [he, one_nsmul] at hperiod
    exact hnzero hperiod
  let ψ := ZMod.castHom hqn (ZMod q)
  have hψh : ψ h=0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val h]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff h.val q).mpr hqh
  have hψuv : ψ u=ψ v := by
    apply odd_double_cancel q hqodd
    dsimp [h] at hψh
    simp only [map_sub, map_add] at hψh
    linear_combination -hψh
  have huvclass : u.val%q=v.val%q := (residue_eq_cast hqn u v).mpr hψuv
  have hconst : ∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy hx
    have hh := odd_constant_classes n h.val (fun z => if z ∈ B then (1:ℤ) else 0) u v
      (ZMod.natCast_zmod_val h) huvclass (by
        intro z
        simpa only [ZMod.natCast_zmod_val] using odd_translation n hodd B hc u v hu hv z) x y hxy hx
    split_ifs at hh <;> simp_all
  have hvB : v ∈ B := by
    have hh := cyclic_reflection_or n B hc (v+v) hv v
    simpa only [add_sub_cancel_left, or_self] using hh
  have hpres : ∀ i : ℕ, i ≤ r/2 → v+(i : ZMod n)*h ∈ B := by
    intro i
    induction i with
    | zero => simpa using hvB
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hne : v+(i : ZMod n)*h ≠ u := by
        intro he
        have hm : (2*i+1)•h=0 := by
          rw [nsmul_eq_mul]
          push_cast
          have hhe : h=v+v-(u+u) := rfl
          linear_combination 2*he+hhe
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hm
        rw [horder] at hdvd
        have hh := Nat.le_of_dvd (by omega : 0 < 2*i+1) hdvd
        omega
      have hh := cyclic_shift_present n hodd B hc u v (v+(i : ZMod n)*h) hu hv hp hne
      convert hh using 1
      dsimp [h]
      push_cast
      ring
  let C := Finset.univ.filter (fun x : ZMod n => x.val%q=u.val%q)
  let V := (Finset.range (r/2+1)).image (fun i : ℕ => v+(i : ZMod n)*h)
  have hVC : V ⊆ C.filter (fun x => x ∈ B) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpres i (by omega)⟩
    rw [residue_eq_cast hqn]
    change ψ (v+(i : ZMod n)*h)=ψ u
    simp only [map_add, map_mul, hψh, mul_zero, add_zero]
    exact hψuv.symm
  have hVc : V.card=r/2+1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply nsmul_injOn_Iio_addOrderOf (x := h) (by change i < addOrderOf h; omega)
      (by change j < addOrderOf h; omega)
    simpa only [nsmul_eq_mul] using add_left_cancel he
  have hCreflect : ∀ x, x ∈ C ↔ u+u-x ∈ C := by
    intro x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [residue_eq_cast hqn, residue_eq_cast hqn]
    change ψ x=ψ u ↔ ψ (u+u-x)=ψ u
    simp only [map_sub, map_add]
    constructor <;> intro hh <;> linear_combination -hh
  have hCc : C.card=r := residue_class_card n q (u.val%q) hqpos hqn (Nat.mod_lt _ hqpos)
  have hF : C.filter (fun x => x+x=u+u)={u} := by
    ext x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hh
      exact odd_double_cancel n hodd x u hh.2
    · intro he
      subst x
      exact ⟨rfl, rfl⟩
  have hCcB := reflection_count n B C hc (u+u) hu hCreflect
  rw [hCc, hF, Finset.card_singleton] at hCcB
  have hCV : C.filter (fun x => x ∈ B)=V := (Finset.eq_of_subset_of_card_le hVC (by omega)).symm
  have hlast : v+(r/2 : ℕ)•h=u := by
    apply odd_double_cancel n hodd
    have hperiod := addOrderOf_nsmul_eq_zero h
    rw [horder, nsmul_eq_mul] at hperiod
    have hr : r=2*(r/2)+1 := by omega
    rw [hr] at hperiod
    push_cast at hperiod
    rw [nsmul_eq_mul]
    have hhe : h=v+v-(u+u) := rfl
    linear_combination hperiod-hhe
  refine ⟨hqodd, hrodd, hr3, huvclass, hconst, ?_, hlast⟩
  convert hCV using 1
  ext x
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

set_option maxHeartbeats 600000 in
lemma odd_full_classes (n q : ℕ) [NeZero n] [NeZero q] (hqn : q ∣ n) (hqodd : q%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u : ZMod n)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hconst : ∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B)) :
    let ψ := ZMod.castHom hqn (ZMod q)
    ∃ U : Finset (ZMod q), U.card=q/2 ∧ ψ u ∉ U ∧
      (∀ x, ψ x ≠ ψ u → (x ∈ B ↔ ψ x ∈ U)) ∧
      (∀ a, a ≠ ψ u → (a ∈ U ↔ ψ u+ψ u-a ∉ U)) := by
  classical
  let ψ := ZMod.castHom hqn (ZMod q)
  let c := ψ u
  let U := Finset.univ.filter (fun a : ZMod q => a ≠ c ∧ (a.val : ZMod n) ∈ B)
  have hlift (a : ZMod q) : ψ (a.val : ZMod n)=a := by simp [ψ]
  have hcU : c ∉ U := by simp [U]
  have hmem (x : ZMod n) (hx : ψ x ≠ c) : x ∈ B ↔ ψ x ∈ U := by
    have he : x.val%q=((ψ x).val : ZMod n).val%q := by
      apply (residue_eq_cast hqn _ _).mpr
      rw [hlift]
    have hn : x.val%q ≠ u.val%q := fun he => hx ((residue_eq_cast hqn _ _).mp he)
    have hh := hconst x ((ψ x).val : ZMod n) he hn
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hx, hh.mp h⟩, fun h => hh.mpr h.2⟩
  have hpair (a : ZMod q) (ha : a ≠ c) : a ∈ U ↔ c+c-a ∉ U := by
    have hna : c+c-a ≠ c := by intro he; apply ha; linear_combination -he
    let x : ZMod n := a.val
    have hx : ψ x ≠ c := by simpa only [x, hlift] using ha
    have hy : ψ (u+u-x) ≠ c := by simpa only [map_sub, map_add, x, hlift] using hna
    have hmx : x ∈ B ↔ a ∈ U := by simpa only [x, hlift] using hmem x hx
    have hmy : u+u-x ∈ B ↔ c+c-a ∈ U := by
      simpa only [map_sub, map_add, x, hlift] using hmem (u+u-x) hy
    constructor
    · intro haU hbU
      have he := hu x (hmx.mpr haU) (u+u-x) (hmy.mpr hbU) (by abel)
      have heq := congrArg ψ he
      simp only [map_sub, map_add, x, hlift] at heq
      apply ha
      exact odd_double_cancel q hqodd a c (by linear_combination heq)
    · intro hbU
      have hor := cyclic_reflection_or n B hc (u+u) hu x
      exact hmx.mp (hor.resolve_right (fun hh => hbU (hmy.mp hh)))
  let V := U.image (fun a => c+c-a)
  have hVc : V.card=U.card := Finset.card_image_of_injective _ (fun x y he => sub_right_injective he)
  have hd : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hb
    have hbc : b ≠ c := (Finset.mem_filter.mp hb).2.1
    exact (hpair b hbc).mp hb (he.symm ▸ ha)
  have hunion : U ∪ V=Finset.univ.erase c := by
    ext a
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (ha | ha)
      · exact (Finset.mem_filter.mp ha).2.1
      · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
        have hbc := (Finset.mem_filter.mp hb).2.1
        intro hac
        apply hbc
        linear_combination -he-hac
    · intro ha
      by_cases haU : a ∈ U
      · exact Or.inl haU
      · right
        have hbc : c+c-a ≠ c := by intro he; apply ha; linear_combination -he
        have hb : c+c-a ∈ U := (hpair (c+c-a) hbc).mpr (by simpa only [sub_sub_cancel] using haU)
        exact Finset.mem_image.mpr ⟨c+c-a, hb, by abel⟩
  have hcount := Finset.card_union_of_disjoint hd
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card, hVc] at hcount
  refine ⟨U, by omega, hcU, hmem, hpair⟩

lemma odd_boundary_equality (C : Finset ℕ) (L : ℕ) [NeZero L]
    (hk : 3 ≤ C.card) (h0 : 0 ∈ C) (hL : L ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) (heq : (restrictedSumset C).card = 3 * C.card - 7) :
    let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
    B.card = L / 2 + 1 ∧
    (∀ w, w < L → w ∉ C → w ∈ restrictedSumset C → L + w ∈ restrictedSumset C → False) ∧
    (∃ a b : ZMod L, a ≠ b ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y) ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = b + b → x = y)) ∧
    ¬(∀ x ∈ B, ∀ y ∈ B, x + y = 0 → x = y) := by
  classical
  let R := restrictedSumset C
  let W := (Finset.range (L + 1) \ C).filter (fun w => w ∉ R ∧ L + w ∉ R)
  let D := (Finset.range (L + 1) \ C).filter (fun w => w ∈ R ∧ L + w ∈ R)
  let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
  have hLp : 0 < L := by omega
  have hc := H2Proof.gap_count C L hLp h0 hL hbound
  change R.card + W.card + 2 = L + C.card + D.card at hc
  have hw := H2Proof.gap_bound C L hLp hL hbound (by omega)
  change W.card ≤ 2 at hw
  change R.card = 3 * C.card - 7 at heq
  have hWc : W.card = 2 := by omega
  have hDc : D.card = 0 := by omega
  have hBc : B.card = L / 2 + 1 := by
    rw [H2Proof.cyclic_image_card C L hL hbound]
    omega
  have hW (w : ℕ) (hw : w ∈ W) : 0 < w ∧ w < L ∧ w ∉ R ∧ L + w ∉ R := by
    obtain ⟨hwH, hwR, hwLR⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwC⟩ := Finset.mem_sdiff.mp hwH
    have hi := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwC (he ▸ h0)
    have hwL : w ≠ L := fun he => hwC (he ▸ hL)
    exact ⟨by omega, by omega, hwR, hwLR⟩
  obtain ⟨w, hwW, z, hzW, hwz⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  have hwi := hW w hwW
  have hzi := hW z hzW
  have hwMiss := H2Proof.nat_cyclic_missing C L w hbound hwi.2.1 hwi.2.2.1 hwi.2.2.2
  have hzMiss := H2Proof.nat_cyclic_missing C L z hbound hzi.2.1 hzi.2.2.1 hzi.2.2.2
  have hwzCast : (w : ZMod L) ≠ (z : ZMod L) := fun he =>
    hwz (H2Proof.cast_injective_below L hwi.2.1 hzi.2.1 he)
  have hw0Cast : (w : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hwi.2.1 hLp (show (w : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  have hz0Cast : (z : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hzi.2.1 hLp (show (z : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  refine ⟨hBc, ?_, ?_, ?_⟩
  · intro v hv hvC hvR hvLR
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hvC⟩, hvR, hvLR⟩⟩
    omega
  · obtain ⟨a, ha⟩ := (H2Proof.cyclic_reflection L B hBc (w : ZMod L) hwMiss).2
    obtain ⟨b, hb⟩ := (H2Proof.cyclic_reflection L B hBc (z : ZMod L) hzMiss).2
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro he
      exact hwzCast (ha.symm.trans ((congrArg (fun x => x + x) he).trans hb))
    · simpa only [ha] using hwMiss
    · simpa only [hb] using hzMiss
  · intro hzero
    have hh := H2Proof.cyclic_missing_bound L B ({(w : ZMod L), (z : ZMod L), 0}) hBc (by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hwMiss
      · exact hzMiss
      · exact hzero)
    have hcc : ({(w : ZMod L), (z : ZMod L), 0} : Finset (ZMod L)).card = 3 := by
      simp [hwzCast, hw0Cast, hz0Cast]
    omega

lemma cyclic_unit_two_missing (M : ℕ) (hM : 3 ≤ M)
    (B : Finset (ZMod (2*M+1))) (hc : B.card=M+1) (u v : ZMod (2*M+1)) (huv : u ≠ v)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y)
    (hu0 : u+u ≠ 0) (hv0 : v+v ≠ 0)
    (hq : (2*M+1).gcd (v+v-(u+u)).val=1)
    (h0 : 0 ∈ B) (h1 : -1 ∉ B) (h2 : -2 ∈ B) (h3 : -3 ∈ B)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ B → (j : ZMod (2*M+1)) ∈ B → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 → ((z : ZMod (2*M+1)) ∈ B ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have hhalf : (2*M+1)/2=M := by omega
  have hs := odd_two_missing_structure (2*M+1) (by omega) B (by omega) u v huv hu hv
  dsimp only at hs
  have he := hs.2.2.2.2.2.1
  have hlast := hs.2.2.2.2.2.2
  rw [hq, Nat.div_one, hhalf] at he hlast
  have hBe : B=(Finset.range (M+1)).image (fun i : ℕ => v+(i : ZMod (2*M+1))*(v+v-(u+u))) := by
    convert he using 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_one, and_true, true_and]
  have hunit : IsUnit (v+v-(u+u)) := by
    rw [← ZMod.natCast_zmod_val (v+v-(u+u))]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    change (v+v-(u+u)).val.gcd (2*M+1)=1
    rw [Nat.gcd_comm]
    exact hq
  obtain ⟨s, hse⟩ := hunit
  apply cyclic_half_obstruction M hM B v s ?_ h0 ?_ ?_ h1 h2 h3 hsparse
  · intro x
    rw [hBe]
    simp only [Finset.mem_image, Finset.mem_range, hse]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨i, by omega, he⟩
  · intro he
    exact hv0 (by rw [he]; simp)
  · rw [hse, ← nsmul_eq_mul, hlast]
    intro he
    exact hu0 (by rw [he]; simp)

lemma full_class_partial_sum (P : Finset ℕ) (n q r c u a b : ℕ)
    (hq : 0 < q) (hn : n=q*r) (hc : c < q) (hu : u < q) (huc : u ≠ c)
    (hab : a < b) (hbn : b < n) (haP : a ∈ P) (hbP : b ∈ P)
    (hac : a%q=c) (hbc : b%q=c)
    (hfull : ∀ z, z < n → z%q=u → z ∈ P)
    (hempty : ∀ z, z < n → z%q=(c+u)%q → z ∉ P)
    (hD : ∀ z, z < n → z ∉ P → z ∈ restrictedSumset P → n+z ∈ restrictedSumset P → False) : False := by
  have had := Nat.mod_add_div a q
  have hbd := Nat.mod_add_div b q
  rw [hac] at had
  rw [hbc] at hbd
  have hquot : a/q < b/q := by
    by_contra hh
    have he := Nat.mul_le_mul_left q (by omega : b/q ≤ a/q)
    omega
  have hbquot : b/q < r := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
  let j := b/q-a/q
  have hj : 1 ≤ j ∧ j < r := (show ∀ A B R : ℕ, A < B → B < R → 1 ≤ B-A ∧ B-A < R by
    intro A B R hAB hBR
    omega) _ _ _ hquot hbquot
  have hstep : b=a+j*q := by
    have hh : a/q+j=b/q := by dsimp [j]; omega
    have he := congrArg (fun t => q*t) hh
    nlinarith only [had, hbd, he]
  let z := u+(r-j)*q
  have hzn : z < n := by
    have hh := Nat.mul_le_mul_right q (show r-j+1 ≤ r by omega)
    dsimp [z]
    nlinarith only [hn, hu, hh]
  have hzu : z%q=u := by dsimp [z]; simp [Nat.add_mod, Nat.mod_eq_of_lt hu]
  have hzP := hfull z hzn hzu
  have huP := hfull u (by nlinarith) (Nat.mod_eq_of_lt hu)
  have hau : a ≠ u := by
    intro he
    rw [he, Nat.mod_eq_of_lt hu] at hac
    omega
  have hbz : b ≠ z := by intro he; rw [he, hzu] at hbc; omega
  have hsum : n+(a+u)=b+z := by
    have he := congrArg (fun t => t*q) (show r-j+j=r by omega)
    dsimp [z]
    nlinarith only [hn, hstep, he]
  have haz : a+u < n := by
    have hjq := Nat.mul_le_mul_right q hj.1
    nlinarith only [hstep, hbn, hu, hjq]
  have hnot := hempty (a+u) haz (by rw [Nat.add_mod, hac, Nat.mod_eq_of_lt hu])
  apply hD (a+u) haz hnot (add_mem_restrictedSumset haP huP hau)
  rw [hsum]
  exact add_mem_restrictedSumset hbP hzP hbz

set_option maxHeartbeats 600000 in
lemma generated_opposite_classes_impossible (P : Finset ℕ) (d g x y : ℕ)
    (hg : 1 < g) (hgodd : g%2=1) (hgd : g ∣ d) (hgdlt : g < d)
    (hd : d ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hclass : ∀ a b, a < d → b < d → a%g=b%g → a%g ≠ 0 → (a ∈ P ↔ b ∈ P))
    (hopp : ∀ a, 0 < a → a < g → (a ∈ P ↔ g-a ∉ P)) : False := by
  classical
  have hg3 : 3 ≤ g := by omega
  have pair (a : ℕ) (ha0 : 0 < a) (hag : a < g) : a ∈ P ∨ g-a ∈ P := by
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · right
      by_contra hb
      exact ha ((hopp a ha0 hag).mpr hb)
  have twosmall {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (ha0 : 0 < a) (hb0 : 0 < b)
      (hne : a ≠ b) : y ≤ max a b := by
    by_cases hax : a=x
    · have hbx : b ≠ x := by omega
      exact (hmin b hb hb0 hbx).trans (le_max_right _ _)
    · exact (hmin a ha ha0 hax).trans (le_max_left _ _)
  have yg : y < g := by
    by_cases he : g=3
    · subst g
      have hd6 : 6 ≤ d := by
        obtain ⟨r, hr⟩ := hgd
        omega
      rcases pair 1 (by omega) (by omega) with h1 | h2
      · have h4 : 4 ∈ P := (hclass 4 1 (by omega)
          (by omega) (by omega) (by omega)).mpr h1
        have := twosmall h1 h4 (by omega) (by omega) (by omega)
        omega
      · have h2' : 2 ∈ P := h2
        have h5 : 5 ∈ P := (hclass 5 2 (by omega) (by omega) (by omega) (by omega)).mpr h2'
        have := twosmall h2' h5 (by omega) (by omega) (by omega)
        omega
    · have hg5 : 5 ≤ g := by omega
      rcases pair 1 (by omega) (by omega) with h1 | h1 <;>
        rcases pair 2 (by omega) (by omega) with h2 | h2
      all_goals
        have := twosmall h1 h2 (by omega) (by omega) (by omega)
        omega
  let S := P.filter (fun z => 0 < z ∧ g ∣ z)
  have hSn : S.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, by omega, hgd⟩⟩
  let z := S.min' hSn
  have hzS := S.min'_mem hSn
  obtain ⟨hzP, hz0, hgdz⟩ := Finset.mem_filter.mp hzS
  change z ∈ P at hzP
  change 0 < z at hz0
  change g ∣ z at hgdz
  have hgz : g ≤ z := Nat.le_of_dvd hz0 hgdz
  have hzd : z ≤ d := S.min'_le d (Finset.mem_filter.mpr ⟨hd, by omega, hgd⟩)
  obtain ⟨a, ha, b, hb, ha0, hab, hbz, he⟩ := generated_pair_earlier P
    (hgen z hzP (by omega) (by omega) (by omega))
  have hnonzero (t : ℕ) (ht : t ∈ P) (ht0 : 0 < t) (htz : t < z) : t%g ≠ 0 := by
    intro hh
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, ht0, Nat.dvd_of_mod_eq_zero hh⟩
    have hh := S.min'_le t htS
    change z ≤ t at hh
    omega
  have han := hnonzero a ha ha0 (by omega)
  have hbn := hnonzero b hb (by omega) hbz
  have har : a%g < g := Nat.mod_lt _ (by omega)
  have hbr : b%g < g := Nat.mod_lt _ (by omega)
  have hamem : a%g ∈ P := (hclass (a%g) a (by omega) (by omega) (by simp) (by simpa using han)).mpr ha
  have hbmem : b%g ∈ P := (hclass (b%g) b (by omega) (by omega) (by simp) (by simpa using hbn)).mpr hb
  have hsum : (a%g+b%g)%g=0 := by
    rw [← Nat.add_mod, he]
    exact Nat.mod_eq_zero_of_dvd hgdz
  have hbe : b%g=g-a%g := by
    have hh := H2Proof.small_mod g (a%g+b%g) 0 (by omega) (by omega) hsum
    omega
  exact ((hopp (a%g) (by omega) har).mp hamem) (hbe ▸ hbmem)

set_option maxHeartbeats 600000 in
lemma cyclic_closed_block (q : ℕ) [NeZero q] (U : Finset (ZMod q)) (s : (ZMod q)ˣ)
    (hcard : U.card < q)
    (hstep : ∀ x ∈ U, x ≠ 0 → x+(s : ZMod q) ∈ U) :
    U=(Finset.range U.card).image (fun i : ℕ => -(i : ZMod q)*(s : ZMod q)) := by
  classical
  have hinj (i j : ℕ) (hi : i < q) (hj : j < q)
      (he : -(i : ZMod q)*(s : ZMod q)=-(j : ZMod q)*(s : ZMod q)) : i=j := by
    have hh := s.isUnit.mul_right_cancel he
    exact H2Proof.cast_injective_below q hi hj (neg_injective hh)
  have hsub : U ⊆ (Finset.range U.card).image (fun i : ℕ => -(i : ZMod q)*(s : ZMod q)) := by
    intro x hx
    let i := (-x*(↑s⁻¹ : ZMod q)).val
    have hiq : i < q := ZMod.val_lt _
    have hix : -(i : ZMod q)*(s : ZMod q)=x := by
      dsimp [i]
      rw [ZMod.natCast_zmod_val]
      simp [mul_assoc]
    have hdown : ∀ r : ℕ, r ≤ i → -((i-r : ℕ) : ZMod q)*(s : ZMod q) ∈ U := by
      intro r
      induction r with
      | zero => intro hr; simpa only [Nat.sub_zero, hix] using hx
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hn : -((i-r : ℕ) : ZMod q)*(s : ZMod q) ≠ 0 := by
          intro he
          have hz : -((i-r : ℕ) : ZMod q)=0 := s.isUnit.mul_right_cancel (by simpa using he)
          have hz' : ((i-r : ℕ) : ZMod q)=0 := neg_eq_zero.mp hz
          have hh := H2Proof.cast_injective_below q (by omega : i-r < q) (Nat.pos_of_ne_zero (NeZero.ne q))
            (show ((i-r : ℕ) : ZMod q)=(0 : ℕ) by simpa using hz')
          omega
        have hh := hstep _ hprev hn
        have he : i-r=(i-(r+1))+1 := by omega
        rw [he] at hh
        push_cast at hh
        convert hh using 1 <;> ring
    have hseg : (Finset.range (i+1)).image (fun j : ℕ => -(j : ZMod q)*(s : ZMod q)) ⊆ U := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' := Finset.mem_range.mp hj
      have hh := hdown (i-j) (by omega)
      have he : i-(i-j)=j := by omega
      simpa only [he] using hh
    have hsegcard : ((Finset.range (i+1)).image (fun j : ℕ => -(j : ZMod q)*(s : ZMod q))).card=i+1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb he
      exact hinj a b (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega) he
    have hiU : i < U.card := by have := Finset.card_le_card hseg; omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiU, hix⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  exact hinj i j (by have := Finset.mem_range.mp hi; omega)
    (by have := Finset.mem_range.mp hj; omega) he

set_option maxHeartbeats 1000000 in
lemma quotient_increment_coprime (P : Finset ℕ) (d q x y : ℕ) [NeZero q]
    (hqodd : q%2=1) (hqd : q ∣ d) (hqdt : q < d)
    (hd : d ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (c : ZMod q) (U : Finset (ZMod q))
    (hclass : ∀ z, z < d → (z : ZMod q) ≠ c → (z ∈ P ↔ (z : ZMod q) ∈ U))
    (hpair : ∀ a, a ≠ c → (a ∈ U ↔ c+c-a ∉ U))
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U) : q.gcd c.val=1 := by
  classical
  let g := q.gcd c.val
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne q))
  by_contra hg1
  have hg : 1 < g := by change g ≠ 1 at hg1; omega
  have : NeZero g := ⟨by omega⟩
  have hgq : g ∣ q := Nat.gcd_dvd_left q c.val
  have hgc : g ∣ c.val := Nat.gcd_dvd_right q c.val
  let ψ := ZMod.castHom hgq (ZMod g)
  have hψc : ψ c=0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff c.val g).mpr hgc
  let E := U.filter (fun a => ψ a ≠ 0)
  have heimage : E.image (fun a => a+c)=E := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbU, hbψ⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hstep b hbU ?_, ?_⟩
      · intro he
        exact hbψ (by rw [he, map_zero])
      · simpa only [map_add, hψc, add_zero] using hbψ
    · rw [Finset.card_image_of_injective _ (add_left_injective c)]
  have hemem (a : ZMod q) : a+c ∈ E ↔ a ∈ E := by
    constructor
    · intro ha
      rw [← heimage] at ha
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      have he' : b=a := add_right_cancel he
      exact he' ▸ hb
    · intro ha
      rw [← heimage]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hperiod : Function.Periodic (fun a => if a ∈ E then (1:ℤ) else 0) (c.val : ZMod q) := by
    intro a
    dsimp only
    simp only [ZMod.natCast_zmod_val, hemem]
  have hgperiod := periodic_gcd q c.val (fun a => if a ∈ E then (1:ℤ) else 0) hperiod
  have hEeq (a b : ZMod q) (he : ψ a=ψ b) : a ∈ E ↔ b ∈ E := by
    have he' := (residue_eq_cast hgq a b).mpr he
    have hh := periodic_residue q g (fun a => if a ∈ E then (1:ℤ) else 0) hgperiod a b he'
    constructor
    · intro ha
      by_contra hb
      simp only [if_pos ha, if_neg hb] at hh
      omega
    · intro hb
      by_contra ha
      simp only [if_neg ha, if_pos hb] at hh
      omega
  have hP (z : ℕ) (hz : z < d) (hzg : (z : ZMod g) ≠ 0) : z ∈ P ↔ (z : ZMod q) ∈ E := by
    have hzψ : ψ (z : ZMod q) ≠ 0 := by simpa only [map_natCast] using hzg
    have hzc : (z : ZMod q) ≠ c := by
      intro he
      exact hzψ (by rw [he, hψc])
    rw [hclass z hz hzc]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨h, hzψ⟩, fun h => (Finset.mem_filter.mp h).1⟩
  apply generated_opposite_classes_impossible P d g x y hg
    (Nat.odd_iff.mp ((Nat.odd_iff.mpr hqodd).of_dvd_nat hgq)) (dvd_trans hgq hqd)
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hgq) hqdt)
    hd hx hy hx0 hxy hy6 hmin hgen
  · intro a b had hbd he han
    have ha0 : (a : ZMod g) ≠ 0 := by
      intro hh
      exact han (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a g).mp hh))
    have hb0 : (b : ZMod g) ≠ 0 := by
      intro hh
      exact han (he.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b g).mp hh)))
    rw [hP a had ha0, hP b hbd hb0]
    apply hEeq
    simp only [map_natCast]
    apply ZMod.val_injective g
    simpa only [ZMod.val_natCast] using he
  · intro a ha0 hag
    have hga : g ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hgq
    have haZ : (a : ZMod g) ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hag, ZMod.val_zero] at hh
      omega
    have hbZ : ((g-a : ℕ) : ZMod g) ≠ 0 := by
      rw [Nat.cast_sub (by omega : a ≤ g), ZMod.natCast_self, zero_sub]
      exact neg_ne_zero.mpr haZ
    have haψ : ψ (a : ZMod q) ≠ 0 := by simpa only [map_natCast] using haZ
    have hac : (a : ZMod q) ≠ c := by intro he; exact haψ (by rw [he, hψc])
    have hrψ : ψ (c+c-(a : ZMod q)) ≠ 0 := by
      simpa only [map_sub, map_add, map_natCast, hψc, zero_add, zero_sub] using neg_ne_zero.mpr haZ
    have hrb : ψ (c+c-(a : ZMod q))=ψ ((g-a : ℕ) : ZMod q) := by
      simp only [map_sub, map_add, map_natCast, hψc, zero_add, zero_sub,
        Nat.cast_sub (by omega : a ≤ g), ZMod.natCast_self]
    have hEa : (a : ZMod q) ∈ E ↔ (a : ZMod q) ∈ U := by
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, haψ⟩⟩
    have hEr : c+c-(a : ZMod q) ∈ E ↔ c+c-(a : ZMod q) ∈ U := by
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hrψ⟩⟩
    rw [hP a (by omega) haZ, hP (g-a) (by omega) hbZ, hEa, hpair _ hac]
    exact not_congr (hEr.symm.trans (hEeq _ _ hrb))

lemma closed_block_half_interval (M : ℕ) (hM : 3 ≤ M)
    (U : Finset (ZMod (2*M+1))) (s : (ZMod (2*M+1))ˣ)
    (hc : U.card=M) (h0 : 0 ∈ U) (hs : (s : ZMod (2*M+1)) ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+(s : ZMod (2*M+1)) ∈ U)
    (h1 : -1 ∉ insert (s : ZMod (2*M+1)) U)
    (h2 : -2 ∈ insert (s : ZMod (2*M+1)) U)
    (h3 : -3 ∈ insert (s : ZMod (2*M+1)) U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U →
      (j : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 →
      ((z : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  have hblock := cyclic_closed_block (2*M+1) U s (by omega) hstep
  rw [hc] at hblock
  have hprog : ∀ x, x ∈ insert (s : ZMod (2*M+1)) U ↔
      ∃ i : ℕ, i ≤ M ∧ (s : ZMod (2*M+1))+(i : ZMod (2*M+1))*(↑(-s) : ZMod (2*M+1))=x := by
    intro x
    rw [Finset.mem_insert, hblock]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
        refine ⟨j+1, by have := Finset.mem_range.mp hj; omega, ?_⟩
        rw [← he]
        push_cast
        ring
    · rintro ⟨i, hi, he⟩
      by_cases hi0 : i=0
      · left
        simpa only [hi0, Nat.cast_zero, zero_mul, add_zero] using he.symm
      · right
        refine Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩
        have hie : i=(i-1)+1 := by omega
        rw [hie] at he
        push_cast at he
        linear_combination he
  apply cyclic_half_obstruction M hM (insert (s : ZMod (2*M+1)) U) (s : ZMod (2*M+1)) (-s)
    hprog (Finset.mem_insert_of_mem h0) (Units.ne_zero _) ?_ h1 h2 h3 hsparse
  intro he
  have he' : ((1 : ZMod (2*M+1))-(M : ZMod (2*M+1)))*(s : ZMod (2*M+1))=0 := by
    convert he using 1 <;> push_cast <;> ring
  have he'' : (1 : ZMod (2*M+1))-(M : ZMod (2*M+1))=0 :=
    s.isUnit.mul_right_cancel (by simpa using he')
  have heq : (M : ZMod (2*M+1))=(1 : ℕ) := by linear_combination -he''
  have hh := H2Proof.cast_injective_below (2*M+1) (by omega) (by omega) heq
  omega

lemma quotient_seven_certificate :
    ∀ c : ZMod 7, c ≠ 0 →
      (6 : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) ∨
      ∃ i ∈ Finset.Icc (1 : ℕ) 5, ∃ j ∈ Finset.Icc (1 : ℕ) 5,
        i ≠ j ∧ (i : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) ∧
        (j : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) := by
  decide

set_option maxHeartbeats 1800000 in
lemma odd_quotient_obstruction (P : Finset ℕ) (d M : ℕ) (hM : 1 ≤ M)
    (hdbig : 3*(2*M+1) ≤ d) (c : ZMod (2*M+1)) (hcunit : IsUnit c)
    (U : Finset (ZMod (2*M+1))) (hUc : U.card=M) (hU0 : 0 ∈ U) (hcU : c ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U)
    (hclass : ∀ z, z < d → (z : ZMod (2*M+1)) ≠ c → (z ∈ P ↔ (z : ZMod (2*M+1)) ∈ U))
    (h1 : -1 ∉ U) (h2 : -2 ∈ insert c U) (h3 : -3 ∈ insert c U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ∈ P → j ∈ P → i=j)
    (hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6))) : False := by
  classical
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  have hc0 : c ≠ 0 := hcunit.ne_zero
  have hcv : 0 < c.val := by
    by_contra hn
    apply hc0
    apply ZMod.val_injective (2*M+1)
    simpa only [ZMod.val_zero] using (show c.val=0 by omega)
  obtain ⟨s, hsc⟩ := hcunit
  have hblock := cyclic_closed_block (2*M+1) U s (by omega) (by simpa only [hsc] using hstep)
  rw [hUc, hsc] at hblock
  have hUi (i : ℕ) (hi : i < M) : -(i : ZMod (2*M+1))*c ∈ U := by
    rw [hblock]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hPU (z : ℕ) (hz : z < d) (hzU : (z : ZMod (2*M+1)) ∈ U) : z ∈ P :=
    (hclass z hz (fun he => hcU (he ▸ hzU))).mpr hzU
  have clash (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 5) (hj : 1 ≤ j ∧ j ≤ 5) (hne : i ≠ j)
      (hiU : (i : ZMod (2*M+1)) ∈ U) (hjU : (j : ZMod (2*M+1)) ∈ U) : False :=
    hne (hsparse i j hi.1 hi.2 hj.1 hj.2 (hPU i (by omega) hiU) (hPU j (by omega) hjU))
  by_cases hM1 : M=1
  · subst M
    have hU : U={0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hU0, fun z hz => Finset.card_le_one.mp hUc.le z hz 0 hU0⟩
    have hP3 : 3 ∈ P := hPU 3 (by omega) (by rw [hU]; exact Finset.mem_singleton.mpr (by decide))
    have hP6 : 6 ∈ P := hPU 6 (by omega) (by rw [hU]; exact Finset.mem_singleton.mpr (by decide))
    apply hnot36
    intro z hz1 hz6
    constructor
    · intro hz
      by_cases he : z=6
      · exact Or.inr he
      · exact Or.inl (hsparse z 3 hz1 (by omega) (by omega) (by omega) hz hP3)
    · rintro (rfl | rfl) <;> assumption
  by_cases hM2 : M=2
  · subst M
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1<U.card)
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
      by_cases he : a=0
      · exact ⟨b, hb, fun hb0 => hab (he.trans hb0.symm)⟩
      · exact ⟨a, ha, he⟩
    have huval : 0 < u.val := by
      by_contra hn
      apply hu0
      apply ZMod.val_injective 5
      simpa only [ZMod.val_zero] using (show u.val=0 by omega)
    have hult : u.val < 5 := ZMod.val_lt _
    exact clash u.val 5 (by omega) (by omega) (by omega)
      (by simpa only [ZMod.natCast_zmod_val] using hu) (by norm_num; exact hU0)
  by_cases hM3 : M=3
  · subst M
    have hsub : ({-c,-2*c} : Finset (ZMod 7)) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simpa using hUi 1 (by omega)
      · simpa using hUi 2 (by omega)
    rcases quotient_seven_certificate c hc0 with hh | ⟨i, hi, j, hj, hij, hiU, hjU⟩
    · apply h1
      have he : (-1 : ZMod 7)=6 := by decide
      rw [he]
      exact hsub hh
    · exact clash i j (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hj) hij (hsub hiU) (hsub hjU)
  have hM4 : 4 ≤ M := by omega
  have hcneg : c ≠ -1 := by
    intro he
    have hU1 := hUi 1 (by omega)
    have hU2 := hUi 2 (by omega)
    rw [he] at hU1 hU2
    norm_num at hU1 hU2
    exact clash 1 2 (by omega) (by omega) (by omega) hU1 hU2
  have hneg1 : -1 ∉ insert c U := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hcneg, h1⟩
  have hn2 : (-2 : ZMod (2*M+1)) ≠ 0 := by
    intro he
    have hh : ((2:ℕ) : ZMod (2*M+1))=0 := by simpa using congrArg Neg.neg he
    have hdvd := (ZMod.natCast_eq_zero_iff 2 (2*M+1)).mp hh
    have := Nat.le_of_dvd (by omega : 0<2) hdvd
    omega
  have hn3 : (-3 : ZMod (2*M+1)) ≠ 0 := by
    intro he
    have hh : ((3:ℕ) : ZMod (2*M+1))=0 := by simpa using congrArg Neg.neg he
    have hdvd := (ZMod.natCast_eq_zero_iff 3 (2*M+1)).mp hh
    have := Nat.le_of_dvd (by omega : 0<3) hdvd
    omega
  have hcbig : 6 ≤ c.val := by
    by_contra hn
    have hcle : c.val ≤ 5 := by omega
    have hc2 : (-2 : ZMod (2*M+1)) ≠ c := by
      intro he
      have he' : (((2*M+1)-2 : ℕ) : ZMod (2*M+1))=c := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2*M+1), ZMod.natCast_self]
        simpa using he
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hc3 : (-3 : ZMod (2*M+1)) ≠ c := by
      intro he
      have he' : (((2*M+1)-3 : ℕ) : ZMod (2*M+1))=c := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2*M+1), ZMod.natCast_self]
        simpa using he
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hU2 := (Finset.mem_insert.mp h2).resolve_left hc2
    have hU3 := (Finset.mem_insert.mp h3).resolve_left hc3
    have hcases : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by
      have hv : c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 := by omega
      have he := ZMod.natCast_zmod_val c
      rcases hv with hv | hv | hv | hv | hv <;> rw [hv] at he <;> norm_num at he <;> tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hh := hstep (-2) hU2 hn2
      norm_num at hh
      exact h1 hh
    · have hh := hstep (-3) hU3 hn3
      norm_num at hh
      exact h1 hh
    · have hh := hstep (-2) hU2 hn2
      norm_num at hh
      have hh' := hstep 1 hh one_ne_zero
      norm_num at hh'
      exact clash 1 4 (by omega) (by omega) (by omega) hh hh'
    · have hh := hstep (-3) hU3 hn3
      have hh' := hstep (-2) hU2 hn2
      norm_num at hh hh'
      exact clash 1 2 (by omega) (by omega) (by omega) hh hh'
    · have hh := hstep (-3) hU3 hn3
      have hh' := hstep (-2) hU2 hn2
      norm_num at hh hh'
      exact clash 2 3 (by omega) (by omega) (by omega) hh hh'
  have hnotc (z : ℕ) (hz : z ≤ 5) : (z : ZMod (2*M+1)) ≠ c := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  have hlocal := closed_block_half_interval M (by omega) U s hUc hU0 (by simpa only [hsc] using hcU)
    (by simpa only [hsc] using hstep) (by simpa only [hsc] using hneg1)
    (by simpa only [hsc] using h2) (by simpa only [hsc] using h3) (by
      intro i j hi1 hi5 hj1 hj5 hi hj
      rw [hsc] at hi hj
      exact hsparse i j hi1 hi5 hj1 hj5
        (hPU i (by omega) ((Finset.mem_insert.mp hi).resolve_left (hnotc i hi5)))
        (hPU j (by omega) ((Finset.mem_insert.mp hj).resolve_left (hnotc j hj5))))
  rw [hsc] at hlocal
  by_cases hc6 : c.val=6
  · have hc6' : c=6 := by have hh := ZMod.natCast_zmod_val c; simpa only [hc6, Nat.cast_ofNat] using hh.symm
    have hU3 : (3 : ZMod (2*M+1)) ∈ U := (Finset.mem_insert.mp ((hlocal 3 (by omega) (by omega)).mpr (Or.inl rfl))).resolve_left (hnotc 3 (by omega))
    rw [hblock] at hU3
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hU3
    have hjb := Finset.mem_range.mp hj
    have hunit3 : IsUnit (3 : ZMod (2*M+1)) := by
      apply isUnit_of_mul_isUnit_right (x := (2 : ZMod (2*M+1)))
      have hh : (2 : ZMod (2*M+1))*3=c := by rw [hc6']; norm_num
      rw [hh]
      exact ⟨s, hsc⟩
    have he' : ((2*j+1 : ℕ) : ZMod (2*M+1))*3=0*3 := by
      rw [hc6'] at he
      push_cast
      linear_combination -he
    have he0 := hunit3.mul_right_cancel he'
    have hdvd := (ZMod.natCast_eq_zero_iff (2*j+1) (2*M+1)).mp he0
    have := Nat.le_of_dvd (by omega : 0 < 2*j+1) hdvd
    omega
  · apply hnot36
    intro z hz1 hz6
    have hzc : (z : ZMod (2*M+1)) ≠ c := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega)] at hh
      omega
    rw [hclass z (by omega) hzc]
    have hh := hlocal z hz1 hz6
    simpa only [Finset.mem_insert, hzc, false_or] using hh

lemma odd_quotient_obstruction_general (P : Finset ℕ) (d q : ℕ) [NeZero q]
    (hq : 3 ≤ q) (hodd : q%2=1) (hdbig : 3*q ≤ d) (c : ZMod q) (hcunit : IsUnit c)
    (U : Finset (ZMod q)) (hUc : U.card=q/2) (hU0 : 0 ∈ U) (hcU : c ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U)
    (hclass : ∀ z, z < d → (z : ZMod q) ≠ c → (z ∈ P ↔ (z : ZMod q) ∈ U))
    (h1 : -1 ∉ U) (h2 : -2 ∈ insert c U) (h3 : -3 ∈ insert c U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ∈ P → j ∈ P → i=j)
    (hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6))) : False := by
  obtain ⟨M, he⟩ : ∃ M, q=2*M+1 := ⟨q/2, by omega⟩
  subst q
  exact odd_quotient_obstruction P d M (by omega) hdbig c hcunit U (by omega)
    hU0 hcU hstep hclass h1 h2 h3 hsparse hnot36

set_option maxHeartbeats 2400000 in
lemma odd_boundary_no_equality (P : Finset ℕ) (M x y : ℕ) (hM : 7 ≤ M)
    (hcard : P.card=M+2) (h0 : 0 ∈ P) (hd : 2*M+1 ∈ P) (hb : ∀ z ∈ P, z ≤ 2*M+1)
    (hfinal : 2*M-2 ∈ P ∧ 2*M-1 ∈ P) (hgap : 2*M ∉ P)
    (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → x ≤ z)
    (hnext : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hgcd : P.gcd id=1) : (restrictedSumset P).card ≠ 3*P.card-7 := by
  classical
  intro heq
  let n := 2*M+1
  have hnpos : 0 < n := by dsimp [n]; omega
  have : NeZero n := ⟨by omega⟩
  have hnodd : n%2=1 := by dsimp [n]; omega
  have hnc : n/2=M := by dsimp [n]; omega
  let B := (P.erase n).image (fun z : ℕ => (z : ZMod n))
  have info := odd_boundary_equality P n (by omega) h0 hd hb (by dsimp [n]; omega) heq
  change B.card=n/2+1 ∧ _ at info
  have hBmem (z : ℕ) (hz : z < n) : (z : ZMod n) ∈ B ↔ z ∈ P :=
    H2Proof.mem_cyclic_image P n z hb hz
  have hBval (z : ZMod n) (hz : z ∈ B) : z.val ∈ P :=
    (hBmem z.val (ZMod.val_lt z)).mp (by simpa using hz)
  have hB0 : (0 : ZMod n) ∈ B := by simpa using (hBmem 0 hnpos).mpr h0
  have hneg (t : ℕ) (ht : t ≤ n) : ((n-t : ℕ) : ZMod n)=-(t : ZMod n) := by
    rw [Nat.cast_sub ht, ZMod.natCast_self, zero_sub]
  have hB1 : (-1 : ZMod n) ∉ B := by
    intro hh
    have he : (-1 : ZMod n)=((n-1 : ℕ) : ZMod n) := by simpa using (hneg 1 (by omega)).symm
    rw [he] at hh
    have hz := (hBmem (n-1) (by omega)).mp hh
    exact hgap (by convert hz using 1 <;> dsimp [n] <;> omega)
  have hB2 : (-2 : ZMod n) ∈ B := by
    change -((2 : ℕ) : ZMod n) ∈ B
    rw [← hneg 2 (by dsimp [n]; omega)]
    apply (hBmem (n-2) (by dsimp [n]; omega)).mpr
    convert hfinal.2 using 1 <;> dsimp [n] <;> omega
  have hB3 : (-3 : ZMod n) ∈ B := by
    change -((3 : ℕ) : ZMod n) ∈ B
    rw [← hneg 3 (by dsimp [n]; omega)]
    apply (hBmem (n-3) (by dsimp [n]; omega)).mpr
    convert hfinal.1 using 1 <;> dsimp [n] <;> omega
  have hsparse (i j : ℕ) (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (hj1 : 1 ≤ j) (hj5 : j ≤ 5)
      (hiP : i ∈ P) (hjP : j ∈ P) : i=j := by
    have hie : i=x := by by_contra hn; have := hnext i hiP (by omega) hn; omega
    have hje : j=x := by by_contra hn; have := hnext j hjP (by omega) hn; omega
    omega
  have hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6)) := by
    intro hh
    have h3P := (hh 3 (by omega) (by omega)).mpr (Or.inl rfl)
    have h6P := (hh 6 (by omega) (by omega)).mpr (Or.inr rfl)
    have hx3 := hmin 3 h3P (by omega)
    have hxe : x=3 := by have := (hh x (by omega) (by omega)).mp hx; omega
    have hye : y=6 := by have := hnext 6 h6P (by omega) (by omega); omega
    have hg := generated_gcd P x y hx hy hgen
    rw [hxe, hye, hgcd] at hg
    norm_num at hg
  obtain ⟨u, v, huv, hu, hv⟩ := info.2.2.1
  have hu0 : u+u ≠ 0 := by intro he; exact info.2.2.2 (by simpa only [he] using hu)
  have hv0 : v+v ≠ 0 := by intro he; exact info.2.2.2 (by simpa only [he] using hv)
  let h := v+v-(u+u)
  let q := n.gcd h.val
  let r := n/q
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left _ hnpos
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h.val
  have hnr : n=q*r := (Nat.mul_div_cancel' hqn).symm
  have hst := odd_two_missing_structure n hnodd B info.1 u v huv hu hv
  change q%2=1 ∧ r%2=1 ∧ 3 ≤ r ∧ _ at hst
  have hqodd := hst.1
  have hr3 := hst.2.2.1
  by_cases hq1 : q=1
  · apply hnot36
    have hlocal := cyclic_unit_two_missing M (by omega) B (by omega) u v huv hu hv hu0 hv0 hq1 hB0 hB1 hB2 hB3 (by
      intro i j hi1 hi5 hj1 hj5 hiB hjB
      exact hsparse i j hi1 hi5 hj1 hj5 ((hBmem i (by dsimp [n]; omega)).mp hiB)
        ((hBmem j (by dsimp [n]; omega)).mp hjB))
    intro z hz1 hz6
    rw [← hBmem z (by dsimp [n]; omega)]
    exact hlocal z hz1 hz6
  have hq3 : 3 ≤ q := by omega
  have hqdt : q < n := by nlinarith
  have hdbig : 3*q ≤ n := by nlinarith
  let ψ := ZMod.castHom hqn (ZMod q)
  let c := ψ u
  have hval (z : ZMod n) : (ψ z).val=z.val%q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast]
  obtain ⟨U, hUc, hcU, hclassB, hpair⟩ := odd_full_classes n q hqn hqodd B info.1 u hu hst.2.2.2.2.1
  change U.card=q/2 at hUc
  change c ∉ U at hcU
  change ∀ z, ψ z ≠ c → (z ∈ B ↔ ψ z ∈ U) at hclassB
  change ∀ a, a ≠ c → (a ∈ U ↔ c+c-a ∉ U) at hpair
  have hclass (z : ℕ) (hz : z < n) (hzc : (z : ZMod q) ≠ c) : z ∈ P ↔ (z : ZMod q) ∈ U := by
    rw [← hBmem z hz]
    simpa only [map_natCast] using hclassB (z : ZMod n) (by simpa only [map_natCast] using hzc)
  have hcne : c ≠ 0 := by
    intro hc0
    have hh := quotient_increment_coprime P n q x y hqodd hqn hqdt hd hx hy hx0 hxy hy6 hnext hgen c U hclass hpair (by
      intro a ha hn
      simpa only [hc0, add_zero] using ha)
    rw [hc0, ZMod.val_zero, Nat.gcd_zero_right] at hh
    omega
  have hU0 : (0 : ZMod q) ∈ U := by
    simpa only [Nat.cast_zero] using (hclass 0 hnpos (by simpa using Ne.symm hcne)).mp h0
  have huB : u ∈ B := by
    have hh := cyclic_reflection_or n B info.1 (u+u) hu u
    simpa only [add_sub_cancel_left, or_self] using hh
  have hvB : v ∈ B := by
    have hh := cyclic_reflection_or n B info.1 (v+v) hv v
    simpa only [add_sub_cancel_left, or_self] using hh
  have huclass : u.val%q=c.val := (hval u).symm
  have hvclass : v.val%q=c.val := hst.2.2.2.1.symm.trans huclass
  obtain ⟨a, b, hab, han, hbn, haP, hbP, hac, hbc⟩ :
      ∃ a b : ℕ, a < b ∧ a < n ∧ b < n ∧ a ∈ P ∧ b ∈ P ∧ a%q=c.val ∧ b%q=c.val := by
    have hne : u.val ≠ v.val := fun he => huv (ZMod.val_injective n he)
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ⟨u.val, v.val, hh, ZMod.val_lt u, ZMod.val_lt v, hBval u huB, hBval v hvB, huclass, hvclass⟩
    · exact ⟨v.val, u.val, hh, ZMod.val_lt v, ZMod.val_lt u, hBval v hvB, hBval u huB, hvclass, huclass⟩
  have hstep (t : ZMod q) (ht : t ∈ U) (ht0 : t ≠ 0) : t+c ∈ U := by
    by_contra hn
    have htc : t ≠ c := fun he => hcU (he ▸ ht)
    have hsumc : c+t ≠ c := by intro he; apply ht0; linear_combination he
    have htcval : t.val ≠ c.val := fun he => htc (ZMod.val_injective q he)
    apply full_class_partial_sum P n q r c.val t.val a b hqpos hnr (ZMod.val_lt _) (ZMod.val_lt _) htcval hab hbn haP hbP hac hbc
    · intro z hzn hzt
      have he : (z : ZMod q)=t := by
        apply ZMod.val_injective q
        simpa only [ZMod.val_natCast] using hzt
      exact (hclass z hzn (by simpa only [he] using htc)).mpr (he.symm ▸ ht)
    · intro z hzn hzt hzP
      have he : (z : ZMod q)=c+t := by
        apply ZMod.val_injective q
        simpa only [ZMod.val_natCast, ZMod.val_add] using hzt
      have hzU := (hclass z hzn (by simpa only [he] using hsumc)).mp hzP
      exact hn (by simpa only [he, add_comm c t] using hzU)
    · exact info.2.1
  have hcop := quotient_increment_coprime P n q x y hqodd hqn hqdt hd hx hy hx0 hxy hy6 hnext hgen c U hclass hpair hstep
  have hcunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    change c.val.gcd q=1
    rwa [Nat.gcd_comm]
  have hnzero : (n : ZMod q)=0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
  have hnegq (t : ℕ) (ht : t ≤ n) : ((n-t : ℕ) : ZMod q)=-(t : ZMod q) := by
    rw [Nat.cast_sub ht, hnzero, zero_sub]
  have hU1 : (-1 : ZMod q) ∉ U := by
    intro hh
    have hne : (-1 : ZMod q) ≠ c := fun he => hcU (he ▸ hh)
    have hz := (hclass (n-1) (by omega) (by simpa only [hnegq 1 (by omega), Nat.cast_one] using hne)).mpr
      (by simpa only [hnegq 1 (by omega), Nat.cast_one] using hh)
    exact hgap (by convert hz using 1 <;> dsimp [n] <;> omega)
  have hUtail (t : ℕ) (ht : 0 < t) (htn : t ≤ n) (htP : n-t ∈ P) : -(t : ZMod q) ∈ insert c U := by
    by_cases he : -(t : ZMod q)=c
    · exact Finset.mem_insert.mpr (Or.inl he)
    · apply Finset.mem_insert_of_mem
      have hh := (hclass (n-t) (by omega) (by simpa only [hnegq t htn] using he)).mp htP
      simpa only [hnegq t htn] using hh
  apply odd_quotient_obstruction_general P n q hq3 hqodd hdbig c hcunit U hUc hU0 hcU hstep hclass hU1
  · exact hUtail 2 (by omega) (by dsimp [n]; omega) (by convert hfinal.2 using 1 <;> dsimp [n] <;> omega)
  · exact hUtail 3 (by omega) (by dsimp [n]; omega) (by convert hfinal.1 using 1 <;> dsimp [n] <;> omega)
  · exact hsparse
  · exact hnot36

lemma boundary_equality_classification (P : Finset ℕ) (p d x y : ℕ)
    (hp : 9 ≤ p) (hcard : P.card=p) (h0 : 0 ∈ P) (hd : d ∈ P) (hb : ∀ z ∈ P, z ≤ d)
    (hdiam : d=2*p-4 ∨ d=2*p-3) (hfinal : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hsecond : ∀ z ∈ P, z ≠ d → z ≤ 2*p-5)
    (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ z ∈ P, 0 < z → x ≤ z)
    (hnext : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hseed : (2 ≤ x ∧ 6 ≤ y) ∨ (x=1 ∧ 8 ≤ y))
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hgcd : P.gcd id=1) (heq : (restrictedSumset P).card=3*p-7) :
    P={0,1} ∪ Finset.Icc (p-1) (2*p-4) := by
  rcases hdiam with hde | hdo
  · apply even_boundary_equality P p hp hcard h0 (by simpa only [hde] using hd)
      (by simpa only [hde] using hb) hfinal ?_ heq
    rcases hseed with ⟨hx2, hy6⟩ | ⟨hx1, hy8⟩
    · left
      intro h1
      have := hmin 1 h1 (by omega)
      omega
    · right
      refine ⟨by simpa only [hx1] using hx, ?_⟩
      intro z hz2 hz7 hzP
      have := hnext z hzP (by omega) (by omega)
      omega
  · exfalso
    have hM : 7 ≤ p-2 := by omega
    have hdc : 2*(p-2)+1=d := by omega
    have hgap : 2*(p-2) ∉ P := by
      intro hz
      have hh := hsecond (2*(p-2)) hz (by omega)
      omega
    have hy6 : 6 ≤ y := by rcases hseed with hh | hh <;> omega
    have hf : 2*(p-2)-2 ∈ P ∧ 2*(p-2)-1 ∈ P := by
      constructor
      · convert hfinal.1 using 1 <;> omega
      · convert hfinal.2 using 1 <;> omega
    exact (odd_boundary_no_equality P (p-2) x y hM (by omega) h0 (by rwa [hdc])
      (by simpa only [hdc] using hb) hf hgap hx hy hx0 hxy hy6 hmin hnext hgen hgcd)
      (by simpa only [hcard] using heq)

end H4Boundary

namespace BoundaryCase

theorem provedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H4_R1.H2 := by
  intro P p d x y hp hcard h0 hd hb hdiam hfinal hsecond hx hy hx0 hxy hmin hnext hseed hgen hgcd heq
  exact H4Boundary.boundary_equality_classification P p d x y hp hcard h0 hd hb hdiam hfinal hsecond hx hy hx0 hxy
    hmin hnext hseed hgen hgcd heq

end BoundaryCase

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R1.H4 :=
  OMA.R_arxiv_2608_04760_R2_H2_R1_H4_R1.main SeedCase.provedCase BoundaryCase.provedCase
