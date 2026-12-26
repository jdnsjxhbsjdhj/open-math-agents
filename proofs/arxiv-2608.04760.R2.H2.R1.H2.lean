import OMAReductions.R_arxiv_2608_04760_R2_H2_R1

/-!
# Freiman–Lev, the base cases from eight through eleven elements

Theorem 1.1 of Wang and Tang, arXiv 2608.04760. Adapted by @pankajarm.
The reduction and the covers at 8 and the second root at 11 are by @gityosnax
(#207602, #208390, #208453). The gap certificate verifier and cover at 10 are by
@thijsmissiaen (receipt 51145, commit fee41c94877d). The first root at 11 is by
@lxc83683625 (#209654). The three bounds are the hypotheses of this step.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/arxiv-2402.01471.R2.lean (via LTS Wiki)

namespace BaseRegimes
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

end BaseRegimes

open BaseRegimes (two_mul_card_sub_three_le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/arxiv-2402.01471.R2.H4.R1.H2.R1.lean (via LTS Wiki)

namespace OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1

/-- Proposition 16 at `n = 8`: a primitive 8-element set containing `0` and an element at least 11 has at least
17 restricted sums. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), A.card = 8 → 0 ∈ A → l ∈ A → A.gcd id = 1 → 11 ≤ l →
    17 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- The collision cover for `k = 10`: an increasing, normalized, primitive `a` with diameter at least 15 whose
elements from the fourth on are generated at both ends (each is a sum of two earlier elements, and reflected)
has at least 23 restricted sums. -/
def H2 : Prop :=
  ∀ (a : Fin 10 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 15 ≤ a 9 →
    (∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 10, i.val + 3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i + a 9 = a p + a q) →
    23 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` (diameter at least 17), first root family `a_0 + a_4 = a_1 + a_3`:
at least 26 restricted sums. -/
def H3 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 1 + a 3 →
    26 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card

/-- The collision cover for `k = 11` (diameter at least 17), second root family `a_0 + a_4 = a_2 + a_3`:
at least 26 restricted sums. -/
def H4 : Prop :=
  ∀ (a : Fin 11 → ℕ), StrictMono a → a 0 = 0 → (Finset.univ.image a).gcd id = 1 → 17 ≤ a 10 →
    (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) →
    (∀ i : Fin 11, i.val + 3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i + a 10 = a p + a q) →
    a 0 + a 4 = a 2 + a 3 →
    26 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card

namespace Peeling
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  constructor
  · intro hs
    obtain ⟨⟨a,b⟩, hp, he⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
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

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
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

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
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

private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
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

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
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

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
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

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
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

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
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

private lemma reflection_h3 (hH3 : BaseRegimes.H3) (A : Finset ℕ) (l x : ℕ)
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

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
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

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

private lemma right_generated_iff (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 ↔
      ∀ a ∈ A.erase l, a ≠ u → a ≠ v → l+a ∈ restrictedSumset (A.erase l) := by
  have hsub := two_right_exposed A l u v hu hv huv hvl hmax hnext
  have hp : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  constructor
  · intro hc a ha hau hav
    have he : ({l+u,l+v} : Finset ℕ) =
        (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hn
    have hh : l+a ∈ ({l+u,l+v} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,hn⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    omega
  · intro hg
    have hrev : (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) ⊆
        ({l+u,l+v} : Finset ℕ) := by
      intro s hs
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      by_cases hau : a=u
      · simp [hau]
      by_cases hav : a=v
      · simp [hav]
      exact False.elim (hn (hg a ha hau hav))
    rw [Finset.Subset.antisymm hrev hsub,hp]

private lemma usable_induction (k : ℕ) (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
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

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

private lemma peeling (k : ℕ) (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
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

end Peeling

/-! ## `k = 9`: the cover and the bridge -/

namespace H4Base9
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

open Peeling

-- Lemma 13: two different increasing pairs with equal sums are nested.
private lemma nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (p q : Fin k × Fin k) (hn : p ≠ q)
    (he : a p.1 + a p.2 = a q.1 + a q.2) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega
  · have ht : p.2 = q.2 := hs.injective (by rw [h] at he; omega)
    exact False.elim (hn (Prod.ext h ht))
  · right
    refine ⟨h, ?_⟩
    have hh := hs h
    apply hs.lt_iff_lt.mp
    omega

private lemma adjacent (a : Fin 9 → ℕ) (hs : StrictMono a) :
    a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 :=
  ⟨hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide), hs (by decide)⟩

-- Lemma 15: primitive integer scaling, using an integral scale.
private lemma primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1)
    (hv : ∀ i, a i = v i * d) : a = v := by
  have hd : d ∣ (Finset.univ.image a).gcd id := Finset.dvd_gcd_iff.mpr (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change d ∣ a i
    rw [hv i]
    exact dvd_mul_left d (v i))
  rw [hg] at hd
  have hd := Nat.eq_one_of_dvd_one hd
  funext i
  rw [hv i, hd, Nat.mul_one]

private lemma terminal (a v : Fin 9 → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1) (hl : 13 ≤ a 8)
    (hb : (restrictedSumset (Finset.univ.image a)).card < 20)
    (hv : ∀ i, a i = v i * d)
    (hc : v 8 < 13 ∨ 20 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega

private lemma collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧
      a p.1+a p.2=a q.1+a q.2 := by
  have hcard : (restrictedSumset (Finset.univ.image a)).card < P.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hn]
  obtain ⟨p, hp, q, hq, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun p => a p.1 + a p.2) (by
        intro p hp
        have hp := List.mem_toFinset.mp hp
        exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1, by simp, rfl⟩)
          (Finset.mem_image.mpr ⟨p.2, by simp, rfl⟩) (hs (hv p hp)).ne)
  have hp := List.mem_toFinset.mp hp
  have hq := List.mem_toFinset.mp hq
  rcases nested_collision a hs p q hne he with h | h
  · exact ⟨p,hp,q,hq,h.1,h.2,he⟩
  · exact ⟨q,hq,p,hp,h.1,h.2,he.symm⟩

open OMA.S_arxiv_2608_04760

private lemma collision_filtered {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin (k*k)))
    (hn : (P.map fun p => (p.divNat, p.modNat)).Nodup)
    (hv : ∀ p ∈ P, p.divNat < p.modNat)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ P.flatMap (fun p =>
      (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
        (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
      a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
    (P.map fun p => (p.divNat,p.modNat)) hn (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hv q hq) (by simpa using hb)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩

private lemma third_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_left (a : Fin 9 → ℕ) (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 4 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma third_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 5+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide)
  have hpv : p.val ∈ Finset.Icc 6 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 7 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 4+a 8=a 5+a 6 ∨ a 4+a 8=a 5+a 7 ∨ a 4+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 5 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 6 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma generation_right (a : Fin 9 → ℕ) (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    a 3+a 8=a 4+a 5 ∨ a 3+a 8=a 4+a 6 ∨ a 3+a 8=a 4+a 7 ∨ a 3+a 8=a 5+a 6 ∨ a 3+a 8=a 5+a 7 ∨ a 3+a 8=a 6+a 7 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 4 6 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 5 7 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
section Nodes
variable (a : Fin 9 → ℕ)
  (H : StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
    13 ≤ a 8 ∧ (restrictedSumset (Finset.univ.image a)).card < 20 ∧
    (∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q))
include H

private lemma n2 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,14,21,22,24,23,32,33,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega

private lemma n1 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,6,3,4,5,14,15,24,23,25,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n2 a H e0 e1 e2 e3 e4 (by omega)

private lemma n5 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 7) (e6: a 0+a 7=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n4 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,13,5,14,23,15,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n5 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n6 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,6,3,4,15,5,14,24,16,25,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega

private lemma n7 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [3,4,13,15,5,14,23,25,24,32,33,34,35,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n3 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n7 a H e0 e1 e2 e3 e4 (by omega) | exact n6 a H e0 e1 e2 e3 e4 (by omega) | exact n4 a H e0 e1 e2 e3 e4 (by omega)

private lemma n10 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 4+a 7) (e6: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n9 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,15,21,22,23,14,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega | exact n10 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n8 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n9 a H e0 e1 e2 e3 e4 (by omega)

private lemma n13 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) (e6: a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n12 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,14,21,22,23,25,5,24,34,33,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n13 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n11 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n12 a H e0 e1 e2 e3 e4 (by omega)

private lemma n0 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n1 a H e0 e1 e2 e3 (by omega) | exact n3 a H e0 e1 e2 e3 (by omega) | exact n8 a H e0 e1 e2 e3 (by omega) | exact n11 a H e0 e1 e2 e3 (by omega)

private lemma n17 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n18 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n19 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n20 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n21 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) (e6: a 0+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n16 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 4=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,16,5,6,25,15,24,34,33,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n18 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n19 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n20 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n21 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n23 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 3+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n24 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n25 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n26 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) (e6: a 1+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n22 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 1+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,5,17,14,15,25,23,24,26,33,42,35,51,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n23 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n24 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n25 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n26 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n28 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n29 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n30 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) (e6: a 1+a 8=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,6,7,8,9,10,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n27 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,15,16,17,21,22,23,24,25,26,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n23 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n28 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n29 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n30 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n32 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) (e6: a 0+a 7=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n33 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) (e6: a 0+a 7=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n31 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,7,3,4,5,6,15,21,22,23,24,33,25,35,34,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n32 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n33 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n24 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n18 a H e0 e1 e2 e3 e4 (by omega) (by omega)

private lemma n35 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 5+a 6) (e6: a 1+a 6=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,11,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n34 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 2+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,15,21,22,23,24,34,33,42,43,25,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n19 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n25 a H e0 e1 e2 e3 e4 (by omega) (by omega) | exact n35 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n15 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,21,22,25,23,24,34,33,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n16 a H e0 e1 e2 e3 e4 (by omega) | exact n22 a H e0 e1 e2 e3 e4 (by omega) | exact n27 a H e0 e1 e2 e3 e4 (by omega) | exact n31 a H e0 e1 e2 e3 e4 (by omega) | exact n34 a H e0 e1 e2 e3 e4 (by omega)

private lemma n38 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,11,12] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n39 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,9,10,12] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n37 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,21,22,23,26,31,32,33,41,42,43,51,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n17 a H e0 e1 e2 e3 (by omega) (by omega) (by omega) | exact n38 a H e0 e1 e2 e3 e4 e5 (by omega) | exact n39 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n41 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) (e6: a 2+a 6=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10,11] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n40 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,11,12,13,21,22,23,24,31,32,33,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n41 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n42 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,6,3,4,13,5,14,15,24,25,26,33,34,35,42,51,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n36 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 3) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n42 a H e0 e1 e2 e3 e4 (by omega) | exact n40 a H e0 e1 e2 e3 e4 (by omega) | exact n16 a H e0 e1 e2 e3 (by omega) (by omega) | exact n37 a H e0 e1 e2 e3 e4 (by omega)

private lemma n45 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 5+a 6) (e6: a 2+a 6=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,9,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n44 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,4,21,5,6,24,26,14,15,25,16,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n45 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n43 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n44 a H e0 e1 e2 e3 e4 (by omega)

private lemma n47 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,4,14,21,22,23,24,26,5,6,25,15,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n46 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n47 a H e0 e1 e2 e3 e4 (by omega)

private lemma n14 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 1+a 3) (e3: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n15 a H e0 e1 e2 e3 (by omega) | exact n36 a H e0 e1 e2 e3 (by omega) | exact n43 a H e0 e1 e2 e3 (by omega) | exact n46 a H e0 e1 e2 e3 (by omega)

private lemma n50 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,12,13,14,4,22,24,23,32,33,34,35,42,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n49 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n50 a H e0 e1 e2 e3 e4 (by omega)

private lemma n53 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 8=a 4+a 5) (e6: a 2+a 7=a 3+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n52 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,25,14,24,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n53 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n51 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,26,14,32,33,34,35,43,44,52,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n52 a H e0 e1 e2 e3 e4 (by omega)

private lemma n55 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 4+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [2,3,12,13,14,4,22,23,24,5,32,34,33,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n54 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n55 a H e0 e1 e2 e3 e4 (by omega)

private lemma n48 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n49 a H e0 e1 e2 e3 (by omega) | exact n51 a H e0 e1 e2 e3 (by omega) | exact n54 a H e0 e1 e2 e3 (by omega)

private lemma n59 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 5+a 6) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n58 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,17,4,22,23,24,33,25,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega | exact n59 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n61 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 6) (e6: a 1+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n60 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,4,22,25,23,24,33,34,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he
  all_goals first | omega | exact n61 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n63 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) (e6: a 4+a 7=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,7,8,9,10,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith
  · left; decide

private lemma n62 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) (e5: a 3+a 8=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,14,4,22,23,32,33,34,41,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n63 a H e0 e1 e2 e3 e4 e5 (by omega)

private lemma n57 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 1+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n62 a H e0 e1 e2 e3 e4 (by omega) | exact n60 a H e0 e1 e2 e3 e4 (by omega) | exact n58 a H e0 e1 e2 e3 e4 (by omega)

private lemma n65 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) (e5: a 2+a 7=a 4+a 5) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,22,23,24,14,32,34,33,42,43,51,52,61,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he
  all_goals first | omega

private lemma n64 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 2+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [1,2,3,12,13,4,5,23,24,25,26,14,15,34,33,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he
  all_goals first | omega | exact n65 a H e0 e1 e2 e3 e4 (by omega)

private lemma n67 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) (e5: a 3+a 8=a 5+a 6) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := collision_filtered a hs [12,13,14,15,17,4,22,23,25,5,32,33,24,34,43,35,44,53,62,71] (by decide) (by decide) hb
  simp! [Fin.divNat, Fin.modNat] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  all_goals first | omega

private lemma n66 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) (e4: a 0+a 5=a 3+a 4) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_right a hgr
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n67 a H e0 e1 e2 e3 e4 (by omega)

private lemma n56 (e0: a 0+a 3=a 1+a 2) (e1: a 5+a 8=a 6+a 7) (e2: a 0+a 4=a 2+a 3) (e3: a 4+a 8=a 5+a 7) : False := by
  obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := id H
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have h := generation_left a hgl
  rcases h with he | he | he | he | he | he
  all_goals first | omega | exact n57 a H e0 e1 e2 e3 (by omega) | exact n64 a H e0 e1 e2 e3 (by omega) | exact n66 a H e0 e1 e2 e3 (by omega)

end Nodes
theorem cover9 (a : Fin 9 → ℕ) (hs : StrictMono a) (hz : a 0=0)
    (hg : (Finset.univ.image a).gcd id=1) (hl : 13 ≤ a 8)
    (hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q) :
    20 ≤ (restrictedSumset (Finset.univ.image a)).card := by
  by_contra hn
  have hb : (restrictedSumset (Finset.univ.image a)).card < 20 := by omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := adjacent a hs
  have et := third_left a hgl
  have er := third_right a hgr
  have fr := fourth_right a hgr
  have fl := fourth_left a hgl
  rcases fl with fl | fl | fl
  all_goals rcases fr with fr | fr | fr
  all_goals first | omega | exact n0 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n14 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n48 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega) | exact n56 a ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ (by omega) (by omega) (by omega) (by omega)

private lemma base_from_cover
    (hCover : ∀ (a : Fin 9 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 13 ≤ a 8)
    (_hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 8 ∧ a i+a 8=a p+a q),
    20 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=9)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*9 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*9 ≤ x+4) :
    3*9-7 ≤ (restrictedSumset A).card := by
  let a : Fin 9 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 9) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 8=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 8 at hh
    have := hb (a 8) (hm 8)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 9) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 7 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (7 : Fin 9) < 8 by decide); omega,hm 7⟩
  have hu : a 6 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (6 : Fin 9) < 8 by decide); omega,hm 6⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 7 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 8 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 8 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 7
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 7 → x ≤ a 6 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 7 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 7 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 7 at hh
    change i.val ≤ 6
    omega
  have hsecond : 2*9 ≤ a 7+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 9 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 7)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 9) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 6 < a 7 := hs (by decide)
  have hvl : a 7 < l := by have := hs (show (7 : Fin 9) < 8 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 6) (a 7) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 6) (a 7) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 9, 3 ≤ i.val → ∃ p q : Fin 9,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 9) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 9, i.val+3 < 9 → ∃ p q : Fin 9,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  8 ∧ a i+a 8=a p+a q := by
    intro i hi
    have him : a i < a 8 := hs (by change i.val < 8; omega)
    have hiu : a i < a 6 := hs (by change i.val < 6; omega)
    have hiv : a i < a 7 := hs (by change i.val < 7; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (8 : Fin 9) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
theorem base9
    (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=9)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*9 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*9 ≤ x+4) :
    3*9-7 ≤ (restrictedSumset A).card := by
  exact base_from_cover cover9 hH1 hH2 hH3 SmallerH4 A l hc h0 hl hb hg hlarge hsecond

end H4Base9

/-! ## `k = 10`: the bridge (the cover is step H2) -/

namespace H4Base10
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

open Peeling

private lemma base_from_cover
    (hCover : ∀ (a : Fin 10 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 15 ≤ a 9)
    (_hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 9 ∧ a i+a 9=a p+a q),
    23 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  10 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=10)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*10 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*10 ≤ x+4) :
    3*10-7 ≤ (restrictedSumset A).card := by
  let a : Fin 10 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 10) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 9=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 9 at hh
    have := hb (a 9) (hm 9)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 10) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 8 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (8 : Fin 10) < 9 by decide); omega,hm 8⟩
  have hu : a 7 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (7 : Fin 10) < 9 by decide); omega,hm 7⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 8 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 9 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 9 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 8
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 8 → x ≤ a 7 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 8 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 8 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 8 at hh
    change i.val ≤ 7
    omega
  have hsecond : 2*10 ≤ a 8+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 10 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 8)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 10) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 7 < a 8 := hs (by decide)
  have hvl : a 8 < l := by have := hs (show (8 : Fin 10) < 9 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 7) (a 8) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 7) (a 8) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 10, 3 ≤ i.val → ∃ p q : Fin 10,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 10) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 10, i.val+3 < 10 → ∃ p q : Fin 10,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  9 ∧ a i+a 9=a p+a q := by
    intro i hi
    have him : a i < a 9 := hs (by change i.val < 9; omega)
    have hiu : a i < a 7 := hs (by change i.val < 7; omega)
    have hiv : a i < a 8 := hs (by change i.val < 8; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (9 : Fin 10) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
end H4Base10

/-! ## `k = 11`: the bridge and the root split (the covers are steps H3 and H4) -/

namespace H4Base11
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

open Peeling

private lemma third_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 3=a 1+a 2 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 1 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma fourth_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
    a 0+a 4=a 1+a 2 ∨ a 0+a 4=a 1+a 3 ∨ a 0+a 4=a 2+a 3 := by
  obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 4 (by decide)
  have hpv : p.val ∈ Finset.Icc 1 2 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  have hqv : q.val ∈ Finset.Icc 2 3 := by
    simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
  fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega

private lemma base_from_cover
    (hCover : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=11)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*11 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*11 ≤ x+4) :
    3*11-7 ≤ (restrictedSumset A).card := by
  let a : Fin 11 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i=x :=
    (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hm (i : Fin 11) : a i ∈ A := (hmem (a i)).mpr ⟨i,rfl⟩
  have hA : Finset.univ.image a=A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  have hz : a 0=0 := by
    obtain ⟨i,hi⟩ := (hmem 0).mp h0
    have := hs.monotone (Fin.zero_le i)
    omega
  have ht : a 10=l := by
    obtain ⟨i,hi⟩ := (hmem l).mp hl
    have hh := hs.monotone (Fin.le_last i)
    change a i ≤ a 10 at hh
    have := hb (a 10) (hm 10)
    omega
  have hx : a 1 ∈ A.erase 0 := by
    refine Finset.mem_erase.mpr ⟨?_,hm 1⟩
    have := hs (show (0 : Fin 11) < 1 by decide)
    omega
  have hy : a 2 ∈ A := hm 2
  have hmin : ∀ x ∈ A.erase 0, a 1 ≤ x := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    apply hs.monotone
    have hi : i ≠ 0 := by intro he; rw [he,hz] at hn; contradiction
    have hv : i.val ≠ 0 := fun he => hi (Fin.ext he)
    change 1 ≤ i.val
    omega
  have hnext : ∀ x ∈ A.erase 0, x ≠ a 1 → a 2 ≤ x := by
    intro x hx hn1
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hmin (a i) (by exact hx)
    have hi := hs.le_iff_le.mp hh
    have hn1 : i ≠ 1 := fun he => hn1 (congrArg a he)
    have hv : i.val ≠ 1 := fun he => hn1 (Fin.ext he)
    apply hs.monotone
    change 1 ≤ i.val at hi
    change 2 ≤ i.val
    omega
  have hq : a 9 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (9 : Fin 11) < 10 by decide); omega,hm 9⟩
  have hu : a 8 ∈ A.erase l :=
    Finset.mem_erase.mpr ⟨by have := hs (show (8 : Fin 11) < 10 by decide); omega,hm 8⟩
  have hmax : ∀ x ∈ A.erase l, x ≤ a 9 := by
    intro x hx
    have hn := Finset.ne_of_mem_erase hx
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hi : i ≠ 10 := by intro he; rw [he,ht] at hn; contradiction
    have hv : i.val ≠ 10 := fun he => hi (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 9
    have := i.isLt
    omega
  have hprev : ∀ x ∈ A.erase l, x ≠ a 9 → x ≤ a 8 := by
    intro x hx hn
    obtain ⟨i,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hh := hs.le_iff_le.mp (hmax (a i) hx)
    have hn : i ≠ 9 := fun he => hn (congrArg a he)
    have hv : i.val ≠ 9 := fun he => hn (Fin.ext he)
    apply hs.monotone
    change i.val ≤ 9 at hh
    change i.val ≤ 8
    omega
  have hsecond : 2*11 ≤ a 9+4 := by
    obtain ⟨x,hx,hn,hs⟩ := hsecond
    have := hmax x (Finset.mem_erase.mpr ⟨hn,hx⟩)
    omega
  have peel := peeling 11 hH1 hH2 hH3 SmallerH4 A l (a 1) (a 9)
    (by decide) hc h0 hl hb hg hlarge hx hmin hq hmax hsecond
  by_cases hleft : 3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inl hleft))))
  by_cases hright : 3 ≤ ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card
  · exact peel (Or.inr (Or.inr (Or.inr (Or.inr hright))))
  have hpos : 0  <  a 1 := by have := hs (show (0 : Fin 11) < 1 by decide); omega
  have h12 : a 1 < a 2 := hs (by decide)
  have huv : a 8 < a 9 := hs (by decide)
  have hvl : a 9 < l := by have := hs (show (9 : Fin 11) < 10 by decide); omega
  have hleft2 : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
    have := left_exposure_ge_two A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext
    omega
  have hright2 : ((A.erase l).image (fun x => l+x) \ restrictedSumset (A.erase l)).card=2 := by
    have := right_exposure_ge_two A l (a 8) (a 9) hu hq huv hvl hmax hprev
    omega
  have hgenL := (left_generated_iff A (a 1) (a 2) (hm 1) hy hpos h12 hmin hnext).mp hleft2
  have hgenR := (right_generated_iff A l (a 8) (a 9) hu hq huv hvl hmax hprev).mp hright2
  have hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0  <  p.val ∧ p.val  <  q.val ∧ q.val  <  i.val ∧ a 0+a i=a p+a q := by
    intro i hi
    have hi0 : a 0 < a i := hs (by change 0 < i.val; omega)
    have hi1 : a 1 < a i := hs (by change 1 < i.val; omega)
    have hi2 : a 2 < a i := hs (by change 2 < i.val; omega)
    have hsum := hgenL (a i) (hm i) (by omega) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hp0 := Finset.ne_of_mem_erase hx
    have hp : (0 : Fin 11) < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqi : q < i := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hp,hpq,hqi,by omega⟩
  have hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val  <  p.val ∧ p.val  <  q.val ∧ q.val  <  10 ∧ a i+a 10=a p+a q := by
    intro i hi
    have him : a i < a 10 := hs (by change i.val < 10; omega)
    have hiu : a i < a 8 := hs (by change i.val < 8; omega)
    have hiv : a i < a 9 := hs (by change i.val < 9; omega)
    have hsum := hgenR (a i) (Finset.mem_erase.mpr ⟨by omega,hm i⟩) (by omega) (by omega)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_restricted_lt.mp hsum
    obtain ⟨p,rfl⟩ := (hmem x).mp (Finset.mem_of_mem_erase hx)
    obtain ⟨q,rfl⟩ := (hmem y).mp (Finset.mem_of_mem_erase hy)
    have hqn := Finset.ne_of_mem_erase hy
    have hqb := hb (a q) (hm q)
    have hip : i < p := hs.lt_iff_lt.mp (by omega)
    have hpq : p < q := hs.lt_iff_lt.mp hxy
    have hqm : q < (10 : Fin 11) := hs.lt_iff_lt.mp (by omega)
    exact ⟨p,q,hip,hpq,hqm,by omega⟩
  have hh := hCover a hs hz (by rwa [hA]) (by omega) hgl hgr
  rwa [hA] at hh
theorem base11
    (hRootA : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
    (_hroot : a 0+a 4=a 1+a 3),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hRootB : ∀ (a : Fin 11 → ℕ) (_hs : StrictMono a) (_hz : a 0=0)
    (_hg : (Finset.univ.image a).gcd id=1) (_hl : 17 ≤ a 10)
    (_hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
    (_hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
      i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
    (_hroot : a 0+a 4=a 2+a 3),
    26 ≤ (restrictedSumset (Finset.univ.image a)).card)
    (hH1 : BaseRegimes.H1) (hH2 : BaseRegimes.H2) (hH3 : BaseRegimes.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l : ℕ) (hc : A.card=11)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*11 ≤ l+2)
    (hsecond : ∃ x ∈ A, x ≠ l ∧ 2*11 ≤ x+4) :
    3*11-7 ≤ (restrictedSumset A).card := by
  apply base_from_cover ?_ hH1 hH2 hH3 SmallerH4 A l hc h0 hl hb hg hlarge hsecond
  intro a hs hz hg hl hgl hgr
  have et := third_left a hgl
  have ef := fourth_left a hgl
  have h34 := hs (show (3 : Fin 11)<4 by decide)
  rcases ef with ef | ef | ef
  · omega
  · exact hRootA a hs hz hg hl hgl hgr ef
  · exact hRootB a hs hz hg hl hgl hgr ef

end H4Base11

/-! ## Assembly -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_04760_R2_H2_R1.H2 := by
  intro c8 c10 cA cB g0
  obtain ⟨g1, g2, g3⟩ := g0
  have s9 : ∀ n, 8 ≤ n → n < 9 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    obtain rfl : n = 8 := by omega
    have h17 := c8 X d hX h0 hd hg (by omega)
    omega
  have s10 : ∀ n, 8 ≤ n → n < 10 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    by_cases h8 : n = 8
    · exact s9 n hn1 (by omega) X d hX h0 hd hb hg hl hs
    · obtain rfl : n = 9 := by omega
      exact H4Base9.base9 g1 g2 g3 s9 X d hX h0 hd hb hg hl hs
  have s11 : ∀ n, 8 ≤ n → n < 11 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id = 1 →
      2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) →
      3 * n - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset X).card := by
    intro n hn1 hn2 X d hX h0 hd hb hg hl hs
    by_cases h10 : n < 10
    · exact s10 n hn1 h10 X d hX h0 hd hb hg hl hs
    · obtain rfl : n = 10 := by omega
      exact H4Base10.base_from_cover c10 g1 g2 g3 s10 X d hX h0 hd hb hg hl hs
  intro A l hk hk11 h0 hl hle hg hd hx
  by_cases h11 : A.card < 11
  · exact s11 A.card (by omega) h11 A l rfl h0 hl hle hg hd hx
  · have hc : A.card = 11 := by omega
    rw [hc] at hd hx ⊢
    exact H4Base11.base11 cA cB g1 g2 g3 s11 A l hc h0 hl hle hg hd hx

end OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H4.lean (via LTS Wiki)

-- The 8-element collision tree is due to @gityosnax (PR 208390).
-- The 10-element checker below is due to @thijsmissiaen (receipt 51145).
-- The problem record also credits @gityosnax for the original 10-element solution (PR 208419).
-- The 8-element collision tree is transcribed into the 10-element
-- proof's general verifier. Every edge and ray is checked again in Lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fee41c94877d37937d96c79863297fa66f813c5f/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H2.lean
namespace SmallB

namespace OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2


open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R2

/-! ## Generic Computable Gap-Certificate Verifier -/

def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def addScaled (w : ℤ) : List ℤ → List ℤ → List ℤ
  | r :: rs, acc :: accs =>
    let v := match r with
      | .ofNat 0 => acc
      | _ => Int.add (Int.mul w r) acc
    v :: addScaled w rs accs
  | _, acc => acc

def linComb (d : ℕ) : List ℤ → List (List ℤ) → List ℤ
  | (.ofNat 0) :: ws, _ :: rs => linComb d ws rs
  | w :: ws, r :: rs => addScaled w r (linComb d ws rs)
  | _, _ => List.replicate d 0

def scaleRow (c : ℤ) (r : List ℤ) : List ℤ :=
  r.map (fun x => Int.mul c x)

def isPosNonnegAux : List ℤ → Bool → Bool
  | [], hasPos => hasPos
  | (.negSucc _) :: _, _ => false
  | (.ofNat 0) :: xs, hasPos => isPosNonnegAux xs hasPos
  | (.ofNat (_ + 1)) :: xs, _ => isPosNonnegAux xs true

def quadRow (d p1 q1 p2 q2 : ℕ) : List ℤ :=
  (List.range d).map fun j =>
    (if j < p1 then (1 : ℤ) else 0) + (if j < q1 then 1 else 0) -
    (if j < p2 then 1 else 0) - (if j < q2 then 1 else 0)

def rayRow (d D u0 uj j : ℕ) : List ℤ :=
  (List.range d).map fun idx =>
    if idx == 0 then -(Int.ofNat (D * uj))
    else if idx == j then Int.ofNat (D * u0)
    else 0

def gcdList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (gcdList xs)

def memPairB (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | q :: t => (p.1 == q.1 && p.2 == q.2) || memPairB p t

def nodupPairB : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: t => !memPairB p t && nodupPairB t

def validPairsB (d T : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (P.length == T) && nodupPairB P && P.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d))

def nestedQuads (P : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  P.flatMap fun p =>
    (P.filter fun q => decide (p.1 < q.1) && decide (q.2 < p.2)).map fun q =>
      (p.1, q.1, q.2, p.2)

def genLCands (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun p =>
    if 0 < p then
      ((List.range i).filter fun q => decide (p < q)).map fun q => (p, q)
    else []

def genRCands (d i : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun p =>
    if i < p then
      ((List.range d).filter fun q => decide (p < q)).map fun q => (p, q)
    else []

def prefixSumAt (u : List ℕ) (i : ℕ) : ℕ :=
  (u.take i).sum

def strictIncNatB : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => decide (x < y) && strictIncNatB (y :: t)

def checkConcreteSums (d T : ℕ) (u : List ℕ) (W : List (ℕ × ℕ)) : Bool :=
  (W.length == T) &&
  W.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d)) &&
  strictIncNatB (W.map fun p => prefixSumAt u p.1 + prefixSumAt u p.2)

def checkImplies (d : ℕ) (src : List (List ℤ)) :
    List (List ℤ) → List ℕ → List (List ℤ) → Bool
  | [], [], [] => true
  | r :: rs, D :: Ds, ws :: M =>
    decide (0 < D) && (linComb d ws src == scaleRow (Int.ofNat D) r) &&
    checkImplies d src rs Ds M
  | _, _, _ => false

def checkChainSteps (d : ℕ) (E : List (List ℤ)) :
    List (ℕ × ℕ) → List (List ℤ) → Bool
  | [], [] => true
  | [_], [] => true
  | p1 :: p2 :: ps, ws :: W =>
    let diff := quadRow d p2.1 p2.2 p1.1 p1.2
    isPosNonnegAux (addScaled 1 diff (linComb d ws E)) false &&
    checkChainSteps d E (p2 :: ps) W
  | _, _ => false

def checkRayEqsAux (d : ℕ) (E : List (List ℤ)) (u0 : ℕ) :
    ℕ → List ℕ → List ℕ → List (List ℤ) → Bool
  | _, [], [], [] => true
  | j, uj :: us, D :: Ds, ws :: W =>
    decide (0 < D) && (linComb d ws E == rayRow d D u0 uj j) &&
    checkRayEqsAux d E u0 (j + 1) us Ds W
  | _, _, _, _ => false

def checkRay (d L T : ℕ) (E : List (List ℤ)) (u : List ℕ) (Ds : List ℕ)
    (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ)) : Bool :=
  match u with
  | [] => false
  | u0 :: ut =>
    (u.length == d) &&
    u.all (fun x => decide (0 < x)) &&
    (gcdList u == 1) &&
    checkRayEqsAux d E u0 1 ut Ds W_eq &&
    (decide (u.sum < L) || checkConcreteSums d T u W_sums)

inductive Step where
  | farkas (ws : List ℤ)
  | jump (target : ℕ) (Ds : List ℕ) (M : List (List ℤ))
  | jumpRefl (target : ℕ) (Ds : List ℕ) (M : List (List ℤ))

inductive Action where
  | farkas (ws : List ℤ)
  | chain (P : List (ℕ × ℕ)) (ws : List (List ℤ))
  | ray (u : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ))
  | coll (P : List (ℕ × ℕ)) (steps : List Step)
  | genL (i : ℕ) (steps : List Step)
  | genR (i : ℕ) (steps : List Step)
  | goal (Ds : List ℕ) (M : List (List ℤ))

structure Node where
  eqs : List (List ℤ)
  act : Action

def checkStep (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ)
    (E : List (List ℤ)) (row : List ℤ) : Step → Bool
  | .farkas ws => isPosNonnegAux (linComb d ws (row :: E)) false
  | .jump target Ds M =>
    decide (target < idx) &&
    match nodes[target]? with
    | none => false
    | some nd => checkImplies d (row :: E) nd.eqs Ds M
  | .jumpRefl target Ds M =>
    allowRefl && decide (target < idx) &&
    match nodes[target]? with
    | none => false
    | some nd => checkImplies d (row :: E) (nd.eqs.map List.reverse) Ds M

def checkQuadSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) :
    List (ℕ × ℕ × ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | r :: rs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) s &&
    checkQuadSteps d allowRefl nodes idx E rs ss
  | _, _ => false

def checkGenLSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    List (ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | pq :: pqs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d 0 i pq.1 pq.2) s &&
    checkGenLSteps d allowRefl nodes idx E i pqs ss
  | _, _ => false

def checkGenRSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    List (ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | pq :: pqs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d i d pq.1 pq.2) s &&
    checkGenRSteps d allowRefl nodes idx E i pqs ss
  | _, _ => false

def checkNode (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) (idx : ℕ) : Bool :=
  let allowRefl := goalRows.isEmpty
  match nodes[idx]? with
  | none => false
  | some nd =>
    nd.eqs.all (fun r => r.length == d) &&
    match nd.act with
    | .farkas ws => isPosNonnegAux (linComb d ws nd.eqs) false
    | .chain P ws =>
      (P.length == T) &&
      P.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d)) &&
      checkChainSteps d nd.eqs P ws
    | .ray u Ds W_eq W_sums => checkRay d L T nd.eqs u Ds W_eq W_sums
    | .coll P steps =>
      validPairsB d T P && checkQuadSteps d allowRefl nodes idx nd.eqs (nestedQuads P) steps
    | .genL i steps =>
      allowGen && decide (3 ≤ i) && decide (i ≤ d) &&
      checkGenLSteps d allowRefl nodes idx nd.eqs i (genLCands i) steps
    | .genR i steps =>
      allowGen && decide (i + 3 ≤ d) &&
      checkGenRSteps d allowRefl nodes idx nd.eqs i (genRCands d i) steps
    | .goal Ds M =>
      !goalRows.isEmpty && checkImplies d nd.eqs goalRows Ds M

def checkRange (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    checkNode d L T allowGen goalRows nodes start &&
    checkRange d L T allowGen goalRows nodes (start + 1) count

/-! ## Soundness Proofs -/

lemma checkRange_sound (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) : ∀ (start count : ℕ),
    checkRange d L T allowGen goalRows nodes start count = true →
    ∀ idx, start ≤ idx → idx < start + count →
      checkNode d L T allowGen goalRows nodes idx = true
  | _, 0, _, _, h1, h2 => by omega
  | start, count + 1, h, idx, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases he : idx = start
    · subst he; exact h.1
    · exact checkRange_sound d L T allowGen goalRows nodes (start + 1) count h.2 idx (by omega) (by omega)

lemma dot_replicate_zero : ∀ (d : ℕ) (g : List ℤ), dot (List.replicate d 0) g = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, _ :: gs => by simp [List.replicate, dot, dot_replicate_zero d gs]

lemma addScaled_length (w : ℤ) : ∀ (r acc : List ℤ), r.length = acc.length →
    (addScaled w r acc).length = acc.length
  | [], [], _ => rfl
  | _ :: rs, _ :: accs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [addScaled, List.length_cons, addScaled_length w rs accs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma dot_addScaled (w : ℤ) : ∀ (r acc g : List ℤ), r.length = acc.length →
    dot (addScaled w r acc) g = w * dot r g + dot acc g
  | [], [], _, _ => by simp [addScaled, dot]
  | r :: rs, acc :: accs, [], _ => by simp [addScaled, dot]
  | r :: rs, acc :: accs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := dot_addScaled w rs accs ys h
    cases r with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [addScaled, dot, ih]
        change acc * y + (w * dot rs ys + dot accs ys) = w * (0 * y + dot rs ys) + (acc * y + dot accs ys)
        ring
      | succ n =>
        simp only [addScaled, dot, ih]
        change (w * Int.ofNat (n + 1) + acc) * y + (w * dot rs ys + dot accs ys) =
          w * (Int.ofNat (n + 1) * y + dot rs ys) + (acc * y + dot accs ys)
        ring
    | negSucc n =>
      simp only [addScaled, dot, ih]
      change (w * Int.negSucc n + acc) * y + (w * dot rs ys + dot accs ys) =
        w * (Int.negSucc n * y + dot rs ys) + (acc * y + dot accs ys)
      ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

lemma linComb_length (d : ℕ) : ∀ (ws : List ℤ) (rs : List (List ℤ)),
    (∀ r ∈ rs, r.length = d) → (linComb d ws rs).length = d
  | [], _, _ => List.length_replicate
  | w :: _, [], _ => by
    cases w with
    | ofNat n => cases n <;> exact List.length_replicate
    | negSucc _ => exact List.length_replicate
  | w :: ws, r :: rs, hr => by
    have hr0 : r.length = d := hr r (by simp)
    have htl := linComb_length d ws rs (fun x hx => hr x (by simp [hx]))
    cases w with
    | ofNat n =>
      cases n with
      | zero => exact htl
      | succ n =>
        change (addScaled (Int.ofNat (n + 1)) r (linComb d ws rs)).length = d
        rw [addScaled_length _ r _ (by omega), htl]
    | negSucc n =>
      change (addScaled (Int.negSucc n) r (linComb d ws rs)).length = d
      rw [addScaled_length _ r _ (by omega), htl]

lemma dot_linComb (d : ℕ) : ∀ (ws : List ℤ) (rs : List (List ℤ)) (g : List ℤ),
    (∀ r ∈ rs, r.length = d ∧ dot r g = 0) → dot (linComb d ws rs) g = 0
  | [], _, g, _ => dot_replicate_zero d g
  | w :: _, [], g, _ => by
    cases w with
    | ofNat n => cases n <;> exact dot_replicate_zero d g
    | negSucc _ => exact dot_replicate_zero d g
  | w :: ws, r :: rs, g, hr => by
    have hr0 := hr r (by simp)
    have htl_len := linComb_length d ws rs (fun x hx => (hr x (by simp [hx])).1)
    have htl_dot := dot_linComb d ws rs g (fun x hx => hr x (by simp [hx]))
    cases w with
    | ofNat n =>
      cases n with
      | zero => exact htl_dot
      | succ n =>
        change dot (addScaled (Int.ofNat (n + 1)) r (linComb d ws rs)) g = 0
        rw [dot_addScaled _ r _ g (by omega), hr0.2, htl_dot]
        ring
    | negSucc n =>
      change dot (addScaled (Int.negSucc n) r (linComb d ws rs)) g = 0
      rw [dot_addScaled _ r _ g (by omega), hr0.2, htl_dot]
      ring

lemma dot_scaleRow (c : ℤ) : ∀ (r g : List ℤ), dot (scaleRow c r) g = c * dot r g
  | [], _ => by simp [scaleRow, dot]
  | _ :: _, [] => by simp [scaleRow, dot]
  | x :: xs, y :: ys => by
    simp only [scaleRow, List.map_cons, dot]
    change c * x * y + dot (scaleRow c xs) ys = c * (x * y + dot xs ys)
    rw [dot_scaleRow c xs ys]
    ring

lemma dot_pos_of_isPosNonnegAux : ∀ (v g : List ℤ) (b : Bool),
    v.length = g.length → (∀ x ∈ g, 0 < x) → isPosNonnegAux v b = true →
    (if b then 0 ≤ dot v g else 0 < dot v g)
  | [], [], b, _, _, hb => by
    cases b
    · simp [isPosNonnegAux] at hb
    · simp [dot]
  | x :: xs, y :: ys, b, hl, hg, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hy : 0 < y := hg y (by simp)
    have hys : ∀ z ∈ ys, 0 < z := fun z hz => hg z (by simp [hz])
    cases x with
    | negSucc n => simp [isPosNonnegAux] at hb
    | ofNat n =>
      cases n with
      | zero =>
        have ih := dot_pos_of_isPosNonnegAux xs ys b hl hys hb
        change (if b = true then 0 ≤ (0 : ℤ) * y + dot xs ys else 0 < (0 : ℤ) * y + dot xs ys)
        simp only [zero_mul, zero_add]
        exact ih
      | succ n =>
        have ih := dot_pos_of_isPosNonnegAux xs ys true hl hys hb
        simp only [ite_true] at ih
        simp only [dot]
        have hn : (0 : ℤ) < Int.ofNat (n + 1) := Int.natCast_pos.mpr (Nat.succ_pos n)
        have hpos : 0 < Int.ofNat (n + 1) * y := mul_pos hn hy
        cases b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

lemma dot_reverse : ∀ (r g : List ℤ), r.length = g.length →
    dot r.reverse g = dot r g.reverse := by
  have dot_append : ∀ (r1 r2 g1 g2 : List ℤ), r1.length = g1.length →
      dot (r1 ++ r2) (g1 ++ g2) = dot r1 g1 + dot r2 g2 := by
    intro r1
    induction r1 with
    | nil =>
      intro r2 g1 g2 h
      cases g1 with
      | nil => simp [dot]
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro r2 g1 g2 h
      cases g1 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.cons_append, dot, ih r2 ys g2 h]
        ring
  intro r
  induction r with
  | nil => intro g h; cases g <;> simp [dot] at h ⊢
  | cons x xs ih =>
    intro g h
    have hne : g ≠ [] := by intro he; subst he; simp at h
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨y, ys, hrev⟩
    have hg : g = ys.reverse ++ [y] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hg, List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_singleton]
    have hlen : xs.length = ys.length := by
      rw [hg, List.length_append, List.length_reverse, List.length_singleton] at h
      simp only [List.length_cons] at h
      omega
    rw [dot_append xs.reverse [x] ys.reverse [y] (by simp [hlen])]
    simp only [List.singleton_append, dot]
    have := ih ys.reverse (by simp [hlen])
    rw [List.reverse_reverse] at this
    rw [this]
    ring

def gapsOf {d : ℕ} (a : Fin (d + 1) → ℕ) : List ℤ :=
  (List.finRange d).map fun j => (a j.succ : ℤ) - (a j.castSucc : ℤ)

lemma gapsOf_length {d : ℕ} (a : Fin (d + 1) → ℕ) : (gapsOf a).length = d := by
  simp [gapsOf]

lemma gapsOf_pos {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) :
    ∀ x ∈ gapsOf a, 0 < x := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  have hlt : a j.castSucc < a j.succ := hs (by simp [Fin.lt_def])
  omega

lemma dot_map_add {α : Type*} (f1 f2 : α → ℤ) : ∀ (l : List α) (g : List ℤ),
    dot (l.map fun x => f1 x + f2 x) g = dot (l.map f1) g + dot (l.map f2) g
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, dot, dot_map_add f1 f2 xs ys]
    ring

lemma dot_map_sub {α : Type*} (f1 f2 : α → ℤ) : ∀ (l : List α) (g : List ℤ),
    dot (l.map fun x => f1 x - f2 x) g = dot (l.map f1) g - dot (l.map f2) g
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, dot, dot_map_sub f1 f2 xs ys]
    ring

lemma range_eq_map_finRange (d : ℕ) : List.range d = (List.finRange d).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma dot_eq_sum_fin {d : ℕ} (f : ℕ → ℤ) (g : Fin d → ℤ) :
    dot ((List.range d).map f) ((List.finRange d).map g) =
      ∑ j : Fin d, f j.val * g j := by
  have h : ∀ (l : List (Fin d)),
      dot ((l.map Fin.val).map f) (l.map g) = (l.map fun j => f j.val * g j).sum := by
    intro l
    induction l with
    | nil => simp [dot]
    | cons j js ih =>
      simp only [List.map_cons, dot, List.sum_cons, ih]
  rw [range_eq_map_finRange d, h (List.finRange d), Fin.sum_univ_def]

lemma dot_prefix {d : ℕ} (a : Fin (d + 1) → ℕ) (hz : a 0 = 0) (m : ℕ) (hm : m ≤ d) :
    dot ((List.range d).map fun j => if j < m then (1 : ℤ) else 0) (gapsOf a) =
      (a ⟨m, Nat.lt_succ_of_le hm⟩ : ℤ) := by
  unfold gapsOf
  rw [dot_eq_sum_fin]
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, ite_false, zero_mul, Finset.sum_const_zero]
    exact congrArg Nat.cast hz.symm
  | succ m ih =>
    have ihm := ih (by omega)
    let j0 : Fin d := ⟨m, by omega⟩
    have hterm : ∀ j : Fin d,
        (if j.val < m + 1 then (1 : ℤ) else 0) * ((a j.succ : ℤ) - (a j.castSucc : ℤ)) =
        (if j.val < m then (1 : ℤ) else 0) * ((a j.succ : ℤ) - (a j.castSucc : ℤ)) +
        (if j = j0 then (a j0.succ : ℤ) - (a j0.castSucc : ℤ) else 0) := by
      intro j
      by_cases hj : j = j0
      · subst hj
        have hlt1 : j0.val < m + 1 := by simp [j0]
        have hlt2 : ¬ j0.val < m := by simp [j0]
        simp [hlt1, hlt2]
      · have hjv : j.val ≠ m := fun h => hj (Fin.ext h)
        have hiff : j.val < m + 1 ↔ j.val < m := by omega
        simp [hj, hiff]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j0), ihm]
    have h1 : a j0.castSucc = a ⟨m, by omega⟩ := rfl
    have h2 : a j0.succ = a ⟨m + 1, by omega⟩ := rfl
    rw [h1, h2]
    ring

lemma dot_quadRow {d : ℕ} (a : Fin (d + 1) → ℕ) (hz : a 0 = 0)
    (p1 q1 p2 q2 : ℕ) (hp1 : p1 ≤ d) (hq1 : q1 ≤ d) (hp2 : p2 ≤ d) (hq2 : q2 ≤ d) :
    dot (quadRow d p1 q1 p2 q2) (gapsOf a) =
      (a ⟨p1, Nat.lt_succ_of_le hp1⟩ : ℤ) + (a ⟨q1, Nat.lt_succ_of_le hq1⟩ : ℤ) -
      (a ⟨p2, Nat.lt_succ_of_le hp2⟩ : ℤ) - (a ⟨q2, Nat.lt_succ_of_le hq2⟩ : ℤ) := by
  unfold quadRow
  rw [dot_map_sub, dot_map_sub, dot_map_add,
      dot_prefix a hz p1 hp1, dot_prefix a hz q1 hq1,
      dot_prefix a hz p2 hp2, dot_prefix a hz q2 hq2]

lemma quadRow_length (d p1 q1 p2 q2 : ℕ) : (quadRow d p1 q1 p2 q2).length = d := by
  simp [quadRow]

lemma checkImplies_sound (d : ℕ) (g : List ℤ) (src : List (List ℤ))
    (hsrc : ∀ r ∈ src, r.length = d ∧ dot r g = 0) :
    ∀ (tgt : List (List ℤ)) (Ds : List ℕ) (M : List (List ℤ)),
      checkImplies d src tgt Ds M = true → ∀ r ∈ tgt, dot r g = 0
  | [], [], [], _, _, hr => by simp at hr
  | r :: rs, D :: Ds, ws :: M, h, x, hx => by
    simp only [checkImplies, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have h0 := dot_linComb d ws src g hsrc
      rw [h.1.2, dot_scaleRow] at h0
      have hD : (Int.ofNat D) ≠ 0 := by intro he; exact Nat.ne_of_gt h.1.1 (Int.ofNat.inj he)
      exact (mul_eq_zero.mp h0).resolve_left hD
    · exact checkImplies_sound d g src hsrc rs Ds M h.2 x hx
  | _ :: _, [], _, h, _, _ => by simp [checkImplies] at h
  | _ :: _, _ :: _, [], h, _, _ => by simp [checkImplies] at h
  | [], _ :: _, _, h, _, _ => by simp [checkImplies] at h
  | [], [], _ :: _, h, _, _ => by simp [checkImplies] at h

lemma memPairB_iff (p : ℕ × ℕ) : ∀ l, memPairB p l = true ↔ p ∈ l
  | [] => by simp [memPairB]
  | q :: t => by
    simp only [memPairB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_cons, memPairB_iff p t]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; exact Prod.ext h1 h2
      · right; exact h
    · rintro (rfl | h)
      · left; exact ⟨rfl, rfl⟩
      · right; exact h

lemma nodupPairB_sound : ∀ l, nodupPairB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | p :: t, h => by
    simp only [nodupPairB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupPairB_sound t h.2⟩
    intro hp
    have := (memPairB_iff p t).mpr hp
    rw [h.1] at this
    cases this

lemma validPairsB_sound (d T : ℕ) (P : List (ℕ × ℕ)) (h : validPairsB d T P = true) :
    P.length = T ∧ P.Nodup ∧ ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d := by
  simp only [validPairsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, nodupPairB_sound P h.1.2, h.2⟩

lemma strictIncNat_lt_all : ∀ {x : ℕ} {t : List ℕ},
    strictIncNatB (x :: t) = true → ∀ z ∈ t, x < z
  | _, [], _, z, hz => by simp at hz
  | x, y :: t, h, z, hz => by
    simp only [strictIncNatB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (strictIncNat_lt_all h.2 z hz)

lemma strictIncNat_nodup : ∀ {l : List ℕ}, strictIncNatB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: t, h => by
    have h2 : strictIncNatB (y :: t) = true := by
      simp only [strictIncNatB, Bool.and_eq_true] at h; exact h.2
    exact List.nodup_cons.mpr ⟨fun hx => (strictIncNat_lt_all h x hx).ne rfl, strictIncNat_nodup h2⟩

lemma distinct_sums_card_le {d T : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a)
    (P : List (ℕ × ℕ)) (hlen : P.length = T)
    (hbnd : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d)
    (hnodup : (P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).Nodup) :
    T ≤ (restrictedSumset (Finset.univ.image a)).card := by
  let sums := P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
      a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hc : sums.toFinset.card = T := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  rw [← hc]
  apply Finset.card_le_card
  intro s hs_mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs_mem)
  have hpb := hbnd p hp
  have hlt : (⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) <
      ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
    simp only [Fin.lt_def]; omega
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (hs hlt).ne

lemma checkChainSteps_inc {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0) :
    ∀ (P : List (ℕ × ℕ)) (W : List (List ℤ)),
      (∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d) →
      checkChainSteps d E P W = true →
      strictIncNatB (P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) = true
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | p1 :: p2 :: ps, ws :: W, hbnd, h => by
    simp only [checkChainSteps, Bool.and_eq_true] at h
    have hp1 := hbnd p1 (by simp)
    have hp2 := hbnd p2 (by simp)
    have htl := checkChainSteps_inc a hs hz E hE (p2 :: ps) W (fun p hp => hbnd p (by simp [hp])) h.2
    have hlen_lc := linComb_length d ws E (fun r hr => (hE r hr).1)
    have hlen_v : (addScaled 1 (quadRow d p2.1 p2.2 p1.1 p1.2) (linComb d ws E)).length = (gapsOf a).length := by
      rw [addScaled_length 1 _ _ (by rw [quadRow_length, hlen_lc]), hlen_lc, gapsOf_length]
    have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false hlen_v (gapsOf_pos a hs) h.1
    simp only [Bool.false_eq_true, ite_false] at hpos
    rw [dot_addScaled 1 _ _ (gapsOf a) (by rw [quadRow_length, hlen_lc]),
        dot_linComb d ws E (gapsOf a) hE,
        dot_quadRow a hz p2.1 p2.2 p1.1 p1.2 (by omega) hp2.2 (by omega) hp1.2] at hpos
    have ha1 : (⟨min p1.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p1.1, by omega⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    have ha2 : (⟨min p1.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p1.2, by omega⟩ :=
      Fin.ext (Nat.min_eq_left hp1.2)
    have ha3 : (⟨min p2.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p2.1, by omega⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    have ha4 : (⟨min p2.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p2.2, by omega⟩ :=
      Fin.ext (Nat.min_eq_left hp2.2)
    have hlt : a ⟨min p1.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p1.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ <
        a ⟨min p2.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p2.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
      rw [ha1, ha2, ha3, ha4]; omega
    simp only [List.map_cons, strictIncNatB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt, htl⟩
  | _ :: _ :: _, [], _, h => by simp [checkChainSteps] at h
  | [], _ :: _, _, h => by simp [checkChainSteps] at h
  | [_], _ :: _, _, h => by simp [checkChainSteps] at h

lemma dot_rayRow {d : ℕ} (a : Fin (d + 1) → ℕ) (D u0 uj j : ℕ) (hd : 0 < d) (hj0 : 0 < j) (hjd : j < d) :
    dot (rayRow d D u0 uj j) (gapsOf a) =
      (D : ℤ) * ((u0 : ℤ) * ((a ⟨j + 1, by omega⟩ : ℤ) - (a ⟨j, by omega⟩ : ℤ)) -
                 (uj : ℤ) * ((a ⟨1, by omega⟩ : ℤ) - (a 0 : ℤ))) := by
  unfold rayRow gapsOf
  rw [dot_eq_sum_fin]
  let i0 : Fin d := ⟨0, hd⟩
  let ij : Fin d := ⟨j, hjd⟩
  have hne : i0 ≠ ij := by intro h; have := congrArg Fin.val h; simp [i0, ij] at this; omega
  have hterm : ∀ x : Fin d,
      (if x.val == 0 then -(Int.ofNat (D * uj)) else if x.val == j then Int.ofNat (D * u0) else 0) *
        ((a x.succ : ℤ) - (a x.castSucc : ℤ)) =
      (if x = i0 then -(Int.ofNat (D * uj)) * ((a i0.succ : ℤ) - (a i0.castSucc : ℤ)) else 0) +
      (if x = ij then Int.ofNat (D * u0) * ((a ij.succ : ℤ) - (a ij.castSucc : ℤ)) else 0) := by
    intro x
    by_cases hx0 : x = i0
    · subst hx0; simp [i0, hne]
    · by_cases hxj : x = ij
      · subst hxj; simp [ij, hne.symm, show ¬ (j == 0) by simp; omega]
      · have h1 : ¬ (x.val == 0) := by simp; intro h; exact hx0 (Fin.ext h)
        have h2 : ¬ (x.val == j) := by simp; intro h; exact hxj (Fin.ext h)
        simp [hx0, hxj, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i0), if_pos (Finset.mem_univ ij)]
  have h0c : a i0.castSucc = a 0 := rfl
  have h0s : a i0.succ = a ⟨1, by omega⟩ := rfl
  have hjc : a ij.castSucc = a ⟨j, by omega⟩ := rfl
  have hjs : a ij.succ = a ⟨j + 1, by omega⟩ := rfl
  rw [h0c, h0s, hjc, hjs]
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
  ring

lemma gcdList_dvd : ∀ (u : List ℕ) (c : ℕ), (∀ x ∈ u, c ∣ x) → c ∣ gcdList u
  | [], _, _ => dvd_zero _
  | x :: xs, c, h => Nat.dvd_gcd (h x (by simp)) (gcdList_dvd xs c fun y hy => h y (by simp [hy]))

lemma prefixSumAt_succ (u : List ℕ) (j : ℕ) (hj : j < u.length) :
    prefixSumAt u (j + 1) = prefixSumAt u j + u[j] := by
  unfold prefixSumAt
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]

lemma ray_eq {d : ℕ} (a v : Fin (d + 1) → ℕ) (hd : 0 < d)
    (hv1 : 0 < v ⟨1, by omega⟩)
    (ha_gcd : (Finset.univ.image a).gcd id = 1)
    (hv_gcd : (Finset.univ.image v).gcd id = 1)
    (hprop : ∀ i : Fin (d + 1), a i * v ⟨1, by omega⟩ = a ⟨1, by omega⟩ * v i) : a = v := by
  set a1 := a ⟨1, by omega⟩
  set v1 := v ⟨1, by omega⟩
  set g := Nat.gcd a1 v1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hv1
  have hga : g ∣ a1 := Nat.gcd_dvd_left _ _
  have hgv : g ∣ v1 := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (a1 / g) (v1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul : ∀ i : Fin (d + 1), a i * (v1 / g) = (a1 / g) * v i := by
    intro i
    have h1 := hprop i
    have ha1e : a1 = g * (a1 / g) := (Nat.mul_div_cancel' hga).symm
    have hv1e : v1 = g * (v1 / g) := (Nat.mul_div_cancel' hgv).symm
    have : g * (a i * (v1 / g)) = g * ((a1 / g) * v i) := by
      calc g * (a i * (v1 / g)) = a i * (g * (v1 / g)) := by ring
        _ = a i * v1 := by rw [← hv1e]
        _ = a1 * v i := h1
        _ = (g * (a1 / g)) * v i := by rw [← ha1e]
        _ = g * ((a1 / g) * v i) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hv_div : v1 / g = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hv_gcd]
    apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change v1 / g ∣ v i
    exact hcop.symm.dvd_of_dvd_mul_left ⟨a i, by rw [← hmul i, mul_comm]⟩
  have ha_div : a1 / g = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha_gcd]
    apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change a1 / g ∣ a i
    have hdiv : a1 / g ∣ v1 / g * a i := ⟨v i, by rw [mul_comm (v1 / g), hmul i]⟩
    exact hcop.dvd_of_dvd_mul_left hdiv
  funext i
  have := hmul i
  rw [hv_div, ha_div, Nat.mul_one, Nat.one_mul] at this
  exact this

lemma checkRayEqsAux_sound {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (u0 : ℕ) (hd : 0 < d) :
    ∀ (start : ℕ) (us : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)),
      0 < start → (hlen : start + us.length = d) →
      checkRayEqsAux d E u0 start us Ds W_eq = true →
      ∀ (k : ℕ) (hk : k < us.length),
        u0 * (a ⟨start + k + 1, by omega⟩ - a ⟨start + k, by omega⟩) =
        us[k] * a ⟨1, by omega⟩
  | _, [], _, _, _, _, _, _, hk => by simp at hk
  | start, uj :: us, D :: Ds, ws :: W, hst, hlen, h, k, hk => by
    simp only [checkRayEqsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases k with
    | zero =>
      simp only [List.length_cons] at hlen
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have h0 := dot_linComb d ws E (gapsOf a) hE
      rw [h.1.2, dot_rayRow a D u0 uj start hd hst (by omega)] at h0
      have hD : (D : ℤ) ≠ 0 := by omega
      have hdiff := (mul_eq_zero.mp h0).resolve_left hD
      have hlt : a ⟨start, by omega⟩ < a ⟨start + 1, by omega⟩ := hs (by simp [Fin.lt_def])
      rw [hz, Nat.cast_zero, sub_zero] at hdiff
      have hsub : ((a ⟨start + 1, by omega⟩ - a ⟨start, by omega⟩ : ℕ) : ℤ) =
          (a ⟨start + 1, by omega⟩ : ℤ) - (a ⟨start, by omega⟩ : ℤ) := by omega
      have hmulZ : ((u0 * (a ⟨start + 1, by omega⟩ - a ⟨start, by omega⟩) : ℕ) : ℤ) =
          ((uj * a ⟨1, by omega⟩ : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hsub]; linarith
      exact Int.ofNat.inj hmulZ
    | succ k =>
      simp only [List.length_cons] at hlen hk
      have ih := checkRayEqsAux_sound a hs hz E hE u0 hd (start + 1) us Ds W
        (by omega) (by omega) h.2 k (by omega)
      have hi1 : (⟨start + (k + 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨start + 1 + k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hi2 : (⟨start + (k + 1), by omega⟩ : Fin (d + 1)) = ⟨start + 1 + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [List.getElem_cons_succ, hi1, hi2]
      exact ih
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [checkRayEqsAux] at h
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [checkRayEqsAux] at h

lemma checkRay_false {d L T : ℕ} (a : Fin (d + 1) → ℕ)
    (hs : StrictMono a) (hz : a 0 = 0) (hg : (Finset.univ.image a).gcd id = 1)
    (hl : L ≤ a (Fin.last d)) (hb : (restrictedSumset (Finset.univ.image a)).card < T)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (u : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ))
    (hray : checkRay d L T E u Ds W_eq W_sums = true) : False := by
  cases u with
  | nil => simp [checkRay] at hray
  | cons u0 ut =>
    simp only [checkRay, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at hray
    obtain ⟨⟨⟨⟨hlen, hpos⟩, hgcd⟩, heqs⟩, hterm⟩ := hray
    have hd : 0 < d := by simp at hlen; omega
    have hu0 : 0 < u0 := hpos u0 (by simp)
    have hstep := checkRayEqsAux_sound a hs hz E hE u0 hd 1 ut Ds W_eq (by omega) (by simp at hlen; omega) heqs
    let v : Fin (d + 1) → ℕ := fun i => prefixSumAt (u0 :: ut) i.val
    have hv0 : v 0 = 0 := by simp [v, prefixSumAt]
    have hv1 : v ⟨1, by omega⟩ = u0 := by simp [v, prefixSumAt]
    have hprop : ∀ i : Fin (d + 1), a i * v ⟨1, by omega⟩ = a ⟨1, by omega⟩ * v i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => simp [hv0, hz]
      | succ i ih =>
        have ihi := ih (by omega)
        have hlt : a ⟨i, by omega⟩ < a ⟨i + 1, by omega⟩ := hs (by simp [Fin.lt_def])
        have hvsucc : v ⟨i + 1, hi⟩ = v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega) :=
          prefixSumAt_succ (u0 :: ut) i (by omega)
        have hgap : u0 * (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) = (u0 :: ut)[i]'(by omega) * a ⟨1, by omega⟩ := by
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have : a ⟨0, by omega⟩ = 0 := hz
            rw [this, Nat.sub_zero]
          | succ k =>
            have hk := hstep k (by simp at hlen; omega)
            have hi1 : (⟨k + 1 + 1, hi⟩ : Fin (d + 1)) = ⟨1 + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi2 : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨1 + k, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [List.getElem_cons_succ, hi1, hi2]
            exact hk
        rw [hv1] at ihi
        rw [hvsucc, hv1]
        have hsplit : a ⟨i + 1, hi⟩ = a ⟨i, by omega⟩ + (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) := by omega
        calc a ⟨i + 1, hi⟩ * u0
            = a ⟨i, by omega⟩ * u0 + u0 * (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) := by
              conv_lhs => rw [hsplit]
              ring
          _ = a ⟨1, by omega⟩ * v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega) * a ⟨1, by omega⟩ := by
              rw [ihi, hgap]
          _ = a ⟨1, by omega⟩ * (v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega)) := by ring
    have hv_gcd : (Finset.univ.image v).gcd id = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd : (Finset.univ.image v).gcd id ∣ gcdList (u0 :: ut) := by
        apply gcdList_dvd
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hd1 : (Finset.univ.image v).gcd id ∣ v ⟨j + 1, by omega⟩ :=
          Finset.gcd_dvd (Finset.mem_image.mpr ⟨⟨j + 1, by omega⟩, Finset.mem_univ _, rfl⟩) (f := id)
        have hd0 : (Finset.univ.image v).gcd id ∣ v ⟨j, by omega⟩ :=
          Finset.gcd_dvd (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩) (f := id)
        have hvsucc : v ⟨j + 1, by omega⟩ = v ⟨j, by omega⟩ + (u0 :: ut)[j] :=
          prefixSumAt_succ (u0 :: ut) j hj
        have := Nat.dvd_sub hd1 hd0
        rw [hvsucc, Nat.add_sub_cancel_left] at this
        exact this
      rwa [hgcd] at hdvd
    have hav : a = v := ray_eq a v hd (by rw [hv1]; exact hu0) hg hv_gcd hprop
    subst hav
    rcases hterm with hltL | hsums
    · have hlast : v (Fin.last d) = (u0 :: ut).sum := by
        simp [v, prefixSumAt, ← hlen]
      omega
    · simp only [checkConcreteSums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hsums
      have hmap : (W_sums.map fun p => v ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
          v ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) =
          (W_sums.map fun p => prefixSumAt (u0 :: ut) p.1 + prefixSumAt (u0 :: ut) p.2) := by
        apply List.map_congr_left
        intro p hp
        have hpb := hsums.1.2 p hp
        simp only [v, Nat.min_eq_left (by omega : p.1 ≤ d), Nat.min_eq_left hpb.2]
      have hcard := distinct_sums_card_le v hs W_sums hsums.1.1 hsums.1.2
        (by rw [hmap]; exact strictIncNat_nodup hsums.2)
      omega

lemma nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (p q : Fin k × Fin k) (hn : p ≠ q)
    (he : a p.1 + a p.2 = a q.1 + a q.2) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left; exact ⟨h, hs.lt_iff_lt.mp (by have := hs h; omega)⟩
  · exact False.elim (hn (Prod.ext h (hs.injective (by rw [h] at he; omega))))
  · right; exact ⟨h, hs.lt_iff_lt.mp (by have := hs h; omega)⟩

lemma collision_nested {d T : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (P : List (ℕ × ℕ)) (hvalid : validPairsB d T P = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < T) :
    ∃ r ∈ nestedQuads P, dot (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) (gapsOf a) = 0 := by
  obtain ⟨hlen, hnodup, hbnd⟩ := validPairsB_sound d T P hvalid
  let toFin : ℕ × ℕ → Fin (d + 1) × Fin (d + 1) :=
    fun p => (⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  let P' := P.map toFin
  have hnodup' : P'.Nodup := by
    refine List.Nodup.map_on ?_ hnodup
    intro p hp q hq he
    have hpB := hbnd p hp; have hqB := hbnd q hq
    have h1 := congrArg (fun x => x.1.val) he
    have h2 := congrArg (fun x => x.2.val) he
    dsimp [toFin] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hcard : (restrictedSumset (Finset.univ.image a)).card < P'.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup', List.length_map, hlen]; exact hb
  obtain ⟨p', hp', q', hq', hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun p => a p.1 + a p.2) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have hpB := hbnd p hp
      have hlt : (toFin p).1 < (toFin p).2 := by simp only [toFin, Fin.lt_def]; omega
      exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (hs hlt).ne)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp')
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq')
  have hpB := hbnd p hp; have hqB := hbnd q hq
  have finish : ∀ u ∈ P, ∀ v ∈ P, u.1 < v.1 → v.2 < u.2 →
      a (toFin u).1 + a (toFin u).2 = a (toFin v).1 + a (toFin v).2 →
      ∃ r ∈ nestedQuads P, dot (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) (gapsOf a) = 0 := by
    intro u hu v hv h1 h2 heq
    have huB := hbnd u hu; have hvB := hbnd v hv
    refine ⟨(u.1, v.1, v.2, u.2), ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨u, hu, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, by simp [h1, h2]⟩, rfl⟩⟩
    · rw [dot_quadRow a hz u.1 u.2 v.1 v.2 (by omega) huB.2 (by omega) hvB.2]
      have hu1 : (toFin u).1 = ⟨u.1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hu2 : (toFin u).2 = ⟨u.2, by omega⟩ := Fin.ext (Nat.min_eq_left huB.2)
      have hv1 : (toFin v).1 = ⟨v.1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hv2 : (toFin v).2 = ⟨v.2, by omega⟩ := Fin.ext (Nat.min_eq_left hvB.2)
      rw [hu1, hu2, hv1, hv2] at heq
      omega
  rcases nested_collision a hs (toFin p) (toFin q) hne he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [toFin, Fin.lt_def] at h1 h2
    exact finish p hp q hq (by omega) (by omega) he
  · simp only [toFin, Fin.lt_def] at h1 h2
    exact finish q hq p hp (by omega) (by omega) he.symm

def Valid (d L T : ℕ) (allowGen : Bool) (a : Fin (d + 1) → ℕ) : Prop :=
  StrictMono a ∧ a 0 = 0 ∧ (Finset.univ.image a).gcd id = 1 ∧
  L ≤ a (Fin.last d) ∧ (restrictedSumset (Finset.univ.image a)).card < T ∧
  (allowGen = true →
    (∀ i : Fin (d + 1), 3 ≤ i.val → ∃ p q : Fin (d + 1),
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) ∧
    (∀ i : Fin (d + 1), i.val + 3 < d + 1 → ∃ p q : Fin (d + 1),
      i.val < p.val ∧ p.val < q.val ∧ q.val < d ∧ a i + a (Fin.last d) = a p + a q))

def revSeq {d : ℕ} (a : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  fun i => a (Fin.last d) - a ⟨d - i.val, by omega⟩

lemma revSeq_gaps {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) :
    gapsOf (revSeq a) = (gapsOf a).reverse := by
  unfold gapsOf
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < d := by simpa using h1
    rw [List.getElem_map, List.getElem_reverse, List.getElem_map]
    simp only [List.getElem_finRange, List.length_map, List.length_finRange, revSeq]
    have h1a : a ⟨d - ((Fin.cast (List.length_finRange) ⟨i, by rw [List.length_finRange]; exact hi⟩ : Fin d).succ : Fin (d + 1)).val, by omega⟩ =
        a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).castSucc) :=
      congrArg a (Fin.ext (by simp; omega))
    have h2a : a ⟨d - ((Fin.cast (List.length_finRange) ⟨i, by rw [List.length_finRange]; exact hi⟩ : Fin d).castSucc : Fin (d + 1)).val, by omega⟩ =
        a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).succ) :=
      congrArg a (Fin.ext (by simp; omega))
    rw [h1a, h2a]
    have hle1 : a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).castSucc) ≤ a (Fin.last d) := hs.monotone (Fin.le_last _)
    have hle2 : a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).succ) ≤ a (Fin.last d) := hs.monotone (Fin.le_last _)
    omega

lemma mem_restricted_iff {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  constructor
  · intro hs
    obtain ⟨⟨a,b⟩, hp, he⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

lemma revSeq_valid {d L T : ℕ} {allowGen : Bool} {a : Fin (d + 1) → ℕ}
    (hv : Valid d L T allowGen a) : Valid d L T allowGen (revSeq a) := by
  obtain ⟨hs, hz, hg, hl, hb, hgen⟩ := hv
  have hle : ∀ i : Fin (d + 1), a i ≤ a (Fin.last d) := fun i => hs.monotone (Fin.le_last i)
  have hb_sm : StrictMono (revSeq a) := by
    intro i j hij
    have hlt : (⟨d - j.val, by omega⟩ : Fin (d + 1)) < ⟨d - i.val, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have h1 := hs hlt
    have h2 := hle ⟨d - i.val, by omega⟩
    dsimp [revSeq]; omega
  have hb_0 : revSeq a 0 = 0 := by simp [revSeq, Fin.last]
  have hb_last : L ≤ revSeq a (Fin.last d) := by
    have h0 : (⟨d - d, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp)
    dsimp [revSeq]; rw [h0, hz]; omega
  have him : Finset.univ.image (revSeq a) = (Finset.univ.image a).image (fun x => a (Fin.last d) - x) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a ⟨d - i.val, by omega⟩, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨⟨d - i.val, by omega⟩, ?_⟩
      dsimp [revSeq]; congr 2; exact Fin.ext (by dsimp; omega)
  have hA_le : ∀ x ∈ Finset.univ.image a, x ≤ a (Fin.last d) := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hle i
  have hb_gcd : (Finset.univ.image (revSeq a)).gcd id = 1 := by
    rw [him]
    apply Nat.eq_one_of_dvd_one
    have h1 : ((Finset.univ.image a).image (fun x => a (Fin.last d) - x)).gcd id ∣
        (Finset.univ.image a).gcd id := by
      apply Finset.dvd_gcd_iff.mpr
      intro x hx
      have hlR : a (Fin.last d) ∈ (Finset.univ.image a).image (fun y => a (Fin.last d) - y) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hz⟩, by omega⟩
      have hxR : a (Fin.last d) - x ∈ (Finset.univ.image a).image (fun y => a (Fin.last d) - y) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hd := Nat.dvd_sub (Finset.gcd_dvd hlR (f := id)) (Finset.gcd_dvd hxR (f := id))
      simpa only [id_eq, Nat.sub_sub_self (hA_le x hx)] using hd
    rwa [hg] at h1
  have hb_card : (restrictedSumset (Finset.univ.image (revSeq a))).card < T := by
    rw [him]
    have hrefl : restrictedSumset ((Finset.univ.image a).image (fun x => a (Fin.last d) - x)) =
        (restrictedSumset (Finset.univ.image a)).image (fun s => 2 * a (Fin.last d) - s) := by
      ext s
      constructor
      · intro hs'
        obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_restricted_iff.mp hs'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have := hA_le u hu; have := hA_le v hv
        exact Finset.mem_image.mpr ⟨u + v, add_mem_restrictedSumset hu hv (by omega), by omega⟩
      · intro hs'
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs'
        obtain ⟨u, hu, v, hv, hne, rfl⟩ := mem_restricted_iff.mp hw
        have := hA_le u hu; have := hA_le v hv
        exact mem_restricted_iff.mpr ⟨a (Fin.last d) - u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
          a (Fin.last d) - v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, by omega, by omega⟩
    rw [hrefl]
    have hci : ((restrictedSumset (Finset.univ.image a)).image (fun s => 2 * a (Fin.last d) - s)).card =
        (restrictedSumset (Finset.univ.image a)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      obtain ⟨u1, hu1, v1, hv1, _, rfl⟩ := mem_restricted_iff.mp hx
      obtain ⟨u2, hu2, v2, hv2, _, rfl⟩ := mem_restricted_iff.mp hy
      have := hA_le u1 hu1; have := hA_le v1 hv1; have := hA_le u2 hu2; have := hA_le v2 hv2
      dsimp at he; omega
    rw [hci]; exact hb
  refine ⟨hb_sm, hb_0, hb_gcd, hb_last, hb_card, fun hag => ?_⟩
  obtain ⟨hgl, hgr⟩ := hgen hag
  constructor
  · intro i hi
    obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgr ⟨d - i.val, by omega⟩ (by dsimp; omega)
    dsimp only at hp hpq hqi
    refine ⟨⟨d - q.val, by omega⟩, ⟨d - p.val, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    have hp9 := hle p; have hq9 := hle q; have hi9 := hle ⟨d - i.val, by omega⟩
    have hfp : (⟨d - (d - p.val), by omega⟩ : Fin (d + 1)) = p := Fin.ext (by dsimp; omega)
    have hfq : (⟨d - (d - q.val), by omega⟩ : Fin (d + 1)) = q := Fin.ext (by dsimp; omega)
    have hf0 : (⟨d - (0 : Fin (d + 1)).val, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [Fin.last])
    dsimp only [revSeq]
    rw [hfp, hfq, hf0]
    omega
  · intro i hi
    obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgl ⟨d - i.val, by omega⟩ (by dsimp; omega)
    dsimp only at hp hpq hqi
    refine ⟨⟨d - q.val, by omega⟩, ⟨d - p.val, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    have hp9 := hle p; have hq9 := hle q; have hi9 := hle ⟨d - i.val, by omega⟩
    have hfp : (⟨d - (d - p.val), by omega⟩ : Fin (d + 1)) = p := Fin.ext (by dsimp; omega)
    have hfq : (⟨d - (d - q.val), by omega⟩ : Fin (d + 1)) = q := Fin.ext (by dsimp; omega)
    have hfd : (⟨d - (Fin.last d).val, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [Fin.last])
    dsimp only [revSeq]
    rw [hfp, hfq, hfd, hz]
    rw [hz] at he
    omega

lemma checkStep_sound {d L T : ℕ} {allowGen : Bool} {goalRows : List (List ℤ)}
    (nodes : List Node) (idx : ℕ)
    (hnodes_len : ∀ t < idx, ∀ nd, nodes[t]? = some nd → ∀ r ∈ nd.eqs, r.length = d)
    (ih : ∀ t < idx, ∀ nd, nodes[t]? = some nd →
      ∀ a, Valid d L T allowGen a → (∀ r ∈ nd.eqs, dot r (gapsOf a) = 0) →
        !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0)
    (a : Fin (d + 1) → ℕ) (hv : Valid d L T allowGen a)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (row : List ℤ) (hrow : row.length = d ∧ dot row (gapsOf a) = 0)
    (st : Step) (hst : checkStep d goalRows.isEmpty nodes idx E row st = true) :
    !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0 := by
  have hE' : ∀ r ∈ row :: E, r.length = d ∧ dot r (gapsOf a) = 0 := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr; exact hrow; exact hE r hr
  cases st with
  | farkas ws =>
    simp only [checkStep] at hst
    have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false
      (by rw [linComb_length d ws (row :: E) (fun r hr => (hE' r hr).1), gapsOf_length])
      (gapsOf_pos a hv.1) hst
    simp only [Bool.false_eq_true, ite_false] at hpos
    have h0 := dot_linComb d ws (row :: E) (gapsOf a) hE'
    omega
  | jump target Ds M =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hst
    cases hget : nodes[target]? with
    | none => rw [hget] at hst; simp at hst
    | some nd =>
      rw [hget] at hst
      exact ih target hst.1 nd hget a hv (checkImplies_sound d (gapsOf a) (row :: E) hE' nd.eqs Ds M hst.2)
  | jumpRefl target Ds M =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hst
    cases hget : nodes[target]? with
    | none => rw [hget] at hst; simp at hst
    | some nd =>
      rw [hget] at hst
      have himp := checkImplies_sound d (gapsOf a) (row :: E) hE' (nd.eqs.map List.reverse) Ds M hst.2
      have hsat_rev : ∀ r ∈ nd.eqs, dot r (gapsOf (revSeq a)) = 0 := by
        intro r hr
        have hrr := himp r.reverse (List.mem_map.mpr ⟨r, hr, rfl⟩)
        have hlen_r := hnodes_len target hst.1.2 nd hget r hr
        rw [revSeq_gaps a hv.1, ← dot_reverse r (gapsOf a) (by rw [gapsOf_length]; exact hlen_r)]
        exact hrr
      have hres := ih target hst.1.2 nd hget (revSeq a) (revSeq_valid hv) hsat_rev
      rw [hst.1.1] at hres
      simp at hres

lemma checkQuadSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) :
    ∀ (qs : List (ℕ × ℕ × ℕ × ℕ)) (ss : List Step),
      checkQuadSteps d allowRefl nodes idx E qs ss = true →
      ∀ r ∈ qs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) s = true
  | [], [], _, _, hr => by simp at hr
  | q :: qs, s :: ss, h, r, hr => by
    simp only [checkQuadSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨s, h.1⟩
    · exact checkQuadSteps_sound d allowRefl nodes idx E qs ss h.2 r hr
  | _ :: _, [], h, _, _ => by simp [checkQuadSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkQuadSteps] at h

lemma checkGenLSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    ∀ (pqs : List (ℕ × ℕ)) (ss : List Step),
      checkGenLSteps d allowRefl nodes idx E i pqs ss = true →
      ∀ pq ∈ pqs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d 0 i pq.1 pq.2) s = true
  | [], [], _, _, hr => by simp at hr
  | pq :: pqs, s :: ss, h, x, hx => by
    simp only [checkGenLSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, h.1⟩
    · exact checkGenLSteps_sound d allowRefl nodes idx E i pqs ss h.2 x hx
  | _ :: _, [], h, _, _ => by simp [checkGenLSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkGenLSteps] at h

lemma checkGenRSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    ∀ (pqs : List (ℕ × ℕ)) (ss : List Step),
      checkGenRSteps d allowRefl nodes idx E i pqs ss = true →
      ∀ pq ∈ pqs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d i d pq.1 pq.2) s = true
  | [], [], _, _, hr => by simp at hr
  | pq :: pqs, s :: ss, h, x, hx => by
    simp only [checkGenRSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, h.1⟩
    · exact checkGenRSteps_sound d allowRefl nodes idx E i pqs ss h.2 x hx
  | _ :: _, [], h, _, _ => by simp [checkGenRSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkGenRSteps] at h

theorem checkDAG_sound {d L T : ℕ} {allowGen : Bool} {goalRows : List (List ℤ)}
    (nodes : List Node)
    (hok : ∀ idx < nodes.length, checkNode d L T allowGen goalRows nodes idx = true) :
    ∀ idx < nodes.length, ∀ nd, nodes[idx]? = some nd →
      ∀ a, Valid d L T allowGen a → (∀ r ∈ nd.eqs, dot r (gapsOf a) = 0) →
        !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0 := by
  have hlen_all : ∀ t < nodes.length, ∀ nd, nodes[t]? = some nd → ∀ r ∈ nd.eqs, r.length = d := by
    intro t ht nd hget
    have hck := hok t ht
    simp only [checkNode, hget, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
    exact hck.1
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx nd hget a hv hsat
    have hck := hok idx hidx
    simp only [checkNode, hget, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
    have hE : ∀ r ∈ nd.eqs, r.length = d ∧ dot r (gapsOf a) = 0 :=
      fun r hr => ⟨hck.1 r hr, hsat r hr⟩
    have hlen_lt : ∀ t < idx, ∀ nd', nodes[t]? = some nd' → ∀ r ∈ nd'.eqs, r.length = d :=
      fun t ht => hlen_all t (lt_trans ht hidx)
    have ih' : ∀ t < idx, ∀ nd', nodes[t]? = some nd' →
        ∀ a', Valid d L T allowGen a' → (∀ r ∈ nd'.eqs, dot r (gapsOf a') = 0) →
          !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a') = 0 :=
      fun t ht => ih t ht (lt_trans ht hidx)
    cases hact : nd.act with
    | farkas ws =>
      rw [hact] at hck
      have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false
        (by rw [linComb_length d ws nd.eqs (fun r hr => (hE r hr).1), gapsOf_length])
        (gapsOf_pos a hv.1) hck.2
      simp only [Bool.false_eq_true, ite_false] at hpos
      have h0 := dot_linComb d ws nd.eqs (gapsOf a) hE
      omega
    | chain P ws =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hck
      have hinc := checkChainSteps_inc a hv.1 hv.2.1 nd.eqs hE P ws hck.2.1.2 hck.2.2
      have hcard := distinct_sums_card_le a hv.1 P hck.2.1.1 hck.2.1.2 (strictIncNat_nodup hinc)
      have hb := hv.2.2.2.2.1
      omega
    | ray u Ds W_eq W_sums =>
      rw [hact] at hck
      exact False.elim (checkRay_false a hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
        nd.eqs hE u Ds W_eq W_sums hck.2)
    | coll P steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true] at hck
      obtain ⟨r, hr, hdot⟩ := collision_nested a hv.1 hv.2.1 P hck.2.1 hv.2.2.2.2.1
      obtain ⟨s, hs_step⟩ := checkQuadSteps_sound d goalRows.isEmpty nodes idx nd.eqs (nestedQuads P) steps hck.2.2 r hr
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | genL i steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
      obtain ⟨hgl, _⟩ := hv.2.2.2.2.2 hck.2.1.1.1
      obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgl ⟨i, Nat.lt_succ_of_le hck.2.1.2⟩ hck.2.1.1.2
      dsimp only at hqi
      have hmem : (p.val, q.val) ∈ genLCands i := by
        unfold genLCands
        apply List.mem_flatMap.mpr
        refine ⟨p.val, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos hp]
        exact List.mem_map.mpr ⟨q.val, List.mem_filter.mpr ⟨List.mem_range.mpr hqi, by simp [hpq]⟩, rfl⟩
      obtain ⟨s, hs_step⟩ := checkGenLSteps_sound d goalRows.isEmpty nodes idx nd.eqs i (genLCands i) steps hck.2.2 _ hmem
      have hdot : dot (quadRow d 0 i p.val q.val) (gapsOf a) = 0 := by
        rw [dot_quadRow a hv.2.1 0 i p.val q.val (Nat.zero_le d) hck.2.1.2 (by omega) (by omega)]
        have h0_eq : (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 := Fin.ext rfl
        have hp_eq : (⟨p.val, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
        have hq_eq : (⟨q.val, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
        rw [h0_eq, hp_eq, hq_eq]
        omega
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d 0 i p.val q.val) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | genR i steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
      obtain ⟨_, hgr⟩ := hv.2.2.2.2.2 hck.2.1.1
      obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgr ⟨i, by omega⟩ (by dsimp; omega)
      dsimp only at hp
      have hmem : (p.val, q.val) ∈ genRCands d i := by
        unfold genRCands
        apply List.mem_flatMap.mpr
        refine ⟨p.val, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos hp]
        exact List.mem_map.mpr ⟨q.val, List.mem_filter.mpr ⟨List.mem_range.mpr hqi, by simp [hpq]⟩, rfl⟩
      obtain ⟨s, hs_step⟩ := checkGenRSteps_sound d goalRows.isEmpty nodes idx nd.eqs i (genRCands d i) steps hck.2.2 _ hmem
      have hdot : dot (quadRow d i d p.val q.val) (gapsOf a) = 0 := by
        rw [dot_quadRow a hv.2.1 i d p.val q.val (by omega) (le_refl d) (by omega) (by omega)]
        have hp_eq : (⟨p.val, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
        have hq_eq : (⟨q.val, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
        have hd_eq : (⟨d, Nat.lt_succ_of_le (le_refl d)⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
        rw [hp_eq, hq_eq, hd_eq]
        omega
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d i d p.val q.val) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | goal Ds M =>
      rw [hact] at hck
      simp only [Bool.and_eq_true] at hck
      exact ⟨by simpa using hck.2.1, checkImplies_sound d (gapsOf a) nd.eqs hE goalRows Ds M hck.2.2⟩



-- The two coordinates of each pair are single decimal digits (e.g. 37
-- stands for (3,7)). The checker tests their bounds and distinctness.
def pairList (codes : List ℕ) : List (ℕ × ℕ) :=
  codes.map fun n => (n / 10, n % 10)

-- All implications here except the explicit non-unit case have scale 1.
-- Trailing zero coefficients may be dropped by the equations for linComb.
def jumpTo (child : ℕ) (w : List (List ℤ)) : Step :=
  .jump child (List.replicate w.length 1) w

def flipTo (child : ℕ) (w : List (List ℤ)) : Step :=
  .jumpRefl child (List.replicate w.length 1) w

-- Preserve the n old equations in order, then append the new equation.
def growTo (child n : ℕ) : Step :=
  jumpTo child (((List.range n).map fun i => List.replicate (i + 1) 0 ++ [1]) ++ [[1]])

-- Coefficient vectors shared by the two certificates.
def w0 : List ℤ := [0,1]
def w1 : List ℤ := [0,0,1]
def w2 : List ℤ := [0,0,0,1]
def w3 : List ℤ := [0,0,0,0,1]
def w4 : List ℤ := [1]
def w5 : List ℤ := [0,0,0,0,0,1]
def w6 : List ℤ := [-1,0,1,0,0,0,0]
def w7 : List ℤ := [0,0,0,0,0,0,1,0,-1]
def w8 : List ℤ := [0,-1,0,1,0,0,0]
def w9 : List ℤ := [0,0,0,0,0,0,1]
def w10 : List ℤ := [0,0,-1,0,1,0,0]
def w11 : List ℤ := [0,-1,0,0,1,0,0]
def w12 : List ℤ := [0,0,0,0,-1,0,1]
def w13 : List ℤ := [0,0,-1,0,0,1,0]
def w14 : List ℤ := [0,0,0,-1,0,1,0]
def w15 : List ℤ := [0,0,0,0,0,0,0,1]
def w16 : List ℤ := [-1,0,0,1,0,0,0]
def w17 : List ℤ := [1,1,1,1,1,1]
def w18 : List ℤ := [0,0,0,-1,0,0,1]
def w19 : List ℤ := [0,0,0,0,0,1,0,0,-1]
def w20 : List ℤ := [1,1,1,-1]
def w21 : List ℤ := [1,0,0,0,0,0,0,0,-1]
def w22 : List ℤ := [0,0,1,0,0,0,0,0,-1]
def w23 : List ℤ := [0,0,0,1,0,0,0,0,-1]
def w24 : List ℤ := [1,1]
def w25 : List ℤ := [0,0,0,0,0,1,0,-1,-1]
def w26 : List ℤ := [0,0,0,0,1,0,0,0,-1]
def w27 : List ℤ := [-1,0,0,0,0,0,0,0]
def w28 : List ℤ := [0,-1]
def w29 : List ℤ := [1,1,1,1,1,1,1,1]
def w30 : List ℤ := [1,0,0,0,1]
def w31 : List ℤ := [-1,0,0,0,1]
def w32 : List ℤ := [-1,0,1,0,0,0,0,0]
def w33 : List ℤ := [-1,0,0,0,0,0,1,0]
def w34 : List ℤ := [0,0,0,-1,-1,0,1]
def w35 : List ℤ := [1,-1,-1,1]
def w36 : List ℤ := [-1,0,0,1,0,0,0,0]
def w37 : List ℤ := [-1,0,0,0,0,-1]
def w38 : List ℤ := [1,0,0,0,-1]
def w39 : List ℤ := [-1,0,0,0,-1]
def w40 : List ℤ := [0,0,0,1,1]
def w41 : List ℤ := [0,1,0,0,0,0,0,0,-1]
def w42 : List ℤ := [0,-1,0,1]
def w43 : List ℤ := [-1,0,1]
def w44 : List ℤ := [1,1,0,-1]
def w45 : List ℤ := [1,1,1,0,-1]
def w46 : List ℤ := [-1,0,0,0,-1,0,1]
def w47 : List ℤ := [-1,0,0,0,0,1]
def w48 : List ℤ := [1,0,1,0,0,-1]
def w49 : List ℤ := [1,0,-1,1]
def w50 : List ℤ := [-1,0,1,1,0,0,0]
def w51 : List ℤ := [1,1,0,0,0,-1]
def w52 : List ℤ := [1,1,0,0,-1]
def w53 : List ℤ := [1,0,1]
def w54 : List ℤ := [-1,0,0,1]
def w55 : List ℤ := [1,0,0,-1,0,0,0,0,0]
def w56 : List ℤ := [0,0,1,-1,0,0,0,0,0]
def w57 : List ℤ := [-1,0,0,0,1,0,0,0]
def w58 : List ℤ := [0,-1,0,0,1]
def w59 : List ℤ := [-1,1,1,1]
def w60 : List ℤ := [1,0,0,-1]
def w61 : List ℤ := [-1,1,1,0,1]
def w62 : List ℤ := [1,0,1,-1]
def w63 : List ℤ := [1,0,0,1,0,-1]
def w64 : List ℤ := [0,-1,0,0,0,1]
def w65 : List ℤ := [0,0,0,0,1,0,0,-1,-1]
def w66 : List ℤ := [-1,0,0,0,0,1,0,0]
def w67 : List ℤ := [1,0,-1]
def w68 : List ℤ := [0,0,0,-1,0,1,1]
def w69 : List ℤ := [1,0,1,0,-1]
def w70 : List ℤ := [0,0,0,0,0,0,0,1,-1]
def w71 : List ℤ := [0,0,-1,-1,0,1,0]
def w72 : List ℤ := [1,0,0,-1,-1]
def w73 : List ℤ := [1,1,1]
def w74 : List ℤ := [-1,0,0,0,0,0,0,1]
def w75 : List ℤ := [0,-1,0,0,0,0,1]
def w76 : List ℤ := [-1,0,-1,0,1]
def w77 : List ℤ := [0,1,-1,1]
def w78 : List ℤ := [-1,0,-1,0,0,1]
def w79 : List ℤ := [-1,1,0,0,0,0,0,0]
def w80 : List ℤ := [-1,0,-1,0,0,0,1]
def w81 : List ℤ := [0,1,0,1]
def w82 : List ℤ := [0,1,0,0,1]
def w83 : List ℤ := [-1,0,0,1,1]
def w84 : List ℤ := [0,0,0,0,-1]
def w85 : List ℤ := [-1,0,0,0,0,-1,0,1]
def w86 : List ℤ := [1,1,0,0,0,0,-1]
def w87 : List ℤ := [0,1,0,0,0,1]
def w88 : List ℤ := [0,0,0,0,1,0,0,-1,-2]
def w89 : List ℤ := [1,0,0,1]
def w90 : List ℤ := [1,0,0,0,1,1]
def w91 : List ℤ := [-1,0,0,-1,0,1]
def w92 : List ℤ := [1,-1]
def w93 : List ℤ := [0,0,-1]
def w94 : List ℤ := [0,0,0,-1]
def w95 : List ℤ := [-1,0,1,1]
def w96 : List ℤ := [0,1,0,0,1,1]
def w97 : List ℤ := [-1,-1,0,0,0,1]
def w98 : List ℤ := [1,0,1,1]
def w99 : List ℤ := [0,0,0,0,1,1]
def w100 : List ℤ := [1,1,1,-1,1]
def w101 : List ℤ := [0,1,1,1]
def w102 : List ℤ := [0,1,-1,0,1]
def w103 : List ℤ := [-1,0,0,-1]
def w104 : List ℤ := [0,1,0,0,0,0,0,0,-2]
def w105 : List ℤ := [1,0,0,0,0,1]
def w106 : List ℤ := [1,0,0,0,0,-1]
def w107 : List ℤ := [-1,-1,-1,0,1,1]
def w108 : List ℤ := [0,0,0,1,1,1]
def w109 : List ℤ := [0,1,1,-1,1]
def w110 : List ℤ := [0,-1,1,0,0,1]
def w111 : List ℤ := [-1,-1,0,1,1]
def w112 : List ℤ := [1,0,0,0,0,0,0,-1,-1]
def w113 : List ℤ := [0,0,1,0,0,0,0,-1,-1]
def w114 : List ℤ := [0,0,0,1,0,0,0,-1,-1]
def w115 : List ℤ := [0,0,0,0,0,1,0,0,-2]
def w116 : List ℤ := [0,-1,0,0,0,0,0,1]
def w117 : List ℤ := [0,0,1,0,1]
def w118 : List ℤ := [-1,0,1,0,1]
def w119 : List ℤ := [1,1,0,1]
def w120 : List ℤ := [-1,0,-1,0,1,1]
def w121 : List ℤ := [0,-1,0,1,1,0,0]
def w122 : List ℤ := [0,1,0,0,0,0,0,-1,-1]
def w123 : List ℤ := [0,1,0,0,0,0,0,-1,0]
def w124 : List ℤ := [-1,0,0,0,-1,0,0,1]
def w125 : List ℤ := [-2,1,0,0,0,0,0,0]
def w126 : List ℤ := [-1,0,0,0,0,0,-1]
def w127 : List ℤ := [0,-1,-1,0,1,1,0]
def w128 : List ℤ := [0,0,-1,-1,0,0,1]
def w129 : List ℤ := [-1,1,1,0,0,1]
def w130 : List ℤ := [0,0,-1,1,0,1]
def w131 : List ℤ := [0,0,-1,0,0,1]
def w132 : List ℤ := [-1,0,0,0,1,1]
def w133 : List ℤ := [1,1,-1,0,1]
def w134 : List ℤ := [1,-1,0,1]
def w135 : List ℤ := [0,-1,1,1]
def w136 : List ℤ := [-1,0,0,-1,0,0,0,1]
def w137 : List ℤ := [0,0,0,0,1,0,0,-1,0]
def w138 : List ℤ := [1,-1,-1,1,1]
def w139 : List ℤ := [1,-1,0,0,1]
def w140 : List ℤ := [0,-1,-1,0,1,0,0]
def w141 : List ℤ := [-1,1,-1,0,1]
def w142 : List ℤ := [0,0,-1,0,1,1,0]
def w143 : List ℤ := [-1,0,1,0,0,1]
def w144 : List ℤ := [0,1,-1,1,1]
def w145 : List ℤ := [-1,-1,0,1,0,0,0]
def w146 : List ℤ := [1,0,0,1,-1]
def w147 : List ℤ := [0,0,0,0,1,0,0,0,-2]
def w148 : List ℤ := [1,0,0,1,0,0,-1]
def w149 : List ℤ := [1,0,0,0,1,0,-1]
def w150 : List ℤ := [0,0,0,0,0,0,0,1,-2]
def w151 : List ℤ := [1,0,0,0,0,1,1]
def w152 : List ℤ := [0,-1,-1,0,0,1,0]
def w153 : List ℤ := [0,1,1,0,0,1]
def w154 : List ℤ := [1,0,1,-1,1]
def w155 : List ℤ := [1,0,0,0,-1,-1]
def w156 : List ℤ := [-1,0,0,-1,1]
def w157 : List ℤ := [1,1,0,-1,-1]
def w158 : List ℤ := [1,1,1,-1,-1]
def w159 : List ℤ := [-1,-1,0,1,0,1]
def w160 : List ℤ := [1,0,-1,1,-1]
def w161 : List ℤ := [1,-1,0,-1,1]
def w162 : List ℤ := [0,-1,0,0,1,1,0]
def w163 : List ℤ := [0,0,0,0,1,0,0,0,-3]
def w164 : List ℤ := [-2,0,0,0,0,1,0,0]
def w165 : List ℤ := [1,0,0,0,1,0,0,-1]
def w166 : List ℤ := [0,1,0,0,0,0,0,0,-3]
def w167 : List ℤ := [0,0,0,1,0,0,0,0,-2]
def w168 : List ℤ := [2,0,0,0,0,0,0,0,-1]
def w169 : List ℤ := [0,0,2,0,0,0,0,0,-1]
def w170 : List ℤ := [0,0,0,2,0,0,0,0,-1]
def w171 : List ℤ := [1,0,-1,0,0,0,0,0,0]
def w172 : List ℤ := [1,1,0,0,0,1]
def w173 : List ℤ := [0,0,-1,-1,0,1,1]
def w174 : List ℤ := [1,-1,0,0,0,1]
def w175 : List ℤ := [1,0,1,-1,0,-1]
def w176 : List ℤ := [1,1,1,-1,0,-1]
def w177 : List ℤ := [-1,0,0,1,0,1]
def w178 : List ℤ := [0,-1,0,1,1]
def w179 : List ℤ := [-1,-1,-1,1,1,1]
def w180 : List ℤ := [-1,-1,1,0,1]
def w181 : List ℤ := [-1,-1,0,1,1,1]
def w182 : List ℤ := [-1,0,-1,1,1]
def w183 : List ℤ := [1,0,1,-1,-1]
def w184 : List ℤ := [1,1,0,0,-1,-1]
def w185 : List ℤ := [0,0,-1,0,0,1,1]
def w186 : List ℤ := [-1,0,1,0,-1]
def w187 : List ℤ := [-1,0,-1,0,0,1,1]
def w188 : List ℤ := [-1,0,0,-1,0,0,1]
def w189 : List ℤ := [0,0,0,0,0,0,0,2,-1]
def w190 : List ℤ := [1,-1,0,0,0,-1]
def w191 : List ℤ := [-1,0,0,0,-1,1]
def w192 : List ℤ := [-1,1,0,-1,0,1]
def w193 : List ℤ := [0,1,0,-1,0,1]
def w194 : List ℤ := [-1,0,1,1,1,0,0]
def w195 : List ℤ := [1,0,0,0,1,-1]
def w196 : List ℤ := [0,-1,1,0,-1,1]
def w197 : List ℤ := [0,0,0,1,-1,1]
def w198 : List ℤ := [-1,-1,0,0,1,1]
def w199 : List ℤ := [1,0,0,0,0,0,0,-1,-2]
def w200 : List ℤ := [0,0,1,0,0,0,0,-1,-2]
def w201 : List ℤ := [0,0,0,1,0,0,0,-1,-2]
def w202 : List ℤ := [1,0,0,0,0,0,0,-1,0]
def w203 : List ℤ := [0,0,1,0,0,0,0,-1,0]
def w204 : List ℤ := [0,0,0,1,0,0,0,-1,0]
def w205 : List ℤ := [-2,0,0,0,1,0,0,0]
def w206 : List ℤ := [1,1,1,0,0,-1,-1]
def w207 : List ℤ := [-1,0,0,0,0,0,1]
def w208 : List ℤ := [-2,0,0,0,0,0,0,1]
def w209 : List ℤ := [1,0,0,0,0,1,0,-1]
def w210 : List ℤ := [-3,1,0,0,0,0,0,0]
def w211 : List ℤ := [-1,-1,-1,0,0,1]
def w212 : List ℤ := [1,0,1,1,0,-1]
def w213 : List ℤ := [1,0,0,0,0,0,0,0,-2]
def w214 : List ℤ := [0,0,1,0,0,0,0,0,-2]
def w215 : List ℤ := [-1,-1,0,0,0,0,0,1]
def w216 : List ℤ := [1,1,0,0,0,0,0,-1]
def w217 : List ℤ := [0,0,0,0,2,0,0,0,-1]
def w218 : List ℤ := [1,0,1,0,0,0,1]
def w219 : List ℤ := [1,0,0,0,0,0,1]
def w220 : List ℤ := [0,0,-1,-1,-1,0,1]
def w221 : List ℤ := [0,1,0,0,0,0,0,-1,-2]
def w222 : List ℤ := [-3,0,0,0,1,0,0,0]
def w223 : List ℤ := [-1,0,0,0,-1,0,1,1]
def w224 : List ℤ := [0,0,0,0,0,0,0,1,-3]
def w225 : List ℤ := [-3,0,0,0,0,0,0,1]
def w226 : List ℤ := [-1,2,0,0,0,0,0,0]
def w227 : List ℤ := [-2,0,2,0,0,0,0,0]
def w228 : List ℤ := [-2,0,0,2,0,0,0,0]
def w229 : List ℤ := [-1,0,0,0,0,0,2,0]
def w230 : List ℤ := [-1,0,-1,0,0,0,0,1]
def w231 : List ℤ := [-1,0,-1,-1,0,0,1,1]
def w232 : List ℤ := [1,0,1,0,0,0,0,-1]
def w233 : List ℤ := [1,0,0,1,0,0,0,-1]
def w234 : List ℤ := [-1,-1,-1,-1,1,1]
def w235 : List ℤ := [1,2,3,13,14,23,24,25,34,35,36,37,45,46,47,57,67]
def w236 : List ℤ := [1,2,3,4,5,6,7,8,9,17,18,19,27,28,29,37,38,39,47,48,49,57,58]
def w237 : List ℤ := [1,2,4,3,13,15,14,24,26,25,35,36,46,47,56,57,67]
def w238 : List ℤ := [1,2,3,12,13,14,24,25,34,35,37,36,46,47,56,57,67]
def w239 : List ℤ := [1,2,3,13,14,16,23,15,26,27,25,36,37,47,56,57,67]
def w240 : List ℤ := [1,2,3,13,14,16,17,23,15,26,25,36,27,47,37,57,67]
def w241 : List ℤ := [1,2,4,3,13,14,23,24,26,25,35,36,37,46,47,57,67]
def w242 : List ℤ := [1,2,3,13,14,23,24,25,34,35,37,36,46,47,56,57,67]
def w243 : List ℤ := [1,2,3,4,14,15,25,6,16,26,7,17,18,28,9,19,29,39,49,59,69,79,89]

private noncomputable def cert_nodes : List Node := [
  ⟨[w199,w221,w200,w201,w88,w25,w7], .chain (pairList [1,2,3,4,5,6,7,8,9,17,18,19,27,28,29,37,38,39,47,48,49,57,58]) [[],[],[],[],[],[],[],[],[-1],[],[],w28,[],[],w93,[],[],w94,[],[],w84,[]]⟩,
  ⟨[w112,w122,w113,w114,w88,w25,w7], .chain (pairList [1,2,3,4,14,5,24,6,34,8,9,18,19,28,29,38,39,48,49,57,58,59,68]) [[],[],[],[],w38,[-1,-1,0,0,1],w184,w107,[1,1,1,0,-1,-1],[],[-1],[],w28,[],w93,[],w94,[],w84,[],[],[0,0,0,0,0,-1]]⟩,
  ⟨[w21,w41,w22,w23,w163,w115,w7,w70], .ray [1,1,1,1,3,2,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w222,w164,w33,w74,w27] []⟩,
  ⟨[w202,w123,w203,w204,w88,w25,w7], .genR 3 [.farkas w30,.farkas w30,.farkas w30,jumpTo 2 [[-1,1,0,0,-1],w186,[-1,0,0,1,-1],[-1],w191,w46,w15,w39],.farkas w85,.farkas w37,.farkas w37,.farkas w37,.farkas [-2,0,0,0,0,-1],.farkas [-2,0,0,0,0,-1]]⟩,
  ⟨[w55,[0,1,0,-1,0,0,0,0,0],w56,w88,w25,w7], .coll (pairList [1,2,12,13,23,24,15,25,35,26,36,37,38,47,48,56,57,58,67,68,78,79,89]) [.farkas w69,jumpTo 0 [w141,w31,w182,w76,w3,w5,w9],jumpTo 1 [w192,[-1,0,1,-1,0,1],w47,w91,w3,w5,w9],.farkas w46,jumpTo 3 [[-1,1],w43,w54,[-1],w3,w5,w9],.farkas w46,.farkas w39,.farkas w39,.farkas w46,.farkas w46,.farkas w39,.farkas w39,.farkas w37]⟩,
  ⟨[w112,w113,w114,w88,w25,w7], .chain (pairList [1,2,3,4,14,5,6,7,8,26,27,28,29,38,39,48,49,57,58,59,68,69,79]) [[],[],[],[],w60,[],[],[],w47,[],[],[],w28,[],w93,[],w94,[],[],w84,[],[]]⟩,
  ⟨[w21,w22,w23,w163,w115,w7,w70], .coll (pairList [1,2,12,13,14,23,24,34,25,35,45,36,46,47,48,56,57,58,67,68,78,79,89]) [jumpTo 2 [w0,w54,w1,w2,w3,w5,w9,w15],.farkas w69,.farkas w63,.farkas w46,.farkas w223,.farkas w124,.farkas w124,.farkas w85]⟩,
  ⟨[w202,w203,w204,w88,w25,w7], .genR 3 [.farkas w89,.farkas w89,.farkas w89,jumpTo 6 [[-1,1,0,-1],[-1,0,1,-1],[-1],w156,w91,w9,w103],.farkas w46,.farkas w39,.farkas w39,.farkas w39,.farkas w39,.farkas [-2,0,0,0,-1]]⟩,
  ⟨[w55,w56,w88,w25,w7], .coll (pairList [1,2,12,13,14,23,24,25,35,26,36,37,38,47,48,56,57,58,67,68,78,79,89]) [jumpTo 4 [w0,[-1],w1,w2,w3,w5],jumpTo 5 [w141,w31,w76,w2,w3,w5],.farkas w91,jumpTo 7 [[-1,1],w43,[-1],w2,w3,w5],.farkas w91,.farkas w103,.farkas w103,.farkas w91,.farkas w91,.farkas w103,.farkas w103,.farkas w39]⟩,
  ⟨[w112,w41,w113,w114,w65,w25,w7], .chain (pairList [1,2,3,4,23,5,24,6,7,8,9,27,19,29,38,39,48,49,58,59,68,69,79]) [[],[],[],w54,w157,w31,w184,[],[],[],[-1],w0,[],w93,[],w94,[],w84,[],[0,0,0,0,0,-1],[],[]]⟩,
  ⟨[w112,w113,w114,w65,w25,w7], .coll (pairList [1,2,12,13,14,15,7,16,17,35,27,45,37,46,47,56,57,58,67,68,78,79,89]) [.farkas w51,.farkas w51,.farkas w184,.farkas w51,.farkas [-1,-1,0,0,0,0,1],.farkas [-1,-1,-1,0,0,1,1],.farkas [-1,-1,-1,-1,0,1,1],.farkas w80,.farkas w46,.farkas w78,.farkas [-1,0,-1,-1,0,1],jumpTo 9 [w0,w187,w1,w2,w3,w5,w9],.farkas [-1,0,-1,-1,0,1,1],.farkas w80,.farkas w46,.farkas w48,.farkas [-1,0,-1,-1,0,1,1],.farkas [-1,0,-1,-1,0,0,1],.farkas w46,.farkas w63,.farkas w188,.farkas [-1,0,0,-1,-1,0,1],.farkas w46,.farkas w37]⟩,
  ⟨[w112,w122,w113,w114,w65,w25,w7], .chain (pairList [1,2,3,4,5,6,7,8,9,18,19,28,29,38,39,48,49,58,59,68,69,79,89]) [[],[],[],[],[],[],[],[],[-1],[],w28,[],w93,[],w94,[],w84,[],[0,0,0,0,0,-1],[],[],[]]⟩,
  ⟨[w21,w104,w22,w23,w147,w115,w7,w70], .ray [1,2,1,1,2,2,1,1,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w205,w164,w33,w74,w27] []⟩,
  ⟨[w21,w122,w22,w23,w65,w25,w7], .genL 6 [.farkas w86,.farkas w86,.farkas [1,1,0,0,0,-1,-1],.farkas w86,.farkas w206,.farkas w206,.farkas w80,jumpTo 12 [w0,[1,1,2,1,0,-1,-1],w2,w3,[1,1,1,1,0,0,-1],[1,1,1,1,0,-1],w15,[1,1,1,1,0,-1,-1]],.farkas w80,.farkas w80]⟩,
  ⟨[w202,w122,w203,w204,w65,w25,w7], .genL 6 [.farkas w86,.farkas w86,.farkas [1,1,0,0,0,-1,-1],.farkas w86,.farkas w206,.farkas w206,.farkas w80,jumpTo 12 [[-1,0,-1,-1,0,1,1],[-1,-1,0,-1,0,1,1],[-1,-1,-1,0,0,1,1],[-1,-1,-1,-1,1,1,1],[-1,-1,-1,-1,0,2,1],[-1,-1,-1,-1,0,1,2],w15,[-1,-1,-1,-1,0,1,1]],.farkas w80,.farkas w80]⟩,
  ⟨[w55,w122,w56,w65,w25,w7], .coll (pairList [1,2,12,13,14,23,24,25,17,26,27,36,37,38,47,56,57,58,67,68,78,79,89]) [jumpTo 11 [w73,w1,w98,w53,w3,w5,w9],.farkas w69,.farkas [1,0,1,0,-1,-1],.farkas w48,.farkas w80,.farkas w80,.farkas w46,jumpTo 13 [[-1,1,0,-1,0,0,1],w1,w207,w188,w3,w5,w9],.farkas w46,.farkas w46,jumpTo 14 [[-1,1],w1,w54,[-1],w3,w5,w9],.farkas w46,.farkas w39,.farkas w39,.farkas w46,.farkas w37]⟩,
  ⟨[w21,w41,w22,w23,w147,w115,w7,w70], .ray [1,1,1,1,2,2,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w205,w164,w33,w74,w27] []⟩,
  ⟨[w21,w123,w22,w23,w65,w25,w7], .coll (pairList [1,2,12,13,14,23,24,34,25,35,26,45,36,46,47,56,57,58,67,68,78,79,89]) [jumpTo 16 [w0,w31,w2,w3,w120,[-1,0,-1,0,1,0,1],w15,w76],.farkas w63,.farkas [1,0,0,1,0,-1,-1],.farkas w148,jumpTo 16 [w0,[1,0,1,1,1,0,-1],w2,w3,[1,0,0,1,1,1,-1],[1,0,0,1,1],w15,[1,0,0,1,1,0,-1]],.farkas w149,.farkas w85,.farkas w126]⟩,
  ⟨[w55,[0,1,0,1,0,0,0,-1,-1],w56,w65,w25,w7], .genR 3 [.farkas w53,.farkas w53,.farkas w53,jumpTo 17 [[-1,1],w53,w54,[-1],w3,w5,w9],jumpTo 17 [[-1,1,0,0,-1,0,1],[1,0,1,0,1,0,-1],[-1,0,0,1,-1,0,1],w46,w3,w5,w9],.farkas w39,.farkas w39,.farkas w39,.farkas w39,.farkas w39]⟩,
  ⟨[w55,[0,1,0,2,0,0,0,-1,-1],w56,w65,w25,w7], .chain (pairList [1,2,3,4,23,24,5,15,25,6,16,26,8,18,28,38,48,49,58,59,68,69,79]) [[],[],[],[-1],[],w44,[],[],w52,[],[],w51,[],[],[],[],[],w94,[],w84,[],[]]⟩,
  ⟨[w55,w56,w65,w25,w7], .genL 5 [.farkas w24,.farkas w44,jumpTo 10 [w54,[-1,-1,1,1],[-1,-1,0,1],w2,w3,w5],jumpTo 15 [w0,[-1,-1,0,1],w1,w2,w3,w5],jumpTo 18 [w0,[-1,-1,0,1],w1,w2,w3,w5],jumpTo 19 [w0,[-1,-1,-1,1],w1,w2,w3,w5]]⟩,
  ⟨[w21,w41,w22,w23,w26,w115,w7,w70], .ray [1,1,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w164,w33,w74,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,[0,0,0,0,0,1,0,0,-3],w7,w150], .ray [1,1,1,1,1,3,1,2,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,[-3,0,0,0,0,1,0,0],w33,w208,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,[0,0,0,0,0,1,0,0,-4],w7,w224], .ray [1,1,1,1,1,4,1,3,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,[-4,0,0,0,0,1,0,0],w33,w225,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w25,w7], .genL 6 [.farkas w86,.farkas w86,.farkas w86,.farkas w86,.farkas [1,1,1,0,-1,0,-1],.farkas w206,jumpTo 21 [w0,w1,w2,w3,w5,w73,w15,[1,1,1,0,0,0,-1]],jumpTo 21 [w0,w1,w2,w3,w5,[1,1,1,1,0,-1],w15,[1,1,1,1,0,-1,-1]],jumpTo 22 [w0,w1,w2,w3,w5,[1,1,1,1],w15,[1,1,1,1,0,0,-1]],jumpTo 23 [w0,w1,w2,w3,w5,[1,1,1,1,1],w15,[1,1,1,1,1,0,-1]]]⟩,
  ⟨[w21,w104,w22,w23,w26,w115,w7,w70], .ray [1,2,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,w164,w33,w74,w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,[0,0,0,0,0,1,0,0,-3],w7,w150], .ray [1,2,1,1,1,3,1,2,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,[-3,0,0,0,0,1,0,0],w33,w208,w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,w25,w7], .coll (pairList [1,2,12,13,14,23,24,34,35,26,45,36,46,38,56,48,57,58,67,68,78,79,89]) [.farkas w76,.farkas w148,.farkas w148,jumpTo 25 [w0,w1,w2,w3,w5,[1,0,0,1,1],w15,[1,0,0,1,1,0,-1]],.farkas w149,.farkas w149,.farkas w165,jumpTo 25 [w0,w1,w2,w3,w5,[1,0,0,0,1,1,1,-1],w15,[1,0,0,0,1,1,0,-1]],jumpTo 26 [w0,w1,w2,w3,w5,[1,0,0,0,1,1,1],w15,w90],.farkas w126,.farkas w209,jumpTo 25 [w0,w1,w2,w3,w5,w151,w15,w105],.farkas w126,.farkas w126]⟩,
  ⟨[w21,w166,w22,w23,w26,w115,w7,w70], .ray [1,3,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [w210,w32,w36,w57,w164,w33,w74,w27] []⟩,
  ⟨[w21,w22,w23,w26,w115,w7,w70], .genL 6 [.farkas [2,2,0,0,0,-1],.farkas [2,2,0,0,0,-1],.farkas w51,.farkas w51,jumpTo 28 [w0,w181,w1,w2,w3,w5,w9,w15],jumpTo 25 [w0,w198,w1,w2,w3,w5,w9,w15],jumpTo 21 [w0,w97,w1,w2,w3,w5,w9,w15],jumpTo 21 [w0,w107,w1,w2,w3,w5,w9,w15],.farkas w211,.farkas [-1,0,-1,-1,0,1]]⟩,
  ⟨[w21,w22,w23,w26,w25,w7], .coll (pairList [1,2,12,13,14,23,15,24,34,35,26,45,36,46,56,48,57,58,67,68,78,79,89]) [jumpTo 24 [w0,w54,w1,w2,w3,w5,w9],jumpTo 27 [w0,w83,w1,w2,w3,w5,w9],jumpTo 24 [w0,w31,w1,w2,w3,w5,w9],.farkas w76,.farkas w48,.farkas w48,jumpTo 29 [w0,w1,w2,w3,w98,w9,w212],.farkas w63,.farkas w149,jumpTo 29 [w0,w1,w2,w3,w90,w9,w30],.farkas w37,.farkas w37]⟩,
  ⟨[w213,w41,w214,w167,w26,[0,0,0,0,0,1,0,0,-3],w7,w150], .ray [2,1,2,2,1,3,1,2,1] [1,1,1,1,1,1,1,1] [w226,w227,w228,[-1,0,0,0,2,0,0,0],[-3,0,0,0,0,2,0,0],w229,[-2,0,0,0,0,0,0,2],w27] (pairList [1,2,3,4,5,14,15,6,7,16,8,9,18,19,29,38,39,48,49,59,68,69,79])⟩,
  ⟨[w168,w41,w169,w170,w26,[0,0,0,0,0,2,0,0,-3],w7,w189], .ray [1,2,1,1,2,3,2,1,2] [1,2,2,1,2,1,2,1] [w79,w32,w36,w57,[-3,0,0,0,0,1,0,0],w33,w74,w27] (pairList [1,2,3,4,14,5,15,34,6,16,7,8,18,9,19,38,29,39,49,59,68,69,79])⟩,
  ⟨[w202,w41,w203,w204,w26,w25,w7], .genL 7 [.farkas w86,.farkas w86,.farkas w86,.farkas w86,jumpTo 21 [w74,w1,[-1,-1,0,1,0,0,0,1],[-1,-1,0,0,1,0,0,1],w5,[-1,-1,0,0,0,0,1,1],w15,w215],.farkas [1,1,1,0,0,0,-1],.farkas [1,1,1,0,0,0,-1],.farkas [1,1,1,0,0,0,-1],.farkas w230,jumpTo 31 [[-1,0,-1,-1,0,1,1,1],w1,[-1,-1,-1,0,0,1,1,1],[-1,-1,-1,-1,1,1,1,1],w5,[-1,-1,-1,-1,0,1,2,1],w15,[-1,-1,-1,-1,0,1,1,1]],jumpTo 21 [w231,w1,[-1,-1,-1,0,0,0,1,1],[-1,-1,-1,-1,1,0,1,1],w5,[-1,-1,-1,-1,0,0,2,1],w15,[-1,-1,-1,-1,0,0,1,1]],.farkas w230,jumpTo 32 [[-1,1,-1,-1,-1,0,1,1],w1,[-1,-1,-1,1,-1,0,1,1],[-1,-1,-1,-1,1,0,1,1],w5,[-1,-1,-1,-1,-1,0,3,1],w15,[-1,-1,-1,-1,-1,0,1,1]],.farkas w230,.farkas w85]⟩,
  ⟨[w213,w41,w214,w167,w26,w115,w7,w70], .ray [2,1,2,2,1,2,1,1,1] [1,1,1,1,1,1,1,1] [w226,w227,w228,[-1,0,0,0,2,0,0,0],[-2,0,0,0,0,2,0,0],w229,[-1,0,0,0,0,0,0,2],w27] []⟩,
  ⟨[w112,w41,w113,w114,w26,w25,w7], .coll (pairList [1,2,12,13,23,14,24,25,34,35,27,45,37,46,56,48,57,58,67,68,78,79,89]) [.farkas w69,.farkas w91,.farkas w148,.farkas w148,.farkas [-1,0,0,-1,-1,0,1,1],.farkas [-1,0,0,-1,-1,0,0,1],.farkas w136,.farkas w149,.farkas w124,.farkas w124,.farkas w209,jumpTo 34 [w172,w1,[1,0,0,1,0,1],w90,w5,w151,w15,w105],.farkas w126,.farkas w126]⟩,
  ⟨[w55,w41,w56,w26,w115,w7,w70], .coll (pairList [1,2,12,13,23,14,24,25,16,26,27,36,37,38,56,39,57,58,67,68,78,79,89]) [jumpTo 21 [w73,w1,w98,w53,w3,w5,w9,w15],.farkas [2,0,2,0,0,-1],.farkas w48,.farkas w48,jumpTo 21 [[-1,1,0,-1,0,0,1],w1,w207,w188,w3,w5,w9,w15],.farkas w46,.farkas w46,jumpTo 21 [[-1,1,0,0,-1,0,1,1],w1,[-1,0,0,1,-1,0,1,1],w223,w3,w5,w9,w15],.farkas w124,.farkas [-2,0,0,0,0,-1,0,2],jumpTo 34 [[-1,1,0,0,-1,0,1,1],w1,[-1,0,0,1,-1,0,1,1],w223,w3,w5,w9,w15],jumpTo 21 [[-1,1,0,0,-1,0,0,1],w1,[-1,0,0,1,-1,0,0,1],w124,w3,w5,w9,w15],.farkas w39,.farkas w85,.farkas [-2,0,0,0,0,-1],.farkas [-2,0,0,0,0,-1],.farkas w85]⟩,
  ⟨[w55,w41,w56,w26,w25,w7], .coll (pairList [1,2,12,13,23,14,24,25,16,35,26,36,37,46,56,48,57,58,67,68,78,79,89]) [jumpTo 24 [w73,w1,w98,w53,w3,w5,w9],.farkas w48,.farkas w48,.farkas w48,jumpTo 33 [[-1,1,-1,-1,0,1],w1,w78,[-1,0,-1,-1,0,1],w3,w5,w9],jumpTo 35 [w192,w1,w47,w91,w3,w5,w9],jumpTo 24 [[-1,1,0,0,0,0,1],w1,[-1,0,0,1,0,0,1],w207,w3,w5,w9],.farkas w46,.farkas w149,jumpTo 36 [w0,w1,w2,w3,w90,w9,w30],.farkas w37,.farkas w37]⟩,
  ⟨[w55,[0,1,0,1,0,0,0,0,-1],w56,w26,w25,w7], .chain (pairList [1,2,3,4,23,5,15,25,35,16,7,17,46,37,47,48,39,49,59,68,69,79,89]) [[],[],[],[-1],w44,[],[],[],[0,1,1,0,-1],w51,[],w64,[0,1,0,0,0,-1],[],[],w0,[],[],w84,[],[],[]]⟩,
  ⟨[w55,[0,1,0,2,0,0,0,0,-1],w56,w26,w25,w7], .chain (pairList [1,2,3,4,23,24,5,15,25,35,45,16,26,7,17,27,37,47,19,29,39,49,59]) [[],[],[],[-1],[],w44,[],[],[],[],[0,1,1,0,-1],[],w51,[],[],[],[],[0,1,1],[],[],[],[]]⟩,
  ⟨[w55,w56,w26,w25,w7], .genL 5 [.farkas w24,.farkas w24,jumpTo 30 [w54,[-1,-1,1,1],[-1,-1,0,1],w2,w3,w5],jumpTo 37 [w0,[-1,-1,0,1],w1,w2,w3,w5],jumpTo 38 [w0,[-1,-1,0,1],w1,w2,w3,w5],jumpTo 39 [w0,[-1,-1,-1,1],w1,w2,w3,w5]]⟩,
  ⟨[w55,w56,w25,w7], .genR 4 [jumpTo 8 [w0,w1,w31,w2,w3],jumpTo 20 [w0,w1,[-1],w2,w3],jumpTo 40 [w0,w1,[-1],w2,w3],.farkas w103,.farkas w103,.farkas w103]⟩,
  ⟨[w199,w200,w201,w88,w19,w7], .chain (pairList [1,2,3,4,5,6,7,8,25,26,27,28,29,37,38,39,47,48,49,57,67,59,69]) [[],[],[],[],[],[],[],w132,[],[],[],[],w28,[],[],w93,[],[],w94,[],w3,[]]⟩,
  ⟨[w112,w221,w113,w114,w65,w19,w7], .chain (pairList [1,2,3,4,5,6,15,8,9,18,19,35,28,45,38,39,48,49,67,59,69,79,89]) [[],[],[],[],[],w47,[1,0,0,0,0,0,-1],[],[-1],[],[0,-1,-1,0,0,1,1],[0,0,1,0,0,0,-1],w173,[0,0,0,1,0,0,-1],[],w94,[],w84,w5,[],[],[]]⟩,
  ⟨[w213,w41,w214,w167,w147,w19,w7,w70], .ray [2,1,2,2,2,1,1,1,1] [1,1,1,1,1,1,1,1] [w226,w227,w228,[-2,0,0,0,2,0,0,0],[-1,0,0,0,0,2,0,0],w229,[-1,0,0,0,0,0,0,2],w27] []⟩,
  ⟨[w112,w41,w113,w114,w65,w19,w7], .genL 7 [.farkas w44,.farkas w52,.farkas w51,jumpTo 44 [[-1,0,0,0,0,0,1,1],w1,[-1,-1,0,1,0,0,1,1],[-1,-1,0,0,1,0,1,1],[-1,-1,0,0,0,1,1,1],w9,w15,[-1,-1,0,0,0,0,1,1]],.farkas w215,.farkas [1,1,1,0,-1,-1],.farkas [1,1,1,0,0,-1,0,-1],.farkas [-1,-1,-1,0,0,0,1,1],.farkas w215,.farkas [-1,-1,-1,-1,0,1,1,1],.farkas [-1,-1,0,-1,0,0,1,1],.farkas w136,.farkas [-1,-1,0,-1,-1,0,1,1],.farkas w136,.farkas w136]⟩,
  ⟨[w112,w113,w114,w65,w19,w7], .genL 6 [.farkas w52,.farkas w157,.farkas w52,.farkas w97,jumpTo 43 [w0,w181,w1,w2,w3,w5,w9],jumpTo 45 [w0,w198,w1,w2,w3,w5,w9],.farkas w97,.farkas w107,.farkas w211,.farkas w78]⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,w70], .ray [1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,w74,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,w150], .ray [1,1,1,1,1,1,1,2,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,w208,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,w224], .ray [1,1,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,w225,w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-4]], .ray [1,1,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,[-4,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-5]], .ray [1,1,1,1,1,1,1,5,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,[-5,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-6]], .ray [1,1,1,1,1,1,1,6,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w57,w66,w33,[-6,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w41,w22,w23,w26,w19,w7], .genL 8 [.farkas w216,.farkas w216,.farkas w216,.farkas w216,.farkas w216,jumpTo 47 [w0,w1,w2,w3,w5,w9,w15,w24],.farkas [1,1,1,0,0,0,-1,-1],.farkas [1,1,1,0,0,0,-1,-1],.farkas [1,1,1,0,0,0,-1,-1],jumpTo 47 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,0,0,0,0,-1]],jumpTo 48 [w0,w1,w2,w3,w5,w9,w15,w73],.farkas [1,1,1,1,0,-1,-1,-1],jumpTo 47 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,0,0,-1,-1]],jumpTo 48 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,0,0,0,-1]],jumpTo 49 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1]],jumpTo 48 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,1,0,-1,-1]],jumpTo 49 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,1,0,0,-1]],jumpTo 50 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,1]],jumpTo 50 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,1,1,0,-1]],jumpTo 51 [w0,w1,w2,w3,w5,w9,w15,w17],jumpTo 52 [w0,w1,w2,w3,w5,w9,w15,[1,1,1,1,1,1,1]]]⟩,
  ⟨[w21,w104,w22,w23,w26,w19,w7,w150], .ray [1,2,1,1,1,1,1,2,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,w66,w33,w208,w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,w19,w7,w224], .ray [1,2,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,w66,w33,w225,w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-4]], .ray [1,2,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,w66,w33,[-4,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-5]], .ray [1,2,1,1,1,1,1,5,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w57,w66,w33,[-5,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w104,w22,w23,w26,w19,w7], .genR 1 [.farkas w232,.farkas w232,.farkas w232,.farkas w232,flipTo 48 [w28,[1,-1,1],w116,w75,w64,w58,w42,[0,-2,1]],.farkas [-1,0,-1],.farkas [1,0,1,1,0,0,-1,-1],.farkas [1,0,1,1,0,0,-1,-1],flipTo 48 [w28,[1,-1,1,1,0,0,0,-1],w116,w75,w64,w58,w42,[0,-2,1]],jumpTo 54 [w0,w1,w2,w3,w5,w9,w15,w98],.farkas [-2,0,-1],flipTo 48 [w28,[1,-1,1,1,1,0,-1,-1],w116,w75,w64,w58,w42,[0,-2,1]],jumpTo 54 [w0,w1,w2,w3,w5,w9,w15,[1,0,1,1,1,0,0,-1]],jumpTo 55 [w0,w1,w2,w3,w5,w9,w15,[1,0,1,1,1]],.farkas [-2,0,-1],jumpTo 55 [w0,w1,w2,w3,w5,w9,w15,[1,0,1,1,1,1,0,-1]],jumpTo 56 [w0,w1,w2,w3,w5,w9,w15,[1,0,1,1,1,1]],.farkas [-2,0,-1],jumpTo 57 [w0,w1,w2,w3,w5,w9,w15,[1,0,1,1,1,1,1]],.farkas [-2,0,-1],.farkas [-2,0,-1]]⟩,
  ⟨[w21,w166,w22,w23,w26,w19,w7,w224], .ray [1,3,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [w210,w32,w36,w57,w66,w33,w225,w27] []⟩,
  ⟨[w21,w166,w22,w23,w26,w19,w7,[0,0,0,0,0,0,0,1,-4]], .ray [1,3,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [w210,w32,w36,w57,w66,w33,[-4,0,0,0,0,0,0,1],w27] []⟩,
  ⟨[w21,w166,w22,w23,w26,w19,w7], .coll (pairList [1,2,12,13,14,15,23,24,34,35,45,28,46,38,56,48,57,58,67,68,78,79,89]) [.farkas w76,.farkas w120,.farkas w78,.farkas w78,.farkas w233,.farkas w233,.farkas [1,0,0,1,1,0,-1,-1],flipTo 49 [w28,[1,-1,0,1,1,0,0,-1],w116,w75,w64,w58,w42,[0,-3,1]],flipTo 55 [w28,[1,-2,0,1,1,1,0,-1],w116,w75,w64,w58,w42,[0,-3,1]],jumpTo 59 [w0,w1,w2,w3,w5,w9,w15,[1,0,0,1,1,1]],jumpTo 60 [w0,w1,w2,w3,w5,w9,w15,[1,0,0,1,1,1,1]],.farkas w165,.farkas w165,flipTo 49 [w28,[1,-1,0,0,1,1,0,-1],w116,w75,w64,w58,w42,[0,-3,1]],flipTo 55 [w28,[1,-2,0,0,1,1],w116,w75,w64,w58,w42,[0,-3,1]],jumpTo 59 [w0,w1,w2,w3,w5,w9,w15,[1,0,0,0,1,1,1]],.farkas w209,flipTo 49 [w28,w174,w116,w75,w64,w58,w42,[0,-3,1]],flipTo 55 [w28,[1,-2,0,0,0,1,1],w116,w75,w64,w58,w42,[0,-3,1]],flipTo 49 [w28,[1,-1,0,0,0,0,1],w116,w75,w64,w58,w42,[0,-3,1]]]⟩,
  ⟨[w21,w22,w23,w26,w19,w7], .coll (pairList [1,2,12,13,14,23,15,24,16,34,35,45,46,38,56,48,57,58,67,68,78,79,89]) [jumpTo 53 [w0,w54,w1,w2,w3,w5,w9],jumpTo 58 [w0,w83,w1,w2,w3,w5,w9],jumpTo 53 [w0,w31,w1,w2,w3,w5,w9],.farkas w76,jumpTo 61 [w0,[-1,0,0,1,1,1],w1,w2,w3,w5,w9],jumpTo 58 [w0,w132,w1,w2,w3,w5,w9],jumpTo 53 [w0,w120,w1,w2,w3,w5,w9],.farkas w78,.farkas w91,.farkas w63,.farkas w148,flipTo 53 [w28,[1,-1,0,1,1,0,-1],w75,w64,w58,w42,[0,-1,1]],flipTo 58 [w28,[1,-2,0,1,1],w75,w64,w58,w42,[0,-1,1]],flipTo 61 [w28,[1,-3,0,1,1,1],w75,w64,w58,w42,[0,-1,1]],.farkas w149,flipTo 53 [w28,w139,w75,w64,w58,w42,[0,-1,1]],flipTo 58 [w28,[1,-2,0,0,1,1],w75,w64,w58,w42,[0,-1,1]],flipTo 53 [w28,w174,w75,w64,w58,w42,[0,-1,1]]]⟩,
  ⟨[w213,w41,w214,w167,w147,w19,w7,w150], .ray [2,1,2,2,2,1,1,2,1] [1,1,1,1,1,1,1,1] [w226,w227,w228,[-2,0,0,0,2,0,0,0],[-1,0,0,0,0,2,0,0],w229,[-2,0,0,0,0,0,0,2],w27] []⟩,
  ⟨[w213,w214,w167,w147,w19,w7,w150], .coll (pairList [1,2,12,13,14,6,15,16,34,26,35,36,45,46,47,56,57,67,58,68,78,79,89]) [.farkas w44,.farkas w157,.farkas w52,.farkas w97,.farkas w107,.farkas [-2,0,-1,0,0,2],.farkas [-2,0,0,-1,0,2],.farkas w76,jumpTo 63 [w0,w120,w1,w2,w3,w5,w9,w15],.farkas w78,.farkas w91,.farkas w69,.farkas w78,.farkas [-1,0,-1,-1,0,1],.farkas w91,.farkas w46,.farkas w209]⟩,
  ⟨[w168,[0,2,0,0,0,0,0,0,-3],w169,w170,w217,w19,w7,w189], .ray [1,3,1,1,1,2,2,1,2] [2,2,2,2,1,1,2,1] [w210,w32,w36,w57,w66,w33,w74,w27] []⟩,
  ⟨[w168,w41,w169,w170,w217,w19,w7,w189], .ray [1,2,1,1,1,2,2,1,2] [1,2,2,2,1,1,2,1] [w79,w32,w36,w57,w66,w33,w74,w27] []⟩,
  ⟨[w168,[0,2,0,0,0,0,0,0,-1],w169,w170,w217,w19,w7,w189], .ray [1,1,1,1,1,2,2,1,2] [2,2,2,2,1,1,2,1] [w79,w32,w36,w57,w66,w33,w74,w27] []⟩,
  ⟨[w168,w169,w170,w217,w19,w7,w189], .genL 6 [.farkas [2,1,0,0,0,-1],.farkas [2,1,0,0,0,-1],.farkas [2,1,0,0,0,-1],.farkas [2,1,0,0,1,-2],jumpTo 65 [w0,[-2,-1,0,1,1,2],w1,w2,w3,w5,w9,w15],.jump 66 [1,2,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[-2,-1,0,0,1,2,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],w15],jumpTo 67 [w0,[-2,-1,0,0,0,2],w1,w2,w3,w5,w9,w15],jumpTo 67 [w0,[-2,-1,-1,0,1,2],w1,w2,w3,w5,w9,w15],.farkas [-2,-1,-1,0,0,2],.farkas [-2,0,-1,-1,0,2]]⟩,
  ⟨[w202,w203,w204,w137,w19,w7], .genR 3 [.farkas w89,.farkas w89,.farkas w89,flipTo 53 [w134,w28,[1,-1,0,1,0,0,1],[1,-1,0,1,0,1],w58,w42,[0,-1,1]],jumpTo 64 [[-1,1,0,-1,-1,0,1],[-1,0,1,-1,-1,0,1],w46,w188,w5,w9,[-1,0,0,-1,-1,0,1]],flipTo 53 [[1,-1,0,1,1],w28,[1,-1,0,1,1,0,1],[1,-1,0,1,1,1],w58,w42,[0,-1,1]],jumpTo 68 [[-1,2,0,-1,-1],[-1,0,2,-1,-1],[-1,0,0,1,-1],w156,w5,w9,[-1,0,0,-1,-1]],.farkas [-1,0,0,-1,0,-1],.farkas w37,.farkas w126]⟩,
  ⟨[[1,0,0,0,-1,0,0,0,0],[0,0,1,0,-1,0,0,0,0],[0,0,0,1,-1,0,0,0,0],w19,w7], .genR 4 [jumpTo 42 [[-1,1,0,0,0,1],w143,w177,w47,w3,w5],jumpTo 46 [[-1,1],w43,w54,[-1],w3,w5],jumpTo 62 [[-1,1],w43,w54,[-1],w3,w5],jumpTo 69 [[-1,1,0,0,-1],w186,[-1,0,0,1,-1],w39,w3,w5],.farkas w39,.farkas w39]⟩,
  ⟨[w199,w221,w200,w201,w88,w19,w7], .chain (pairList [1,2,3,4,5,6,7,8,9,17,18,19,27,28,29,37,38,39,47,48,49,57,58]) [[],[],[],[],[],[],[],[],[-1],[],[],w28,[],[],w93,[],[],w94,[],[],w84,[]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,-3],w166,[0,0,1,0,0,0,0,0,-3],[0,0,0,1,0,0,0,0,-3],w163,w19,w7,w70], .ray [3,3,3,3,3,1,1,1,1] [1,1,1,1,1,1,1,1] [[-3,3,0,0,0,0,0,0],[-3,0,3,0,0,0,0,0],[-3,0,0,3,0,0,0,0],[-3,0,0,0,3,0,0,0],[-1,0,0,0,0,3,0,0],[-1,0,0,0,0,0,3,0],[-1,0,0,0,0,0,0,3],w27] (pairList [1,2,3,4,5,6,7,8,9,17,18,19,27,28,29,37,38,39,47,48,49,57,58])⟩,
  ⟨[w21,w166,w22,w23,w163,w19,w7,w70], .ray [1,3,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [w210,w32,w36,w222,w66,w33,w74,w27] []⟩,
  ⟨[w55,w166,w56,w163,w19,w7,w70], .coll (pairList [1,2,12,13,14,23,24,16,17,25,26,35,36,37,47,48,56,57,67,68,78,79,89]) [jumpTo 72 [w73,w1,w98,w53,w3,w5,w9,w15],.farkas w69,.farkas w69,.farkas w78,.farkas w78,.farkas w69,.farkas w69,.farkas w187,.farkas w80,.farkas w187,.farkas w80,.farkas [-1,0,-1,0,-1,0,1],jumpTo 73 [w192,w1,w47,w91,w3,w5,w9,w15],.farkas w46,.farkas w46,.farkas w223,.farkas w124,.farkas w124]⟩,
  ⟨[w55,w221,w56,w88,w19,w7], .coll (pairList [1,2,12,13,14,23,24,16,17,25,35,36,37,47,48,56,57,58,67,68,78,79,89]) [jumpTo 71 [w73,w1,w98,w53,w3,w5,w9],.farkas w69,.farkas w69,.farkas w78,.farkas w78,.farkas w69,.farkas w69,.farkas w187,.farkas w187,.farkas w80,.farkas [-1,0,-1,0,-1,0,1],.farkas w46,.farkas w46,.farkas w46,.farkas w39,.farkas w39,jumpTo 74 [w0,[1,0,1,0,0,1],w2,w90,w5,w9,w105]]⟩,
  ⟨[w199,w122,w200,w201,w65,w19,w7], .chain (pairList [1,2,3,4,5,6,7,8,9,25,18,19,28,29,37,38,39,47,48,49,67,59,69]) [[],[],[],[],[],[],[],[],[-1,-1,0,0,0,1,1],[0,1,0,0,0,0,-1],[],w28,[],w93,[],[],w94,[],[],w84,w5,[]]⟩,
  ⟨[w21,w104,w22,w23,w147,w19,w7,w70], .ray [1,2,1,1,2,1,1,1,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w205,w66,w33,w74,w27] []⟩,
  ⟨[w21,w122,w22,w23,w65,w19,w7], .coll (pairList [1,2,12,13,14,23,24,34,25,17,35,45,46,38,47,56,57,58,67,68,78,79,89]) [.farkas w76,.farkas w63,.farkas w48,.farkas w48,.farkas [1,0,1,1,0,-1,0,-1],jumpTo 77 [w0,[-1,0,0,0,0,0,1,1],w2,w3,[-1,0,-1,0,0,1,1,1],w9,w15,[-1,0,-1,0,0,0,1,1]],.farkas w231,.farkas w231,.farkas w230,.farkas w85,.farkas w165,.farkas w165,jumpTo 77 [w0,[1,0,1,0,1],w2,w3,w90,w9,w15,w30],.farkas w85,.farkas w37,.farkas w37,.farkas w85,jumpTo 77 [w0,w218,w2,w3,w151,w9,w15,w219]]⟩,
  ⟨[w168,w122,w169,w170,w65,w19,w7], .genR 3 [.farkas [2,0,0,0,1],.farkas [2,0,0,0,1],.farkas [2,1,0,0,1],.farkas [2,1,0,0,1],.farkas [2,1,0,0,1,2,0,-2],.farkas w37,.farkas w37,.farkas w37,.farkas w37,.farkas w37]⟩,
  ⟨[w55,w122,w56,w65,w19,w7], .genL 6 [.farkas w24,.farkas w52,jumpTo 76 [w132,w1,w181,w198,w3,w5,w9],jumpTo 78 [w47,w1,w159,w97,w3,w5,w9],.farkas w45,jumpTo 78 [w120,w1,w179,w107,w3,w5,w9],.farkas w78,jumpTo 79 [[-1,1,-1,-1,1,1],w1,w179,w234,w3,w5,w9],.farkas w78,.farkas w78]⟩,
  ⟨[[2,0,0,0,0,0,0,0,-3],[0,2,0,0,0,0,0,0,-1],[0,0,2,0,0,0,0,0,-3],[0,0,0,2,0,0,0,0,-3],w217,w19,w7,w189], .ray [3,1,3,3,1,2,2,1,2] [2,2,2,2,1,1,2,1] [[-1,3,0,0,0,0,0,0],[-3,0,3,0,0,0,0,0],[-3,0,0,3,0,0,0,0],[-1,0,0,0,3,0,0,0],[-1,0,0,0,0,3,0,0],[-1,0,0,0,0,0,3,0],[-1,0,0,0,0,0,0,3],w27] (pairList [1,2,3,4,5,6,15,7,8,26,9,18,28,19,29,38,56,39,48,58,49,59,69])⟩,
  ⟨[w112,w123,w113,w114,w137,w19,w7], .genL 7 [.farkas w44,.farkas w52,.farkas [1,1,0,0,0,-1,0,-1],flipTo 67 [[1,0,0,0,0,0,-1,-1],[-1,-2,0,0,0,0,1,1],[1,0,0,0,0,0,-1,1],[1,0,0,0,0,0,1,-1],[-1,-2,0,0,0,2,1,1],w58,w42,[-1,-2,2,0,0,0,1,1]],.farkas w215,.farkas [1,1,1,0,-1,-1],flipTo 67 [[1,0,1,0,0,-1,-1,-1],[-1,-2,-1,0,0,1,1,1],[1,0,1,0,0,-1,-1,1],[1,0,1,0,0,-1,1,-1],[-1,-2,-1,0,0,3,1,1],w58,w42,[-1,-2,1,0,0,1,1,1]],jumpTo 81 [[-1,1,-1,0,0,0,1,1],[-1,-1,1,0,0,0,1,1],[-1,-1,-1,2,0,0,1,1],[-1,-1,-1,0,2,0,1,1],[-1,-1,-1,0,0,2,1,1],w9,w15,[-1,-1,-1,0,0,0,1,1]],.farkas w215,.farkas [-1,-1,0,-1,0,1,1,1],.farkas [-1,-1,0,-1,0,0,1,1],.farkas w136,.farkas [-1,-1,0,-1,-1,0,1,1],.farkas w136,.farkas w136]⟩,
  ⟨[w21,w104,w22,w23,w147,w19,w7,w150], .ray [1,2,1,1,2,1,1,2,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w205,w66,w33,w208,w27] []⟩,
  ⟨[w21,w123,w22,w23,w137,w19,w7], .coll (pairList [1,2,12,13,23,14,24,34,25,35,17,45,46,28,56,47,57,67,58,68,78,79,89]) [jumpTo 47 [w0,w31,w2,w3,w120,w9,w15,w76],jumpTo 47 [w0,w212,w2,w3,w89,w9,w15,w63],.farkas w48,.farkas w48,.farkas [1,0,1,1,0,-1,-1],jumpTo 83 [w0,[-1,0,0,0,0,0,1,1],w2,w3,[-1,0,-1,0,0,1,1,1],w9,w15,[-1,0,-1,0,0,0,1,1]],jumpTo 47 [w0,[-1,0,0,-1,0,0,1,1],w2,w3,[-1,0,-1,-1,0,1,1,1],w9,w15,w231],.farkas [-1,0,0,-1,-1,0,1,1],.farkas w136,.farkas w136,.farkas w233,.farkas w233,.farkas [1,0,0,1,1,0,-1,-1],jumpTo 47 [w0,[1,0,1,1,1,0,0,-1],w2,w3,[1,0,0,1,1,1,0,-1],w9,w15,[1,0,0,1,1,0,0,-1]],.farkas [-1,0,0,-1,0,-1,0,1],jumpTo 83 [w0,[1,0,1,1,1],w2,w3,[1,0,0,1,1,1],w9,w15,[1,0,0,1,1]],.farkas w37,.farkas w37,jumpTo 47 [w0,[-1,0,1,0,0,-1,0,1],w2,w3,w74,w9,w15,w85],jumpTo 47 [w0,w218,w2,w3,w151,w9,w15,w219]]⟩,
  ⟨[w168,w123,w169,w170,w137,w19,w7], .genR 3 [.farkas [2,0,0,0,1],.farkas [2,0,0,0,1],.farkas [2,1,0,0,1],.farkas [2,1,0,0,1],.farkas [2,1,0,0,1,2],.farkas [2,1,0,0,1,2],jumpTo 67 [w0,[-2,0,2,0,-1,-2],w2,w3,[-2,0,0,0,-1],w9,w15,[-2,0,0,0,-1,-2]],.farkas [-1,0,0,0,0,-1,-1],.farkas w126,.farkas [-1,0,0,0,0,0,0,-1]]⟩,
  ⟨[[2,0,0,0,0,0,0,1,-1],w123,[0,0,2,0,0,0,0,1,-1],[0,0,0,2,0,0,0,1,-1],w137,w19,w7], .chain (pairList [1,2,3,4,14,15,25,6,16,26,7,17,18,28,9,19,29,39,49,59,69,79,89]) [[],[],[],[],[],[],w51,[],[],w86,[],[],[],w24,[],[],[],[],[],[],[],[]]⟩,
  ⟨[[3,0,0,0,0,0,0,1,-1],w123,[0,0,3,0,0,0,0,1,-1],[0,0,0,3,0,0,0,1,-1],w137,w19,w7], .chain (pairList [1,2,3,4,14,15,25,6,16,26,7,17,18,28,9,19,29,39,49,59,69,79,89]) [[],[],[],[],[],[],w51,[],[],w86,[],[],[],w24,[],[],[],[],[],[],[],[]]⟩,
  ⟨[w55,w123,w56,w137,w19,w7], .genL 6 [.farkas w24,.farkas w24,jumpTo 82 [w132,w1,w181,w198,w3,w5,w9],jumpTo 84 [w47,w1,w159,w97,w3,w5,w9],.farkas w45,jumpTo 84 [w120,w1,w179,w107,w3,w5,w9],flipTo 82 [w106,w93,[1,0,0,0,0,-1,1],w4,[0,0,-1,0,1],w28,w42],jumpTo 85 [[-1,1,-1,-1,1,1],w1,w179,w234,w3,w5,w9],jumpTo 86 [[-1,1,-1,-1,0,1],w1,[-1,-1,-1,1,0,1],[-1,-1,-1,-1,0,1],w3,w5,w9],jumpTo 87 [[-1,2,-1,-1,0,1],w1,[-1,-1,-1,2,0,1],[-1,-1,-1,-1,0,1],w3,w5,w9]]⟩,
  ⟨[w55,[0,1,0,0,-1,0,0,0,0],w56,w19,w7], .genR 4 [jumpTo 75 [w0,w143,w2,w47,w3,w5],jumpTo 80 [w0,w43,w2,[-1],w3,w5],flipTo 69 [w67,[1,0,-1,0,0,1],[1,0,-1,0,1],w93,w28,w42],jumpTo 88 [w0,w186,w2,w39,w3,w5],.farkas w39,.farkas w37]⟩,
  ⟨[w21,w104,w22,w23,w163,w19,w7,w70], .ray [1,2,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [w125,w32,w36,w222,w66,w33,w74,w27] []⟩,
  ⟨[w21,w122,w22,w23,w88,w19,w7], .coll (pairList [1,2,12,13,14,23,24,34,16,25,35,45,46,47,48,56,57,58,67,68,78,79,89]) [.farkas w76,.farkas w48,.farkas w48,.farkas w212,.farkas w80,.farkas w80,.farkas w80,.farkas w63,.farkas w85,.farkas w85,.farkas w37,.farkas w37,jumpTo 90 [w0,w218,w2,w3,w151,w9,w15,w219]]⟩,
  ⟨[w55,[0,1,0,1,0,0,0,-1,-2],w56,w88,w19,w7], .genL 6 [.farkas w52,.farkas w52,.farkas w45,jumpTo 91 [w47,[1,1,1,0,0,-1],w159,w97,w3,w5,w9],.farkas w45,.farkas w45,.farkas w211,jumpTo 91 [[-1,0,-1,-1,1,1],[1,1,2,1,-1,-1],w107,w234,w3,w5,w9],.farkas [-2,-1,-1,0,0,2],.farkas [-2,0,-1,0,0,2]]⟩,
  ⟨[w21,w41,w22,w23,w147,w19,w7,w70], .ray [1,1,1,1,2,1,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w205,w66,w33,w74,w27] []⟩,
  ⟨[w21,w123,w22,w23,w65,w19,w7], .coll (pairList [1,2,12,13,14,23,24,34,16,25,35,45,46,38,47,56,57,58,67,68,78,79,89]) [jumpTo 93 [w0,w31,w2,w3,w120,w9,w15,w76],.farkas w48,.farkas w48,.farkas w212,jumpTo 93 [w0,w207,w2,w3,w187,w9,w15,w80],.farkas w188,.farkas w188,.farkas w63,.farkas w165,.farkas w165,jumpTo 93 [w0,[1,0,1,0,1],w2,w3,w90,w9,w15,w30],.farkas w85,.farkas w37,.farkas w37,.farkas w85,jumpTo 93 [w0,w218,w2,w3,w151,w9,w15,w219]]⟩,
  ⟨[w55,[0,1,0,1,0,0,0,-1,-1],w56,w65,w19,w7], .genL 6 [.farkas w24,.farkas w52,.farkas w45,jumpTo 94 [w47,[1,1,1,0,0,-1],w159,w97,w3,w5,w9],.farkas w45,.farkas w45,.farkas w211,jumpTo 94 [[-1,0,-1,-1,1,1],[1,1,2,1,-1,-1],w107,w234,w3,w5,w9],.farkas w211,.farkas w78]⟩,
  ⟨[w55,[0,1,0,1,-1,0,0,0,0],w56,w19,w7], .genR 4 [jumpTo 92 [w0,w143,w2,w47,w3,w5],jumpTo 95 [w0,w43,w2,[-1],w3,w5],flipTo 46 [[1,-1,-1],[1,-1,-1,0,0,1],[1,-1,-1,0,1],[0,-1,-1],w28,w42],flipTo 80 [w84,[1,-1,-1,0,1],[0,0,0,0,-1,1],[0,-1,-1],w28,w42],.farkas w186,.farkas w37]⟩,
  ⟨[w21,w41,w22,w23,w163,w19,w7,w70], .ray [1,1,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,w36,w222,w66,w33,w74,w27] []⟩,
  ⟨[w21,w123,w22,w23,w88,w19,w7], .coll (pairList [1,2,12,13,14,23,24,34,15,25,35,45,46,47,48,56,57,58,67,68,78,79,89]) [jumpTo 97 [w0,w31,w2,w3,w120,w9,w15,w76],.farkas w48,.farkas w48,.farkas w212,.farkas w63,.farkas w85,.farkas w85,.farkas w37,.farkas w37,jumpTo 97 [w0,w218,w2,w3,w151,w9,w15,w219]]⟩,
  ⟨[w21,[0,1,0,0,0,0,0,-1,2],w22,w23,w137,w19,w7], .genR 1 [.farkas w53,.farkas w53,.farkas w53,.farkas w53,.farkas w53,flipTo 73 [w28,[-1,-3,-1],w116,w75,[-1,-3,-1,0,0,1],w58,w42,[-1,-1]],.farkas w98,.farkas w98,.farkas w98,.farkas w98,.farkas w103,.farkas [1,0,1,1,1],.farkas [1,0,1,1,1],.farkas [1,0,1,1,1],.farkas w103,.farkas [-1,0,0,-1,-1,-1,0,1],.farkas [-1,0,0,-1,0,-1],.farkas [-2,0,1,0,0,-1],.farkas [-1,0,0,-1,0,-1],.farkas [-2,0,1,0,0,-1],.farkas [-2,0,1,0,0,-1]]⟩,
  ⟨[w21,[0,1,0,0,-1,0,0,0,2],w22,w23,w19,w7], .genR 4 [jumpTo 98 [w0,[-1,0,1,0,0,0,1],w2,w3,w207,w5,w9],flipTo 91 [w28,[1,-1,-1],w75,w64,[0,-2,-1],w58,w42],.farkas w43,jumpTo 99 [w0,[-1,0,1,0,0,-1],w2,w3,w37,w5,w9],.farkas w43,.farkas w43]⟩,
  ⟨[[1,0,0,0,-1,0,0,0,1],[0,1,0,0,1,0,0,0,-2],[0,0,1,0,-1,0,0,0,1],[0,0,0,1,-1,0,0,0,1],w19,w7], .chain (pairList [1,2,3,4,23,24,5,15,6,16,45,17,46,37,47,48,39,49,58,59,69,79,89]) [[],[],[],w54,[],[2,1],[],w52,[],[0,-1,0,-1,1],[0,2,1,1,-1,-1],[0,-1,0,-1,0,1],[0,1,0,1,0,-1],[],[],w81,[],w2,[],[],[],[]]⟩,
  ⟨[[1,0,0,0,1,0,0,0,-1],[0,1,0,0,-3,0,0,0,2],[0,0,1,0,1,0,0,0,-1],[0,0,0,1,1,0,0,0,-1],w19,w7], .chain (pairList [1,2,3,4,23,24,5,15,25,35,6,16,26,36,7,17,27,37,47,9,19,29,39]) [[],[],[],w54,[],[2,1],[],[],[],[2,1,1,0,-1],[],[],[],[2,1,1,0,0,-1],[],[],[],[],[1,1,1,1],[],[],[]]⟩,
  ⟨[w55,[0,1,0,2,-1,0,0,0,0],w56,w19,w7], .genL 6 [.farkas w73,.farkas w73,.farkas w73,jumpTo 100 [w31,[2,2,1,0,-2],w111,[-1,-1,0,0,1],w3,w5],.farkas w73,.farkas w73,jumpTo 101 [[1,2,1,0,-1],[-2,-2,-1,0,2],[1,1,1,1,-1],w45,w3,w5],.farkas [1,1,1,1],flipTo 42 [[1,-1,0,1,-1],[1,-1,0,1,-1,1],w134,[0,-2,-1],w28,w42],jumpTo 102 [[-1,0,-1,-1,1],[2,2,3,2,-2],[-1,-1,-1,0,1],[-1,-1,-1,-1,1],w3,w5]]⟩,
  ⟨[w55,w56,w19,w7], .genL 5 [.farkas w24,.farkas w24,jumpTo 70 [[-1],[-1,-1,1],[-1,-1],w2,w3],jumpTo 89 [w0,[-1,-1],w1,w2,w3],jumpTo 96 [w0,[-1,-1],w1,w2,w3],jumpTo 103 [w0,[-1,-1,-1],w1,w2,w3]]⟩,
  ⟨[w55,w56,w7], .genR 5 [jumpTo 41 [w0,w1,[-1],w2],jumpTo 104 [w0,w1,[-1],w2],.farkas w103]⟩,
  ⟨[w199,[0,1,0,-1,0,0,0,1,2],w200,w88,w25,w7], .chain (pairList [1,2,3,13,4,5,6,7,8,9,26,27,28,29,37,38,39,46,47,48,49,57,58]) [[],[],[],w24,[],[],[],[],[],w47,[],[],[],w93,[],[],w87,[],[],[],w94,[]]⟩,
  ⟨[w112,[0,1,0,-1,0,0,0,1,1],w113,w65,w25,w7], .chain (pairList [1,2,3,13,4,5,6,7,8,26,27,28,29,38,46,47,48,49,58,59,68,69,79]) [[],[],[],w24,[],[],[],[],w47,[],[],[],w93,w87,[],[],[],w94,[],w84,[],[]]⟩,
  ⟨[w21,w41,w22,w167,w26,w115,w7,w70], .ray [1,1,1,2,1,2,1,1,1] [1,1,1,1,1,1,1,1] [w79,w32,[-2,0,0,1,0,0,0,0],w57,w164,w33,w74,w27] []⟩,
  ⟨[w21,w41,w22,w167,w26,w25,w7], .coll (pairList [1,2,12,13,23,14,24,34,16,35,26,36,37,46,56,48,57,58,67,68,78,79,89]) [.farkas w69,.farkas [1,0,1,0,0,0,-1],.farkas [1,0,1,0,0,0,-1],.farkas [1,0,1,1,0,-1,-1],jumpTo 108 [w0,w1,w2,w3,w5,w98,w15,[1,0,1,1,0,0,-1]],.farkas w148,.farkas w148,.farkas w124,.farkas w124,.farkas w209,jumpTo 108 [w0,w1,w2,w3,w5,w151,w15,w105],.farkas w126,.farkas w126]⟩,
  ⟨[w21,[0,1,0,-1,0,0,0,0,1],w22,w26,w25,w7], .coll (pairList [1,2,12,13,23,14,15,24,34,35,26,36,37,46,56,48,57,58,67,68,78,79,89]) [.farkas w53,.farkas w53,jumpTo 109 [w0,w31,w2,w76,w3,w5,w9],.farkas w156,.farkas w63,.farkas w63,.farkas [-1,0,1,0,0,0,1],.farkas [-1,0,1,0,0,0,1],.farkas w149,flipTo 109 [w28,w139,w75,[1,-2,0,0,1,1],w58,[0,-1,-1],w42],.farkas w37,.farkas w37]⟩,
  ⟨[[1,0,0,0,-1,0,0,0,0],[0,1,0,-1,1,0,0,0,0],[0,0,1,0,-1,0,0,0,0],w25,w7], .genR 4 [jumpTo 106 [[-1,1,0,0,0,1],w48,w177,w47,w3,w5],jumpTo 107 [[-1,1],w53,w54,[-1],w3,w5],jumpTo 110 [[-1,1],w53,w54,[-1],w3,w5],.farkas w39,.farkas w39,.farkas w39]⟩,
  ⟨[w171,[0,1,1,0,0,0,0,-1,-2],w201,w88,w25,w7], .chain (pairList [1,2,3,13,4,14,5,6,7,8,9,27,37,38,39,47,48,49,57,58,59,68,69]) [[],[],[],[1,1,-1],[],w44,[],[],[],[],[-1,-1],[],[],[],w93,[],[],w94,[],[],w84,[]]⟩,
  ⟨[w171,[0,1,1,0,0,0,0,-1,-1],w114,w65,w25,w7], .chain (pairList [1,2,3,13,4,14,5,15,6,16,17,18,28,38,39,48,49,58,59,68,69,79,89]) [[],[],[],[1,1,-1],[],w44,[],w52,[],[],[],[],[],[],w93,[],w94,[],w84,[],[],[]]⟩,
  ⟨[w171,[0,1,1,0,-1,0,0,0,0],[0,0,0,1,-1,0,0,0,0],w25,w7], .genR 4 [jumpTo 112 [w0,w143,w177,w47,w3,w5],jumpTo 113 [w0,w43,w54,[-1],w3,w5],flipTo 107 [[1,-1,-1],[-1,1,1,0,-1],[1,-1,-1,0,0,1],[0,-1,-1],[0,-1,-1,1],w28],.farkas w186,.farkas w186,.farkas w39]⟩,
  ⟨[[1,0,0,0,-1,0,0,0,1],[0,1,0,0,1,0,0,0,-2],[0,0,1,0,-1,0,0,0,1],w23,w25,w7], .chain (pairList [1,2,3,13,4,14,24,5,15,25,35,16,7,17,27,37,19,29,39,49,58,59,68]) [[],[],[],w44,[],[],[2,1],[],[],[],[0,1,1,0,-1],w51,[],[],[],[0,1,1],[],[],[],w4,[],w84]⟩,
  ⟨[[1,0,0,1,0,0,0,-1,0],[0,1,0,-2,0,0,0,1,0],[0,0,1,1,0,0,0,-1,0],w137,w25,w7], .chain (pairList [1,2,3,13,4,14,24,5,15,25,35,6,16,26,36,8,18,28,38,48,58,59,68]) [[],[],[],w24,[],[],[2,1,0,-1],[],[],[],w45,[],[],[],w73,[],[],[],[],[],[],w84]⟩,
  ⟨[[1,0,0,1,-1,0,0,0,0],[0,1,0,-2,1,0,0,0,0],[0,0,1,1,-1,0,0,0,0],w25,w7], .coll (pairList [1,2,12,13,23,14,24,34,15,25,26,36,37,46,47,48,57,58,67,68,78,79,89]) [.farkas w98,.farkas [1,0,1,2],.farkas [1,0,1,2],.farkas [1,0,1,2],.farkas w89,.farkas w89,jumpTo 115 [w51,[-2,0,1,0,0,2],w63,w47,w3,w5],jumpTo 116 [[-1,1],w53,w54,[-1],w3,w5],.farkas [-1,0,0,1,-1],.farkas w39]⟩,
  ⟨[w171,[0,1,1,-1,0,0,0,0,0],w25,w7], .genL 5 [.farkas w73,.farkas w73,jumpTo 111 [[-1],w73,[-1,-1],w2,w3],.farkas w73,jumpTo 114 [w0,[-1,-1],[-1,-1,-1],w2,w3],jumpTo 117 [[-1,0,-1],[1,1,2],[-1,-1,-1],w2,w3]]⟩,
  ⟨[w171,[0,1,1,-1,0,0,0,0,0],w7], .genR 5 [jumpTo 118 [w0,w1,[-1],w2],flipTo 41 [w4,w89,[0,-1,-1],w28],.farkas w103]⟩,
  ⟨[w171,w7], .genL 4 [.farkas w24,jumpTo 105 [[-1],[-1,-1],w1],jumpTo 119 [w0,[-1,-1],w1]]⟩,
  ⟨[w171], .genR 6 [jumpTo 120 [w0,[-1]]]⟩,
  ⟨[], .genL 3 [jumpTo 121 [[-1]]]⟩
]

private lemma cert_ok_0 : checkRange 9 15 23 true [] cert_nodes 0 12 = true := by decide
private lemma cert_ok_1 : checkRange 9 15 23 true [] cert_nodes 12 12 = true := by decide
private lemma cert_ok_2 : checkRange 9 15 23 true [] cert_nodes 24 12 = true := by decide
private lemma cert_ok_3 : checkRange 9 15 23 true [] cert_nodes 36 12 = true := by decide
private lemma cert_ok_4 : checkRange 9 15 23 true [] cert_nodes 48 12 = true := by decide
private lemma cert_ok_5 : checkRange 9 15 23 true [] cert_nodes 60 12 = true := by decide
private lemma cert_ok_6 : checkRange 9 15 23 true [] cert_nodes 72 12 = true := by decide
private lemma cert_ok_7 : checkRange 9 15 23 true [] cert_nodes 84 12 = true := by decide
private lemma cert_ok_8 : checkRange 9 15 23 true [] cert_nodes 96 12 = true := by decide
private lemma cert_ok_9 : checkRange 9 15 23 true [] cert_nodes 108 12 = true := by decide
private lemma cert_ok_10 : checkRange 9 15 23 true [] cert_nodes 120 3 = true := by decide
private lemma cert_ok_all : ∀ idx < cert_nodes.length, checkNode 9 15 23 true [] cert_nodes idx = true := by
  intro idx hidx
  have hlen : cert_nodes.length = 123 := rfl
  rw [hlen] at hidx
  by_cases h0 : idx < 12
  · exact checkRange_sound 9 15 23 true [] cert_nodes 0 12 cert_ok_0 idx (by omega) h0
  by_cases h1 : idx < 24
  · exact checkRange_sound 9 15 23 true [] cert_nodes 12 12 cert_ok_1 idx (by omega) h1
  by_cases h2 : idx < 36
  · exact checkRange_sound 9 15 23 true [] cert_nodes 24 12 cert_ok_2 idx (by omega) h2
  by_cases h3 : idx < 48
  · exact checkRange_sound 9 15 23 true [] cert_nodes 36 12 cert_ok_3 idx (by omega) h3
  by_cases h4 : idx < 60
  · exact checkRange_sound 9 15 23 true [] cert_nodes 48 12 cert_ok_4 idx (by omega) h4
  by_cases h5 : idx < 72
  · exact checkRange_sound 9 15 23 true [] cert_nodes 60 12 cert_ok_5 idx (by omega) h5
  by_cases h6 : idx < 84
  · exact checkRange_sound 9 15 23 true [] cert_nodes 72 12 cert_ok_6 idx (by omega) h6
  by_cases h7 : idx < 96
  · exact checkRange_sound 9 15 23 true [] cert_nodes 84 12 cert_ok_7 idx (by omega) h7
  by_cases h8 : idx < 108
  · exact checkRange_sound 9 15 23 true [] cert_nodes 96 12 cert_ok_8 idx (by omega) h8
  by_cases h9 : idx < 120
  · exact checkRange_sound 9 15 23 true [] cert_nodes 108 12 cert_ok_9 idx (by omega) h9
  exact checkRange_sound 9 15 23 true [] cert_nodes 120 3 cert_ok_10 idx (by omega) hidx


private lemma cert_len : cert_nodes.length = 123 := rfl
private lemma cert_root_eqs : (cert_nodes[122]?.map Node.eqs) = some [] := by decide

end OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2

theorem solvedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1.H2 := by
  intro a hs hz hg hl hgl hgr
  by_contra hlt
  have hb : (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card < 23 := by omega
  open OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2 in
  have hnd : ∃ nd, cert_nodes[122]? = some nd ∧ nd.eqs = [] := by
    have hre := cert_root_eqs
    cases h : cert_nodes[122]? with
    | none => simp [h] at hre
    | some nd => exact ⟨nd, rfl, by simpa [h] using hre⟩
  open OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2 in
  obtain ⟨nd, hget, heqs⟩ := hnd
  open OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2 in
  have hres := checkDAG_sound cert_nodes cert_ok_all 122 (by rw [cert_len]; omega) nd hget a
    ⟨hs, hz, hg, by simpa [Fin.last] using hl, hb, fun _ => ⟨hgl, fun i hi => by
      simpa [Fin.last] using hgr i hi⟩⟩ (by rw [heqs]; simp)
  exact absurd hres.1 (by decide)


end SmallB

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H1.lean
namespace SmallA

open SmallB.OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2
open OMA.S_arxiv_2608_04760

private noncomputable def eightNodes : List Node := [
  ⟨[w8,w6,w16,w11,w127,[0,-1,-1,0,0,1,1]], .ray [1,1,1,1,1,1,1] [1,1,1,1,1,1] [w43,w0,w1,w95,[0,1,0,-1,1],[-1,0,1,1,-1,1]] []⟩,
  ⟨[w8,w6,w16,w11,w127,[0,-1,-1,-1,0,1,1]], .ray [1,1,1,1,1,1,2] [1,1,1,1,1,1] [w43,w0,w1,w95,[0,1,0,-1,1],[-1,0,2,1,-1,1]] []⟩,
  ⟨[w8,w6,w16,w11,w127,[0,-1,-1,-1,0,0,1]], .ray [1,1,1,1,1,1,3] [1,1,1,1,1,1] [w43,w0,w1,w95,[0,1,0,-1,1],[-1,1,2,0,0,1]] []⟩,
  ⟨[w8,w6,w16,w11,w127,[0,-1,-1,-1,-1,0,1]], .ray [1,1,1,1,1,1,4] [1,1,1,1,1,1] [w43,w0,w1,w95,[0,1,0,-1,1],[-2,1,3,1,0,1]] []⟩,
  ⟨[w8,w6,w16,w11,w127], .coll (pairList [1,2,3,4,17,5,6,27,16,26,37,36,46,47,56,57,67]) [jumpTo 0 [w0,w1,w2,w3,w5,[1,0,0,0,-1,1]],jumpTo 1 [w0,w1,w2,w3,w5,[1,0,1,-1,-1,1]],growTo 2 5,growTo 3 5,jumpTo 0 [w0,w1,w2,w3,w5,[1,1,1,-1,-1,1]],jumpTo 1 [w0,w1,w2,w3,w5,[1,1,1,-1,-1,1]],jumpTo 2 [w0,w1,w2,w3,w5,w30],jumpTo 0 [w0,w1,w2,w3,w5,[1,1,0,0,-1,1]],jumpTo 1 [w0,w1,w2,w3,w5,w105],jumpTo 0 [w0,w1,w2,w3,w5,w105]]⟩,
  ⟨[w8,w6,w16,w11,w152,[0,0,-1,0,0,0,1]], .ray [1,1,1,1,1,2,1] [1,1,1,1,1,1] [w43,w0,w1,w95,w61,w87] []⟩,
  ⟨[w8,w6,w16,w11,w152,w128], .ray [1,1,1,1,1,2,2] [1,1,1,1,1,1] [w43,w0,w1,w95,w61,w153] []⟩,
  ⟨[w8,w6,w16,w11,w152,w220], .ray [1,1,1,1,1,2,3] [1,1,1,1,1,1] [w43,w0,w1,w95,w61,[-1,1,2,1,0,1]] []⟩,
  ⟨[w8,w6,w16,w11,w152], .coll (pairList [1,2,3,4,5,15,27,6,16,36,37,26,46,47,56,57,67]) [growTo 5 5,growTo 6 5,growTo 7 5,.farkas [1,1,-1,0,0,-1],jumpTo 5 [w0,w1,w2,w3,w5,w49],jumpTo 6 [w0,w1,w2,w3,w5,w138],jumpTo 5 [w0,w1,w2,w3,w5,w138]]⟩,
  ⟨[w8,w6,w16,w11,w18,[-1,-1,-1,0,0,1,0]], .ray [1,1,1,1,1,3,1] [1,1,1,1,1,1] [w43,w0,w1,w95,w129,w117] []⟩,
  ⟨[w8,w6,w16,w11,w18,[-1,-1,-1,-1,0,1,0]], .ray [1,1,1,1,1,4,1] [1,1,1,1,1,1] [w43,w0,w1,w95,[-1,1,2,0,0,1],w117] []⟩,
  ⟨[w8,w6,w16,w11,w18], .coll (pairList [1,2,6,3,4,16,5,15,26,25,35,36,45,46,47,57,67]) [jumpTo 0 [w0,w1,w2,w3,[1,0,-1,0,1],[1,1,-1,0,0,1]],jumpTo 5 [w0,w1,w2,w3,w67,w130],growTo 9 5,growTo 10 5,jumpTo 0 [w0,w1,w2,w3,w138,[1,0,-1,1,0,1]],jumpTo 5 [w0,w1,w2,w3,w4,w130],jumpTo 9 [w0,w1,w2,w3,w5,w89],jumpTo 0 [w0,w1,w2,w3,w30,w172],jumpTo 5 [w0,w1,w2,w3,w24,w130],jumpTo 0 [w0,w1,w2,w3,[1,0,-1,1,1],[1,1,-1,1,0,1]]]⟩,
  ⟨[w8,w6,w16,w11,w34,[0,-1,-1,-1,0,1,0]], .ray [1,1,1,1,1,3,2] [1,1,1,1,1,1] [w43,w0,w1,w95,[-1,1,2,0,0,1],[-1,0,2,1,1]] []⟩,
  ⟨[w8,w6,w16,w11,w34], .coll (pairList [1,2,3,4,16,5,15,26,25,35,36,45,46,47,56,57,67]) [jumpTo 1 [w0,w1,w2,w3,w138,[1,-1,-1,1,1,1]],jumpTo 6 [w0,w1,w2,w3,w4,[0,-1,-1,1,1,1]],growTo 12 5,jumpTo 1 [w0,w1,w2,w3,w30,w90],jumpTo 6 [w0,w1,w2,w3,w24,[0,-1,-1,1,1,1]],jumpTo 1 [w0,w1,w2,w3,[1,0,-1,1,1],[1,0,-1,1,1,1]],.farkas w106]⟩,
  ⟨[w8,w6,w16,w11], .coll (pairList [1,2,3,4,16,5,15,26,25,35,36,37,46,47,56,57,67]) [jumpTo 4 [w0,w1,w2,w3,w138],growTo 8 4,jumpTo 4 [w0,w1,w2,w3,w30],growTo 11 4,growTo 13 4,jumpTo 11 [w0,w1,w2,w3,w139]]⟩,
  ⟨[w8,w6,w16,w13,w140,w173], .ray [1,1,1,1,2,1,1] [1,1,1,1,1,1] [w43,w0,w1,w61,w81,[0,0,1,-1,0,1]] []⟩,
  ⟨[w8,w6,w16,w13,w140,w128], .ray [1,1,1,1,2,1,2] [1,1,1,1,1,1] [w43,w0,w1,w61,w81,w153] []⟩,
  ⟨[w8,w6,w16,w13,w140,w220], .ray [1,1,1,1,2,1,4] [1,1,1,1,1,1] [w43,w0,w1,w61,w81,[-1,2,2,0,1,1]] (pairList [1,2,12,13,23,24,34,25,35,45,46,17,56,37,47,57,67])⟩,
  ⟨[w8,w6,w16,w13,w140,w34], .ray [1,1,1,1,2,1,3] [1,1,1,1,1,1] [w43,w0,w1,w61,w81,[-1,1,2,0,1,1]] []⟩,
  ⟨[w8,w6,w16,w13,w140], .coll (pairList [1,2,3,4,14,5,16,27,15,26,37,36,46,47,56,57,67]) [.farkas [1,1,-1,0,0,-1],jumpTo 15 [w0,w1,w2,w3,w5,w154],growTo 16 5,growTo 17 5,jumpTo 15 [w0,w1,w2,w3,w5,w30],growTo 18 5,jumpTo 16 [w0,w1,w2,w3,w5,w174]]⟩,
  ⟨[w8,w6,w16,w13,w18,[-1,-1,-1,0,1,0,0]], .ray [1,1,1,1,3,1,1] [1,1,1,1,1,1] [w43,w0,w1,w129,w81,w117] []⟩,
  ⟨[w8,w6,w16,w13,w18], .coll (pairList [1,2,5,3,4,15,14,24,25,34,35,36,46,47,56,57,67]) [jumpTo 0 [w0,w1,w2,w44,[1,1,0,-1,1],w96],jumpTo 15 [w0,w1,w2,w3,w67,w99],growTo 20 5,jumpTo 0 [w0,w1,w2,w4,w30,w96],jumpTo 15 [w0,w1,w2,w3,w4,w99],jumpTo 0 [w0,w1,w2,w20,w100,w96],jumpTo 0 [w0,w1,w2,[-1,1,0,0,0,1],[-1,1,0,0,1,1],w96]]⟩,
  ⟨[w8,w6,w16,w13,w34], .coll (pairList [1,2,3,4,17,14,24,16,27,34,26,36,46,47,37,57,67]) [.farkas [1,-1,-1,1,-1,-1],.farkas [1,-1,0,0,-1,-1],.farkas w190,jumpTo 1 [w0,w1,w2,w175,[1,0,1,-1,1,-1],w154],jumpTo 18 [w0,w1,w2,w3,w106,w5],.farkas [1,-1,-1,1,-1],jumpTo 1 [w0,w1,w2,w38,w4,w105],.farkas w155,.farkas w175,jumpTo 1 [w0,w1,w2,w176,[1,1,1,-1,1,-1],w100],.farkas w38,.farkas w106]⟩,
  ⟨[w8,w6,w16,w13,w12], .coll (pairList [1,2,3,4,15,14,24,25,27,34,26,37,36,46,47,57,67]) [jumpTo 0 [w0,w1,w2,w4,w30,w90],jumpTo 16 [w0,w1,w2,w3,w4,w174],jumpTo 0 [w0,w1,w2,w20,w100,[1,1,1,-1,1,1]],.farkas w155,jumpTo 0 [w0,w1,w2,w176,[1,1,1,-1,1,-1],w100],jumpTo 16 [w0,w1,w2,w3,w51,w4],.farkas w38,jumpTo 0 [w0,w1,w2,w51,[1,1,0,0,1,-1],[1,1,0,0,1]]]⟩,
  ⟨[w8,w6,w16,w13], .coll (pairList [1,2,3,4,15,14,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 4 [w0,w1,w2,w4,w30],growTo 19 4,jumpTo 4 [w0,w1,w2,w20,w100],growTo 21 4,growTo 22 4,growTo 23 4]⟩,
  ⟨[w8,w6,w16,w71,w18,w140], .ray [1,1,1,1,2,2,1] [1,1,1,1,1,1] [w43,w0,w1,w129,w101,w117] []⟩,
  ⟨[w8,w6,w16,w71,w18], .coll (pairList [1,2,3,4,15,14,24,25,34,35,36,45,46,47,56,57,67]) [jumpTo 5 [w0,w1,w2,w4,w82,w130],growTo 25 5,jumpTo 5 [w0,w1,w2,w20,w82,w130],.farkas [1,0,-1,0,-1],jumpTo 5 [w0,w1,w2,[-1,1,0,0,0,1],w82,w130]]⟩,
  ⟨[w8,w6,w16,w71,w34], .coll (pairList [1,2,3,4,14,24,25,27,34,35,36,26,46,47,37,57,67]) [jumpTo 6 [w0,w1,w2,w20,w82,w105],.farkas w175,.farkas [2,0,1,-1,-1],.farkas w175,jumpTo 6 [w0,w1,w2,w176,w82,w4],.farkas w38,.farkas w72,.farkas w106]⟩,
  ⟨[w8,w6,w16,w71,w12,w128], .ray [1,1,1,1,2,2,2] [1,1,1,1,1,1] [w43,w0,w1,[0,1,1,0,-1,1],w101,w153] []⟩,
  ⟨[w8,w6,w16,w71,w12], .coll (pairList [1,2,3,4,14,24,25,27,34,35,36,37,26,46,47,57,67]) [jumpTo 5 [w0,w1,w2,w20,w82,w105],.farkas [1,0,0,0,-1,1],.farkas w38,jumpTo 5 [w0,w1,w2,w176,w82,w4],growTo 28 5,jumpTo 5 [w0,w1,w2,w51,w82,w49],.farkas w38,.farkas w72]⟩,
  ⟨[w8,w6,w16,w71], .coll (pairList [1,2,3,4,14,24,25,34,35,36,37,26,46,47,56,57,67]) [jumpTo 8 [w0,w1,w2,w20,w82],growTo 26 4,growTo 27 4,.farkas w72,.farkas w72,growTo 29 4]⟩,
  ⟨[w8,w6,w16,w12,[-1,-1,0,0,1,0,0]], .coll (pairList [1,2,3,4,14,5,25,26,15,35,36,37,45,46,47,57,67]) [.farkas w51,jumpTo 16 [w0,w1,w2,w4,w131,[0,-1,-1,0,1,1]],jumpTo 28 [w0,w1,w2,w4,w3,[0,-1,-1,0,1,1]],jumpTo 16 [w0,w1,w2,w49,w131,[0,-1,-1,0,1,1]],.farkas [2,1,0,1,-1,-1],.farkas [1,1,0,1,-1,-1]]⟩,
  ⟨[w8,w6,w16,w12], .coll (pairList [1,2,5,3,4,15,14,24,25,26,35,36,37,46,47,57,67]) [jumpTo 11 [w0,w1,w2,w44,[1,0,0,-1,1]],growTo 31 4,jumpTo 11 [w0,w1,w2,w4,w139],jumpTo 23 [w0,w1,w2,w4,w3],jumpTo 11 [w0,w1,w2,w52,w4]]⟩,
  ⟨[w8,w6,w16], .coll (pairList [1,2,3,4,15,14,24,25,26,35,36,45,46,47,56,57,67]) [growTo 14 3,growTo 24 3,growTo 30 3,jumpTo 24 [w0,w1,w2,w49],growTo 32 3]⟩,
  ⟨[w8,w6,w10,w13,w12,w68], .ray [1,2,1,2,1,1,1] [1,1,1,1,1,1] [[-1,2,1,1,1,-1],w0,[0,2,1,1,1,-1],[0,1,1],w81,[0,1,1,0,1]] []⟩,
  ⟨[w8,w6,w10,w13,w12], .coll (pairList [1,2,4,3,13,15,14,24,25,35,36,37,45,46,47,57,67]) [jumpTo 0 [w0,w1,w4,w59,[-1,1,1,1,1],[-1,1,1,1,1,1]],jumpTo 0 [w0,w1,w59,w4,w30,w90],jumpTo 0 [w0,w1,w118,[1,1,0,1,-1],w119,[1,1,0,1,0,1]],growTo 34 5,jumpTo 0 [w0,w1,[-1,0,1,1,0,1],w51,[1,1,0,0,1,-1],[1,1,0,0,1]]]⟩,
  ⟨[w8,w6,w10,w13], .coll (pairList [1,2,4,3,13,15,14,24,25,35,36,45,46,47,56,57,67]) [jumpTo 4 [w0,w1,w4,w59,[-1,1,1,1,1]],jumpTo 4 [w0,w1,w59,w4,w30],jumpTo 4 [w0,w1,w118,[1,1,0,1,-1],w119],growTo 35 4]⟩,
  ⟨[w8,w6,w10,w12], .coll (pairList [1,2,4,3,13,15,14,24,26,25,35,36,37,46,47,57,67]) [jumpTo 11 [w0,w1,w4,w59,[-1,0,1,1,1]],jumpTo 11 [w0,w1,w59,w4,w139],jumpTo 35 [w0,w1,w2,w4,w3],jumpTo 11 [w0,w1,[-1,0,1,1,1],w52,w4]]⟩,
  ⟨[w8,w6,w10], .coll (pairList [1,2,4,3,13,15,14,24,26,25,35,36,46,47,56,57,67]) [jumpTo 14 [w0,w1,w4,w59],jumpTo 14 [w0,w1,w59,w4],growTo 36 3,growTo 37 3]⟩,
  ⟨[w8,w6,w14,w11,w18,[-1,0,0,1,1,0,0]], .ray [2,1,2,1,1,1,1] [1,1,1,1,1,1] [w91,[0,2],[1,0,0,-1,0,1],w177,[1,0,2,-1,0,1],[1,0,0,-1,2,1]] []⟩,
  ⟨[w8,w6,w14,w11,w18], .coll (pairList [1,2,4,5,3,13,14,15,25,26,34,35,36,37,47,57,67]) [jumpTo 0 [w0,w1,w4,w3,[1,0,-1,1,1],[1,1,-1,1,0,1]],growTo 39 5,jumpTo 0 [w0,w1,w52,w3,[1,1,-1,1],[1,2,-1,1,-1,1]],.farkas w76,.farkas w31,jumpTo 0 [w0,w1,w45,w3,w119,[1,2,0,1,-1,1]],jumpTo 39 [w0,w1,w2,w3,w5,w62],jumpTo 0 [w0,w1,w62,w3,w30,w172]]⟩,
  ⟨[w8,w6,w14,w11,w34,[0,-1,-1,0,0,1,1]], .ray [2,1,2,1,1,1,2] [1,1,1,1,1,1] [[-2,1,-1,-1,-1,1],[0,2],[0,1,-1,-1,-1,1],[-2,1,-1,1,-1,1],[0,1,1,-1,-1,1],[-2,2,-2,0,0,2]] []⟩,
  ⟨[w8,w6,w14,w11,w34], .coll (pairList [1,2,4,3,13,17,14,15,16,26,35,36,46,47,37,57,67]) [jumpTo 1 [w0,w1,w4,w3,[1,0,-1,1,1],[1,0,-1,1,1,1]],.farkas w155,growTo 41 5,jumpTo 1 [w0,w1,[1,0,1,0,-1,-1],w3,w63,w89],.farkas w132,.farkas [-1,1,0,1],jumpTo 1 [w0,w1,w62,w3,w30,w90],.farkas w155]⟩,
  ⟨[w8,w6,w14,w11], .coll (pairList [1,2,4,3,13,14,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 4 [w0,w1,w4,w3,[1,0,-1,1,1]],jumpTo 4 [w0,w1,w45,w3,w119],growTo 40 4,growTo 42 4,jumpTo 40 [w0,w1,w2,w3,w139]]⟩,
  ⟨[w8,w6,w14,w12], .coll (pairList [1,2,4,3,13,15,14,24,25,26,35,37,36,46,47,57,67]) [jumpTo 23 [w0,w1,w4,w49,w3],jumpTo 40 [w0,w1,w2,w4,w139],jumpTo 23 [w0,w1,w62,w4,w3],jumpTo 40 [w0,w1,w2,w52,w4]]⟩,
  ⟨[w8,w6,w14], .coll (pairList [1,2,4,3,13,15,14,24,25,26,35,36,46,47,56,57,67]) [jumpTo 24 [w0,w1,w4,w49],growTo 43 3,jumpTo 24 [w0,w1,w62,w4],growTo 44 3]⟩,
  ⟨[w8,w6,w12,w11,[-1,0,0,1,1,0,0],w173], .ray [2,1,2,1,1,2,1] [1,1,1,1,1,1] [w156,[0,2],[1,0,0,-1,1],w83,[2,2,-2,-2,0,2],[-1,0,2,1,1]] []⟩,
  ⟨[w8,w6,w12,w11,[-1,0,0,1,1,0,0]], .coll (pairList [1,2,4,3,13,14,24,25,27,34,35,36,45,37,47,57,67]) [.farkas w191,.farkas w107,.farkas [1,1,1,-1,-1,-1],jumpTo 39 [w0,w1,w175,w3,w178,w5],.farkas w179,growTo 46 5,jumpTo 39 [w0,w1,w4,w3,w178,w5],.farkas w157]⟩,
  ⟨[w8,w6,w12,w11], .coll (pairList [1,2,4,5,3,13,14,15,25,34,35,36,45,46,47,57,67]) [jumpTo 11 [w0,w1,w4,w3,w178],growTo 47 4,jumpTo 11 [w0,w1,w52,w3,w178],.farkas w76,.farkas w31,jumpTo 11 [w0,w1,w45,w3,w178],jumpTo 40 [w0,w1,w4,w3,w178]]⟩,
  ⟨[w8,w6,w12,w13,w68], .coll (pairList [1,2,4,3,13,15,14,16,27,34,26,36,37,46,47,57,67]) [.farkas [1,0,-1,0,-1,1],.farkas [-1,1,0,-1,1,1],.farkas w192,.farkas w72,jumpTo 34 [w0,w1,w60,w3,w2,w5],.farkas w191,.farkas w38,.farkas w47]⟩,
  ⟨[w8,w6,w12,w13,w18], .coll (pairList [1,2,4,5,3,13,14,15,25,16,26,36,27,37,47,57,67]) [jumpTo 0 [w0,w1,w4,w193,[0,1,0,-1,1,1],w96],jumpTo 46 [w0,w1,w2,w193,w4,w99],jumpTo 0 [w0,w1,w63,w193,[0,1,0,-1,1,1],w96],jumpTo 0 [w0,w1,w61,w193,[0,1,0,-1,1,1],w96],jumpTo 0 [w0,w1,w48,w193,[0,1,0,-1,1,1],w96]]⟩,
  ⟨[w8,w6,w12,w13], .coll (pairList [1,2,4,3,13,14,24,25,34,35,36,37,45,46,47,57,67]) [jumpTo 23 [w0,w1,w4,w3,w2],jumpTo 35 [w0,w1,w4,w3,w2],jumpTo 23 [w0,w1,w118,w3,w2],growTo 49 4,growTo 50 4]⟩,
  ⟨[w8,w6,w12], .coll (pairList [1,2,4,3,13,15,14,24,25,26,35,36,37,46,47,57,67]) [jumpTo 32 [w0,w1,w4,w2],growTo 48 3,growTo 51 3,jumpTo 48 [w0,w1,w2,w44]]⟩,
  ⟨[w8,w6], .coll (pairList [1,2,4,3,13,14,24,25,34,35,36,45,46,47,56,57,67]) [growTo 33 2,growTo 38 2,growTo 45 2,growTo 52 2]⟩,
  ⟨[w8,w10,w11,w13,w50,w173], .ray [2,1,1,1,1,1,1] [1,1,1,1,1,1] [w141,w180,w133,w61,[-1,-1,1,2,1],[1,1,-1,-2,1,2]] []⟩,
  ⟨[w8,w10,w11,w13,w50,w128], .ray [2,1,1,1,1,1,2] [1,1,1,1,1,1] [w141,w180,w133,w61,[-1,-1,1,2,1],[0,0,0,0,2,2]] []⟩,
  ⟨[w8,w10,w11,w13,w50,w220], .ray [2,1,1,1,1,1,3] [1,1,1,1,1,1] [w141,w180,w133,w61,[-1,-1,1,2,1],[-1,1,1,0,3,2]] []⟩,
  ⟨[w8,w10,w11,w13,w50], .coll (pairList [1,2,3,4,5,6,15,27,16,26,37,36,46,47,56,57,67]) [.farkas w181,jumpTo 54 [w0,w1,w2,w3,w5,w138],growTo 55 5,growTo 56 5,jumpTo 54 [w0,w1,w2,w3,w5,w30],jumpTo 55 [w0,w1,w2,w3,w5,w53],jumpTo 54 [w0,w1,w2,w3,w5,[1,-1,0,1,1]]]⟩,
  ⟨[w8,w10,w11,w13,w18,w194], .ray [3,1,1,1,1,1,1] [1,1,1,1,1,1] [[-1,1,-2,0,0,1],[-1,-2,1,0,0,1],[2,1,-2,0,0,1],w129,[-1,-2,1,3,0,1],[2,1,-2,0,3,1]] []⟩,
  ⟨[w8,w10,w11,w13,w18,[-1,0,1,1,1,1,0]], .ray [4,1,1,1,1,1,1] [1,1,1,1,1,1] [[-1,2,-3,-1,0,1],[-1,-2,1,-1,0,1],[3,2,-3,-1,0,1],[-1,2,1,-1,0,1],[-1,-2,1,3,0,1],[3,2,-3,-1,4,1]] []⟩,
  ⟨[w8,w10,w11,w13,w18], .coll (pairList [1,2,3,4,5,6,12,13,14,15,16,17,27,37,47,57,67]) [jumpTo 0 [w0,w4,w20,w2,w40,w96],jumpTo 54 [w0,w1,w2,w3,w4,w99],jumpTo 0 [w0,w35,w4,w2,w40,w96],growTo 58 5,jumpTo 54 [w0,w1,w2,w3,w67,w99],jumpTo 0 [w0,w67,w44,w2,w40,w96],growTo 59 5,jumpTo 58 [w0,w1,w2,w3,w5,w38],jumpTo 54 [w0,w1,w2,w3,w157,w99],jumpTo 0 [w0,w38,w158,w2,w40,w96]]⟩,
  ⟨[w8,w10,w11,w13,w34,w194], .ray [3,1,1,1,1,1,2] [1,1,1,1,1,1] [[-1,1,-2,0,0,1],[-1,-2,1,0,0,1],[2,1,-2,0,0,1],w129,[-1,-2,1,3,0,1],[1,2,-1,0,3,2]] []⟩,
  ⟨[w8,w10,w11,w13,w34], .coll (pairList [1,2,3,4,5,12,13,14,15,16,26,17,27,47,37,57,67]) [jumpTo 1 [w0,w4,w20,w2,w40,w108],jumpTo 55 [w0,w1,w2,w3,w4,[0,0,1,0,0,1]],jumpTo 1 [w0,w35,w4,w2,w40,w108],growTo 61 5,jumpTo 55 [w0,w1,w2,w3,w67,[0,0,1,0,0,1]],jumpTo 1 [w0,w67,w44,w2,w40,w108],.farkas w190]⟩,
  ⟨[w8,w10,w11,w13], .coll (pairList [1,2,3,4,12,13,14,15,16,26,37,36,46,47,56,57,67]) [jumpTo 4 [w0,w4,w20,w2,w40],growTo 57 4,jumpTo 4 [w0,w35,w4,w2,w40],growTo 60 4,growTo 62 4,jumpTo 60 [w0,w1,w2,w3,w134]]⟩,
  ⟨[w8,w10,w11,w18,w50,w152], .ray [2,1,1,1,1,2,1] [1,1,1,1,1,1] [w141,w180,w133,w61,[-2,0,0,0,2,2],[1,1,-1,2,1]] []⟩,
  ⟨[w8,w10,w11,w18,w50,[0,-1,-1,-1,0,1,0]], .ray [2,1,1,1,1,3,1] [1,1,1,1,1,1] [w141,w180,w133,w61,[-1,1,-1,0,3,2],[1,1,-1,2,1]] []⟩,
  ⟨[w8,w10,w11,w18,w50], .coll (pairList [1,2,3,4,5,16,14,15,26,25,35,36,45,46,47,57,67]) [.farkas [-1,-1,1,0,0,1],jumpTo 54 [w0,w1,w2,w62,w5,w154],growTo 64 5,growTo 65 5,jumpTo 54 [w0,w1,w2,w4,w5,w30],jumpTo 64 [w0,w1,w2,w3,w5,w24],jumpTo 54 [w0,w1,w2,w20,w5,w100]]⟩,
  ⟨[w8,w10,w11,w18,w71,w194], .ray [3,1,1,1,1,2,1] [1,1,1,1,1,1] [[-1,1,-2,0,0,1],[-1,-2,1,0,0,1],[2,1,-2,0,0,1],w129,[1,-1,-1,0,3,2],[2,1,-2,3,0,1]] []⟩,
  ⟨[w8,w10,w11,w18,w71], .coll (pairList [1,2,3,4,5,12,13,14,15,25,16,27,26,37,47,57,67]) [jumpTo 5 [w0,w4,w20,w2,w87,w109],jumpTo 64 [w0,w1,w2,w3,w4,w87],jumpTo 5 [w0,w35,w4,w2,w87,w109],growTo 67 5,jumpTo 64 [w0,w1,w2,w3,w67,w87],jumpTo 5 [w0,w67,w44,w2,w87,w109],.farkas [1,-1,1,0,0,-1]]⟩,
  ⟨[w8,w10,w11,w18], .coll (pairList [1,2,3,4,12,13,14,15,26,25,35,36,45,46,47,57,67]) [jumpTo 11 [w0,w4,w20,w2,w3],growTo 66 4,jumpTo 11 [w0,w35,w4,w2,w3],jumpTo 60 [w0,w1,w2,w4,w3],growTo 68 4,jumpTo 60 [w0,w1,w2,w20,w3]]⟩,
  ⟨[w8,w10,w11,w34,w71,w50], .ray [2,1,1,1,1,2,2] [1,1,1,1,1,1] [[-1,1,-1,0,0,1],[-1,-1,1,0,0,1],[1,1,-1,0,0,1],w129,[0,0,0,0,2,2],[0,2,0,2,0,2]] []⟩,
  ⟨[w8,w10,w11,w34,w71], .coll (pairList [1,2,3,4,12,13,14,15,25,16,36,26,27,47,37,57,67]) [jumpTo 6 [w0,w4,w20,w2,w87,w117],growTo 70 5,jumpTo 6 [w0,w35,w4,w2,w87,w117],.farkas [1,-1,1,0,0,-1],.farkas [1,-1,-2,1,-1]]⟩,
  ⟨[w8,w10,w11,w34], .coll (pairList [1,2,3,12,13,14,15,26,25,35,36,45,46,47,56,57,67]) [jumpTo 13 [w0,w4,w20,w2,w3],jumpTo 62 [w0,w1,w2,w4,w3],growTo 71 4,jumpTo 62 [w0,w1,w2,w20,w3],.farkas [1,-1,0,0,-1]]⟩,
  ⟨[w8,w10,w11], .coll (pairList [1,2,3,12,13,14,15,26,25,35,36,37,46,47,56,57,67]) [jumpTo 14 [w0,w4,w20,w2],growTo 63 3,growTo 69 3,growTo 72 3,jumpTo 69 [w0,w1,w2,w134]]⟩,
  ⟨[w8,w10,w14,w6,w12], .coll (pairList [1,2,4,3,13,15,14,24,26,25,35,37,36,46,47,57,67]) [jumpTo 0 [w0,w3,w4,w61,w101,[0,1,1,1,0,1]],jumpTo 0 [w0,w3,w61,w4,w101,[0,1,1,1,0,1]],jumpTo 0 [w0,w3,[1,0,0,-1,1],w59,w101,[0,1,1,1,0,1]],jumpTo 0 [w0,w3,[-1,0,1,0,1,1],w51,w101,[0,1,1,1,0,1]]]⟩,
  ⟨[w8,w10,w14,w6], .coll (pairList [1,2,4,3,13,15,14,24,26,25,35,36,46,47,56,57,67]) [jumpTo 4 [w0,w3,w4,w61,w101],jumpTo 4 [w0,w3,w61,w4,w101],jumpTo 4 [w0,w3,[1,0,0,-1,1],w59,w101],growTo 74 4]⟩,
  ⟨[w8,w10,w14,w12], .coll (pairList [1,2,3,12,13,15,14,24,26,25,35,37,36,46,47,57,67]) [jumpTo 74 [w0,w1,w2,w4,w3],jumpTo 60 [w0,w1,w4,w59,w139],jumpTo 60 [w0,w1,w59,w4,[-1,0,1,1,1]],jumpTo 60 [w0,w1,w52,[-1,0,1,1,1],w4]]⟩,
  ⟨[w8,w10,w14], .coll (pairList [1,2,3,12,13,15,14,24,26,25,35,36,46,47,56,57,67]) [growTo 75 3,jumpTo 63 [w0,w1,w4,w59],jumpTo 63 [w0,w1,w59,w4],growTo 76 3]⟩,
  ⟨[w8,w10,w12,w13,w68,w50], .ray [3,2,1,2,1,1,1] [1,1,1,1,1,1] [[-3,1,1,1,-1,2],[0,-1,-1,-1,1,1],[0,1,1,1,-1,2],[0,2,-1,-1,1,1],[0,-1,-1,2,1,1],[0,2,2,-1,1,1]] (pairList [1,2,3,12,13,6,23,15,24,34,35,36,45,46,56,57,67])⟩,
  ⟨[w8,w10,w12,w13,w68,w16], .ray [2,2,1,2,1,1,1] [1,1,1,1,1,1] [[-2,0,0,0,0,2],[0,-1,-1,-1,1,1],[0,0,0,0,0,2],[0,1,-1,-1,1,1],[0,-1,-1,1,1,1],[0,1,1,-1,1,1]] []⟩,
  ⟨[w8,w10,w12,w13,w68], .coll (pairList [1,2,3,4,12,13,15,14,16,25,26,36,37,46,47,57,67]) [jumpTo 34 [w0,w4,w1,w3,w2,w5],growTo 78 5,growTo 79 5,.farkas [-1,1,-1,-1,0,1],.farkas [-1,0,1,0,-1,1]]⟩,
  ⟨[w8,w10,w12,w13], .coll (pairList [1,2,3,12,13,15,14,24,25,35,36,37,45,46,47,57,67]) [jumpTo 35 [w0,w4,w1,w3,w2],jumpTo 60 [w0,w1,w4,w3,w134],jumpTo 60 [w0,w1,w45,w3,[1,0,1,1,-1]],growTo 80 4,jumpTo 60 [w0,w1,w44,w3,w4]]⟩,
  ⟨[w8,w10,w12], .coll (pairList [1,2,3,12,13,15,14,24,26,25,35,36,37,46,47,57,67]) [jumpTo 37 [w0,w4,w1,w2],jumpTo 69 [w0,w1,w4,w134],growTo 81 3,jumpTo 69 [w0,w1,w44,w4]]⟩,
  ⟨[w8,w10], .coll (pairList [1,2,3,12,13,15,14,24,25,35,36,45,46,47,56,57,67]) [jumpTo 38 [w0,w4,w1],growTo 73 2,growTo 77 2,growTo 82 2]⟩,
  ⟨[w8,w14,w11,w18,w50,w142], .ray [3,1,2,1,1,1,1] [1,1,1,1,1,1] [[-2,-1,-1,0,1,1],[-1,1,1,0,2,-1],[1,-1,-1,0,1,1],[-2,-1,2,0,1,1],[1,2,-1,0,1,1],[1,-1,-1,3,1,1]] []⟩,
  ⟨[w8,w14,w11,w18,w50], .coll (pairList [1,2,3,5,4,13,14,15,25,26,34,35,36,37,47,57,67]) [jumpTo 54 [w0,w106,w2,w176,w5,[1,1,1,-1,1,-1]],.farkas w159,.farkas w177,.farkas w47,.farkas w54,jumpTo 54 [w0,w4,w2,w20,w5,w100],growTo 84 5,jumpTo 54 [w0,w35,w2,w4,w5,w30]]⟩,
  ⟨[w8,w14,w11,w18,w16,w142], .ray [1,1,2,1,1,1,1] [1,1,1,1,1,1] [w31,[-1,1,1,0,2,-1],w3,w118,w82,w40] []⟩,
  ⟨[w8,w14,w11,w18,w16,[0,0,-1,0,1,1,1]], .ray [1,1,3,1,1,1,1] [1,1,1,1,1,1] [w31,[-1,1,1,1,3,-1],w3,w118,w82,w40] []⟩,
  ⟨[w8,w14,w11,w18,w16], .coll (pairList [1,2,3,12,13,14,24,25,26,27,34,35,36,37,47,57,67]) [jumpTo 0 [w0,w4,w5,w2,[-1,0,1,1,0,1],[-1,1,1,0,1,1]],jumpTo 0 [w0,w159,w5,w2,w73,[1,2,1,-1,1]],growTo 86 5,jumpTo 0 [w0,w143,w5,w2,w89,[1,1,0,0,1]],growTo 87 5,jumpTo 86 [w0,w1,w2,w3,w5,[1,-1,0,1,-1]],jumpTo 0 [w0,w132,w5,w2,[1,0,1,1,-1],w73]]⟩,
  ⟨[w8,w14,w11,w18,w142,w194], .ray [4,1,2,1,1,1,1] [1,1,1,1,1,1] [[-2,-1,-2,0,1,1],[0,2,0,0,-2,2],[2,-1,-2,0,1,1],[-2,-1,2,0,1,1],[2,3,-2,0,1,1],[2,-1,-2,4,1,1]] (pairList [1,2,3,4,12,6,13,23,24,25,34,35,45,46,56,57,67])⟩,
  ⟨[w8,w14,w11,w18,w142], .coll (pairList [1,2,3,4,5,12,13,14,15,16,26,27,36,37,47,57,67]) [jumpTo 39 [w0,w4,w1,w2,w3,[1,0,-1,0,0,1]],jumpTo 84 [w0,w1,w2,w3,w4,w5],jumpTo 86 [w0,w1,w2,w3,w4,w5],growTo 89 5,jumpTo 39 [w0,w48,w1,w2,w3,w4],jumpTo 86 [w0,w1,w2,w3,w44,w5],.farkas [-1,1,-1,-1,1,1]]⟩,
  ⟨[w8,w14,w11,w18], .coll (pairList [1,2,3,4,12,13,14,24,25,26,34,35,36,37,47,57,67]) [jumpTo 40 [w0,w4,w1,w2,w3],growTo 85 4,growTo 88 4,jumpTo 60 [w0,w4,w2,w20,w3],growTo 90 4,jumpTo 60 [w0,w35,w2,w4,w3]]⟩,
  ⟨[w8,w14,w11,w34,w142,w50], .ray [3,1,2,1,1,1,2] [1,1,1,1,1,1] [[-2,-1,-1,0,1,1],[-1,1,1,0,-1,2],[1,-1,-1,0,1,1],[-2,-1,2,0,1,1],[1,2,-1,0,1,1],[-1,-2,1,3,2,2]] (pairList [1,2,3,12,5,13,23,24,25,34,35,45,46,56,47,57,67])⟩,
  ⟨[w8,w14,w11,w34,w142,w16], .ray [1,1,2,1,1,1,2] [1,1,1,1,1,1] [w47,[-1,1,1,0,-1,2],w5,w143,w87,[-1,0,1,1,0,2]] []⟩,
  ⟨[w8,w14,w11,w34,w142], .coll (pairList [1,2,3,4,12,13,14,24,25,34,35,36,46,47,56,57,67]) [jumpTo 41 [w0,w4,w1,w2,w3,w96],growTo 92 5,growTo 93 5,.farkas w78,.farkas w38]⟩,
  ⟨[w8,w14,w11,w34], .coll (pairList [1,2,3,12,13,14,24,25,26,34,35,36,46,47,37,57,67]) [jumpTo 42 [w0,w4,w1,w2,w3],jumpTo 62 [w0,w4,w2,w20,w3],growTo 94 4,jumpTo 62 [w0,w35,w2,w4,w3],.farkas w72]⟩,
  ⟨[w8,w14,w11], .coll (pairList [1,2,3,12,13,14,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 43 [w0,w4,w1,w2],jumpTo 63 [w0,w4,w2,w20],growTo 91 3,growTo 95 3,jumpTo 91 [w0,w1,w2,w134]]⟩,
  ⟨[w8,w14,w13,w18,w140,w50], .ray [2,1,1,1,2,1,1] [1,1,1,1,1,1] [[-2,-1,1,0,0,1],[0,1,-1,0,0,1],w110,[-2,0,0,0,2,2],w153,[0,-1,1,2,0,1]] []⟩,
  ⟨[w8,w14,w13,w18,w140], .coll (pairList [1,2,3,4,12,13,14,24,25,15,26,36,46,47,56,57,67]) [jumpTo 15 [w0,w4,w49,w2,w5,w40],growTo 97 5,jumpTo 15 [w0,w62,w4,w2,w5,w40],.farkas w63,.farkas [-1,1,0,1,1,-1]]⟩,
  ⟨[w8,w14,w13,w18], .coll (pairList [1,2,3,12,13,15,14,24,25,34,35,36,46,47,56,57,67]) [jumpTo 21 [w0,w4,w49,w2,w3],jumpTo 60 [w0,w35,w4,w2,w3],growTo 98 4,jumpTo 60 [w0,w4,w20,w2,w3],jumpTo 60 [w0,w182,[-1,1,0,0,1],w2,w3]]⟩,
  ⟨[w8,w14,w13,w34], .coll (pairList [1,2,3,12,13,14,24,25,27,34,26,36,46,47,37,57,67]) [jumpTo 22 [w0,w4,w49,w2,w3],jumpTo 62 [w0,w4,w20,w2,w3],.farkas w72,.farkas w183,jumpTo 62 [w0,w38,w158,w2,w3],.farkas w60,.farkas w38]⟩,
  ⟨[w8,w14,w13,w12,w128,w50], .ray [2,1,1,1,2,1,2] [1,1,1,1,1,1] [[-2,-1,1,0,0,1],[0,1,-1,0,0,1],w110,[0,0,0,-2,2,2],w153,[0,0,0,0,2,2]] []⟩,
  ⟨[w8,w14,w13,w12,w128], .coll (pairList [1,2,3,4,12,13,14,24,25,15,26,37,36,27,47,57,67]) [jumpTo 16 [w0,w4,w49,w2,[0,1,0,0,-1,1],w5],growTo 101 5,jumpTo 16 [w0,w62,w4,w2,[0,1,0,0,-1,1],w5],.farkas [1,-1,-1,1,1,-1],.farkas w48]⟩,
  ⟨[w8,w14,w13,w12], .coll (pairList [1,2,3,12,13,14,24,25,27,34,26,37,36,46,47,57,67]) [jumpTo 23 [w0,w4,w49,w2,w3],jumpTo 60 [w0,w4,w20,w2,w154],.farkas w72,jumpTo 60 [w0,w38,w158,w2,w62],growTo 102 4,.farkas w60,jumpTo 60 [w0,w160,w52,w2,w4]]⟩,
  ⟨[w8,w14,w13], .coll (pairList [1,2,3,12,13,14,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 24 [w0,w4,w49,w2],jumpTo 63 [w0,w4,w20,w2],growTo 99 3,growTo 100 3,growTo 103 3]⟩,
  ⟨[w8,w14,w12], .coll (pairList [1,2,3,12,13,15,14,24,25,26,35,37,36,46,47,57,67]) [jumpTo 44 [w0,w4,w1,w2],jumpTo 91 [w0,w1,w4,w134],jumpTo 103 [w0,w1,w4,w2],jumpTo 91 [w0,w1,w44,w4]]⟩,
  ⟨[w8,w14], .coll (pairList [1,2,3,12,13,15,14,24,25,26,35,36,46,47,56,57,67]) [jumpTo 45 [w0,w4,w1],growTo 96 2,growTo 104 2,growTo 105 2]⟩,
  ⟨[w8,w12,w11,w50], .coll (pairList [1,2,3,5,4,13,14,15,25,34,35,36,45,46,47,57,67]) [jumpTo 66 [w0,w38,w2,w135,w3],.farkas w111,.farkas w83,.farkas w31,.farkas w54,jumpTo 66 [w0,w4,w2,w135,w3],jumpTo 85 [w0,w4,w2,w135,w3]]⟩,
  ⟨[w8,w12,w11,w16,[-1,-1,0,0,0,1,0],w127], .ray [1,1,2,1,1,2,1] [1,1,1,1,1,1] [w54,[-1,0,1,1,1,-1],w2,w95,w83,w59] []⟩,
  ⟨[w8,w12,w11,w16,[-1,-1,0,0,0,1,0]], .coll (pairList [1,2,3,12,13,16,14,15,25,34,35,36,45,46,47,57,67]) [jumpTo 5 [w0,w4,w3,w2,w47,[-1,-1,1,1,1]],.farkas w195,growTo 108 5,jumpTo 5 [w0,w47,w3,w2,w4,[1,-1,1,1,1,-1]],.farkas w191,.farkas w54,jumpTo 5 [w0,w111,w3,w2,[1,1,0,-1,-1,1],w53],.farkas w195]⟩,
  ⟨[w8,w12,w11,w16], .coll (pairList [1,2,3,6,12,4,16,5,15,25,26,27,36,37,47,57,67]) [jumpTo 11 [w0,w4,w3,w2,w135],.farkas w72,jumpTo 88 [w0,w38,w2,w135,w3],growTo 109 4,.farkas w38,jumpTo 88 [w0,w92,w2,w135,w3],.farkas w72,jumpTo 11 [w0,[-1,-1,1,1,1],w3,w2,w135]]⟩,
  ⟨[w8,w12,w11], .coll (pairList [1,2,3,4,12,13,14,24,25,34,35,36,45,46,47,57,67]) [jumpTo 48 [w0,w4,w1,w2],growTo 107 3,growTo 110 3,jumpTo 69 [w0,w4,w2,w135],jumpTo 91 [w0,w4,w2,w135]]⟩,
  ⟨[w8,w12,w13,w68], .coll (pairList [1,2,12,13,15,14,24,25,27,34,26,36,37,46,47,57,67]) [.farkas w141,.farkas [-1,1,-1,1,1],jumpTo 80 [w0,w4,w1,w2,w3],.farkas [1,0,-1,-1],jumpTo 80 [w0,w67,w1,w2,w3],.farkas w156,.farkas w60,.farkas w31]⟩,
  ⟨[w8,w12,w13,w18,w50], .coll (pairList [1,2,3,5,4,13,14,15,25,16,26,36,27,37,47,57,67]) [jumpTo 54 [w0,w106,w102,w2,w5,w40],.farkas w120,.farkas w47,jumpTo 54 [w0,[-1,1,-1,1,1],w102,w2,w5,w40],jumpTo 54 [w0,w67,w102,w2,w5,w40]]⟩,
  ⟨[w8,w12,w13,w18,w16], .coll (pairList [1,2,3,6,12,4,5,15,25,16,26,36,27,37,47,57,67]) [jumpTo 0 [w0,w4,w5,w102,w144,[0,1,0,1,1]],.farkas w175,jumpTo 0 [w0,w60,w5,w102,w144,[0,1,0,1,1]],jumpTo 108 [w0,w1,w102,w5,w4,w144],.farkas w106,.farkas w48,jumpTo 0 [w0,[1,-1,0,-1,0,1],w5,w102,w144,[0,1,0,1,1]],jumpTo 0 [w0,w132,w5,w102,w144,[0,1,0,1,1]]]⟩,
  ⟨[w8,w12,w13,w18], .coll (pairList [1,2,3,4,12,13,14,15,25,16,26,36,27,37,47,57,67]) [jumpTo 50 [w0,w4,w1,w2,w3],growTo 113 4,growTo 114 4,jumpTo 60 [w0,[-1,1,-1,1,1],w102,w2,w3],jumpTo 60 [w0,w67,w102,w2,w3]]⟩,
  ⟨[w8,w12,w13], .coll (pairList [1,2,3,12,13,14,24,25,34,35,36,37,45,46,47,57,67]) [jumpTo 51 [w0,w4,w1,w2],jumpTo 81 [w0,w4,w1,w2],jumpTo 103 [w0,w4,w2,w1],growTo 112 3,growTo 115 3]⟩,
  ⟨[w8,w12], .coll (pairList [1,2,3,12,13,15,14,24,25,26,35,36,37,46,47,57,67]) [jumpTo 52 [w0,w4,w1],growTo 111 2,growTo 116 2,jumpTo 111 [w0,w1,[1,1,-1]]]⟩,
  ⟨[w8], .coll (pairList [1,2,3,12,13,14,24,25,34,35,36,45,46,47,56,57,67]) [growTo 53 1,growTo 83 1,growTo 106 1,growTo 117 1]⟩,
  ⟨[w10,w6,w16,w13,w121,w173], .ray [1,2,1,1,1,1,1] [1,1,1,1,1,1] [w45,w0,w1,w24,w81,[0,0,1,-1,0,1]] []⟩,
  ⟨[w10,w6,w16,w13,w121,w128], .ray [1,2,1,1,1,1,2] [1,1,1,1,1,1] [w45,w0,w1,w24,w81,w153] []⟩,
  ⟨[w10,w6,w16,w13,w121,w220], .ray [1,2,1,1,1,1,3] [1,1,1,1,1,1] [w45,w0,w1,w24,w81,[1,2,1,0,0,1]] []⟩,
  ⟨[w10,w6,w16,w13,w121], .coll (pairList [1,2,3,4,5,15,16,27,25,26,37,36,46,47,56,57,67]) [.farkas [-1,-1,1,-1,1,1],jumpTo 119 [w0,w1,w2,w3,w5,w154],growTo 120 5,growTo 121 5,jumpTo 119 [w0,w1,w2,w3,w5,w30],jumpTo 120 [w0,w1,w2,w3,w5,w24],jumpTo 119 [w0,w1,w2,w3,w5,w100]]⟩,
  ⟨[w10,w6,w16,w13,w18,[0,-1,0,1,1,1,0]], .ray [1,3,1,1,1,1,1] [1,1,1,1,1,1] [[1,2,1,1,0,-1],w0,w1,w24,w81,w117] []⟩,
  ⟨[w10,w6,w16,w13,w18,[0,-1,0,1,1,1,1]], .ray [1,4,1,1,1,1,1] [1,1,1,1,1,1] [[1,2,2,1,1,-1],w0,w1,w24,w81,w117] []⟩,
  ⟨[w10,w6,w16,w13,w18], .coll (pairList [1,2,3,13,14,15,16,17,23,24,25,26,27,37,47,57,67]) [jumpTo 0 [w4,w1,w2,w20,w100,w90],jumpTo 119 [w0,w1,w2,w3,w4,w99],jumpTo 0 [w35,w1,w2,w4,w30,[1,-1,-1,1,1,1]],growTo 123 5,jumpTo 119 [w0,w1,w2,w3,w160,w99],jumpTo 0 [w160,w1,w2,w52,w24,[1,0,-1,1,0,1]],growTo 124 5,jumpTo 123 [w0,w1,w2,w3,w5,w106],jumpTo 119 [w0,w1,w2,w3,w184,w99],jumpTo 0 [w106,w1,w2,w176,[1,1,1,-1,1,-1],w30]]⟩,
  ⟨[w10,w6,w16,w13,w34,[0,-1,0,1,1,1,0]], .ray [1,3,1,1,1,1,2] [1,1,1,1,1,1] [[1,2,1,1,0,-1],w0,w1,w24,w81,[1,1,1,0,1]] []⟩,
  ⟨[w10,w6,w16,w13,w34], .coll (pairList [1,2,3,13,14,15,16,23,24,25,26,36,27,47,37,57,67]) [jumpTo 1 [w4,w1,w2,w20,w100,[1,1,1,-1,1,1]],jumpTo 120 [w0,w1,w2,w3,w4,w87],jumpTo 1 [w35,w1,w2,w4,w30,w90],growTo 126 5,jumpTo 120 [w0,w1,w2,w3,w160,w87],jumpTo 1 [w160,w1,w2,w52,w24,w172],.farkas [1,-1,0,-1,0,-1]]⟩,
  ⟨[w10,w6,w16,w13], .coll (pairList [1,2,3,13,14,15,23,24,25,26,37,36,46,47,56,57,67]) [jumpTo 4 [w4,w1,w2,w20,w100],growTo 122 4,jumpTo 4 [w35,w1,w2,w4,w30],growTo 125 4,growTo 127 4,jumpTo 125 [w0,w1,w2,w3,w20]]⟩,
  ⟨[w10,w6,w16,w71,w18,[-1,-1,0,1,1,1,0]], .ray [1,3,1,1,1,2,1] [1,1,1,1,1,1] [[1,2,2,1,0,-1],w0,w1,w24,w101,w117] []⟩,
  ⟨[w10,w6,w16,w71,w18,[-1,-1,0,0,1,1,0]], .ray [1,2,1,1,1,2,1] [1,1,1,1,1,1] [[1,2,1,1,0,-1],w0,w1,w24,w101,w117] []⟩,
  ⟨[w10,w6,w16,w71,w18], .coll (pairList [1,2,6,3,4,5,15,23,24,25,35,36,26,37,47,57,67]) [.farkas [1,0,-1,0,-1],growTo 129 5,growTo 130 5,jumpTo 5 [[1,0,-1,0,-1],w1,w2,w157,w67,w130],.farkas w83,.farkas w54,jumpTo 5 [[1,-1,-1],w1,w2,w60,[1,-1,-1,0,1],w130],.farkas [-1,1,1],jumpTo 130 [w0,w1,w2,w3,w5,[1,0,1,0,1]],jumpTo 5 [w35,w1,w2,w4,w138,w130],.farkas w72]⟩,
  ⟨[w10,w6,w16,w71,w34,w121], .ray [1,2,1,1,1,2,2] [1,1,1,1,1,1] [[1,1,1,0,0,-1],w0,w1,w24,w101,[1,1,1,0,1]] []⟩,
  ⟨[w10,w6,w16,w71,w34], .coll (pairList [1,2,3,13,14,15,23,24,25,35,36,26,46,47,37,57,67]) [jumpTo 6 [w4,w1,w2,w20,w30,w87],growTo 132 5,jumpTo 6 [w35,w1,w2,w4,w138,w87],.farkas w183,.farkas w190]⟩,
  ⟨[w10,w6,w16,w71], .coll (pairList [1,2,3,13,14,23,24,25,35,36,37,26,46,47,56,57,67]) [jumpTo 8 [w4,w1,w2,w20,w30],growTo 131 4,growTo 133 4,.farkas w72,jumpTo 131 [w0,w1,w2,w3,w20]]⟩,
  ⟨[w10,w6,w16,w12,w121,[0,-1,-1,-1,0,1,1]], .ray [1,2,1,1,1,3,1] [1,1,1,1,1,1] [w45,w0,w1,w24,[0,1,2,-1,-1,1],w119] []⟩,
  ⟨[w10,w6,w16,w12,w121], .coll (pairList [1,2,3,4,14,17,15,24,26,25,35,27,45,37,47,57,67]) [.farkas [1,-1,-1,1,-1,-1],.farkas [-1,0,1,-1,1,1],jumpTo 119 [w0,w1,w2,[1,0,-1,1,-1,-1],w5,w51],jumpTo 130 [w0,w1,w2,w155,w109,w69],growTo 135 5,.farkas [-1,0,1,-1,0,1],jumpTo 119 [w0,w1,w2,w4,w5,w100],jumpTo 130 [w0,w1,w2,w4,w109,[1,0,1,0,0,1]],.farkas [1,-1,0,0,-1],jumpTo 119 [w0,w1,w2,[1,-1,-1,1,-1],w5,w4],.farkas [1,-1,-1,1,-1]]⟩,
  ⟨[w10,w6,w16,w12], .coll (pairList [1,2,3,13,14,15,23,24,26,25,35,36,45,46,47,57,67]) [jumpTo 11 [w4,w1,w2,w20,w109],growTo 136 4,jumpTo 11 [w35,w1,w2,w4,w109],jumpTo 125 [w0,w1,w2,w4,w109],jumpTo 131 [w0,w1,w2,w4,w109],jumpTo 125 [w0,w1,w2,w49,w109]]⟩,
  ⟨[w10,w6,w16], .coll (pairList [1,2,3,13,14,23,24,26,25,35,36,45,46,47,56,57,67]) [jumpTo 14 [w4,w1,w2,w20],growTo 128 3,growTo 134 3,jumpTo 128 [w0,w1,w2,w49],growTo 137 3]⟩,
  ⟨[w10,w6,w11,w13,w145,w68], .ray [1,1,1,2,1,1,1] [1,1,1,1,1,1] [[1,1,-1],w0,w133,w24,w81,[1,0,-1,-1,1,1]] []⟩,
  ⟨[w10,w6,w11,w13,w145,w18], .ray [1,1,1,2,1,1,2] [1,1,1,1,1,1] [[1,1,-1],w0,w133,w24,w81,[1,1,-1,0,1,1]] []⟩,
  ⟨[w10,w6,w11,w13,w145,w34], .ray [1,1,1,2,1,1,3] [1,1,1,1,1,1] [[1,1,-1],w0,w133,w24,w81,[2,2,-1,0,1,1]] []⟩,
  ⟨[w10,w6,w11,w13,w145], .coll (pairList [1,2,3,13,14,4,15,25,35,36,37,45,46,47,56,57,67]) [.farkas w63,.farkas [-1,0,1,1,1,-1],growTo 139 5,growTo 140 5,growTo 141 5,jumpTo 139 [w0,w1,w2,w3,w5,[1,0,1,1,1,-1]]]⟩,
  ⟨[w10,w6,w11,w13,w12], .coll (pairList [1,2,4,3,13,14,23,24,25,35,36,37,45,46,47,57,67]) [jumpTo 0 [w35,w1,w4,w2,w40,w108],jumpTo 139 [w0,w1,w2,w3,w4,[-1,0,1,1,1,1]],jumpTo 0 [w4,w1,w20,w2,w40,w108],jumpTo 0 [w111,w1,w118,w2,w40,w108],jumpTo 139 [w0,w1,w2,w3,[-1,0,1,1,1,1],w4],jumpTo 0 [w177,w1,w129,w2,w40,w108]]⟩,
  ⟨[w10,w6,w11,w13], .coll (pairList [1,2,4,3,13,14,23,24,25,35,36,45,46,47,56,57,67]) [jumpTo 4 [w35,w1,w4,w2,w40],growTo 142 4,jumpTo 4 [w4,w1,w20,w2,w40],jumpTo 4 [w111,w1,w118,w2,w40],growTo 143 4]⟩,
  ⟨[w10,w6,w11,w18,w127], .coll (pairList [1,2,3,13,14,17,23,15,16,26,36,27,37,47,56,57,67]) [jumpTo 0 [w4,w1,w20,w2,w5,[1,0,0,-1,1,1]],.farkas w184,jumpTo 0 [w38,w1,w158,w2,w5,[1,0,0,-1,0,1]],jumpTo 140 [w0,w1,w2,[0,0,0,-1,0,1],w69,w3],.farkas [-1,1,0,1,1],.farkas w60,.farkas w51,jumpTo 0 [[1,-1,0,1,-1],w1,w69,w2,w5,w174],.farkas [-1,1,0,0,1],.farkas w31,jumpTo 0 [w146,w1,w45,w2,w5,w105]]⟩,
  ⟨[w10,w6,w11,w18], .coll (pairList [1,2,3,13,14,16,23,15,26,27,25,36,37,47,56,57,67]) [jumpTo 11 [w4,w1,w20,w2,w3],.farkas w60,jumpTo 145 [w0,w1,w2,w3,w24],.farkas w60,jumpTo 11 [[1,-1,0,1,-1],w1,w69,w2,w3],.farkas [-1,-1,0,0,1],.farkas w31,jumpTo 11 [w146,w1,w45,w2,w3]]⟩,
  ⟨[w10,w6,w11,w34,w127], .coll (pairList [1,2,7,3,13,14,23,24,25,35,36,45,46,47,56,57,67]) [.farkas [1,-2,-1,-1,-1,1],.farkas [1,-2,-1,-1,-1,1],.farkas [1,-1,-1,-1,-1],.farkas [1,-1,-1,-1,-1],.farkas [1,0,-1,0,-1,-1],jumpTo 1 [[1,-1,-1,1,-1,-1],w1,w155,w2,w5,w99],jumpTo 141 [w0,w1,w2,[0,0,0,-1,0,1],[1,-1,0,0,-1],w3],.farkas [-1,1,1,0,1,1],.farkas [-1,2,1,-1,1],.farkas [-1,2,1,1,1],jumpTo 1 [w4,w1,w20,w2,w5,w99],jumpTo 1 [w97,w1,[-1,0,1,-1,0,1],w2,w5,w99],.farkas w38]⟩,
  ⟨[w10,w6,w11,w34], .coll (pairList [1,2,3,13,14,16,17,23,15,26,25,36,27,47,37,57,67]) [jumpTo 13 [w4,w1,w20,w2,w3],.farkas w60,jumpTo 147 [w0,w1,w2,w3,w24],.farkas w72,.farkas w72,.farkas w72,jumpTo 13 [[1,-1,0,0,-1],w1,w183,w2,w3],.farkas w60,.farkas [1,-1,0,0,-1]]⟩,
  ⟨[w10,w6,w11,w12,w152,w145], .ray [1,1,1,2,1,2,1] [1,1,1,1,1,1] [[1,1,-1],w0,[1,1,-1,0,0,1],w24,[1,2,-1,0,1],w119] []⟩,
  ⟨[w10,w6,w11,w12,w152], .coll (pairList [1,2,4,3,13,14,23,24,26,25,35,36,37,46,47,57,67]) [jumpTo 5 [w35,w1,w4,w2,w5,w82],growTo 149 5,jumpTo 5 [w4,w1,w20,w2,w5,w82],.farkas w63,jumpTo 5 [w83,w1,w61,w2,w5,w82]]⟩,
  ⟨[w10,w6,w11,w12], .coll (pairList [1,2,3,13,14,16,23,15,26,25,35,36,37,46,47,57,67]) [jumpTo 11 [w4,w1,w20,w2,w83],.farkas w60,jumpTo 143 [w0,w1,w2,w44,w3],growTo 150 4,.farkas w60,jumpTo 143 [w0,w1,w2,w4,w3],jumpTo 11 [w83,w1,w61,w2,w4]]⟩,
  ⟨[w10,w6,w11], .coll (pairList [1,2,3,13,14,23,24,26,25,35,36,37,46,47,56,57,67]) [jumpTo 14 [w4,w1,w20,w2],growTo 144 3,growTo 146 3,growTo 148 3,growTo 151 3]⟩,
  ⟨[w10,w6,w14,w11,w18], .coll (pairList [1,2,3,13,14,16,23,15,26,27,25,36,37,47,56,57,67]) [jumpTo 0 [w4,w1,w45,w3,w119,[2,1,0,1,-1,1]],.farkas w72,jumpTo 0 [w60,w1,w158,w3,w24,[2,1,0,-1,-1,1]],.farkas w38,jumpTo 0 [[1,-1,0,0,1,-1],w1,w48,w3,[1,0,0,1,1,-1],[2,-1,0,1,1,-1]],.farkas w97,.farkas w47,jumpTo 0 [w195,w1,[1,1,1,0,0,-1],w3,[1,1,0,1,1,-1],[2,1,0,1,1,-1]]]⟩,
  ⟨[w10,w6,w14,w11,w34], .coll (pairList [1,2,3,13,14,16,17,23,15,26,25,36,27,47,37,57,67]) [jumpTo 1 [w4,w1,w45,w3,w119,[1,1,0,1,0,1]],.farkas w72,jumpTo 1 [w60,w1,w158,w3,w24,w172],.farkas w146,.farkas w155,.farkas [1,0,0,-1,-1,-1],jumpTo 1 [w190,w1,[1,0,1,0,-1,-1],w3,w63,w89],.farkas w38,.farkas w190]⟩,
  ⟨[w10,w6,w14,w11,w12], .coll (pairList [1,2,3,13,14,16,23,15,26,25,35,37,36,46,47,57,67]) [jumpTo 0 [w4,w1,w45,w3,w119,[1,1,0,1,0,1]],.farkas w72,jumpTo 0 [w60,w1,w158,w3,w24,w172],jumpTo 149 [w0,w1,w3,w5,w4,w62],.farkas w38,jumpTo 0 [w161,w1,w62,w3,w30,w90],jumpTo 0 [w132,w1,w129,w3,[-1,1,0,1,1,1],[-1,1,0,1,1,2]]]⟩,
  ⟨[w10,w6,w14,w11], .coll (pairList [1,2,3,13,14,23,24,26,25,35,37,36,46,47,56,57,67]) [jumpTo 4 [w4,w1,w45,w3,w119],jumpTo 4 [w161,w1,w62,w3,w30],growTo 153 4,growTo 154 4,growTo 155 4]⟩,
  ⟨[w10,w6,w14,w12], .coll (pairList [1,2,4,3,13,14,15,24,26,25,35,37,36,46,47,57,67]) [jumpTo 125 [w0,w1,w4,w49,w61],jumpTo 155 [w0,w1,w2,w4,w3],jumpTo 125 [w0,w1,w62,w4,[-1,1,0,1,1]],jumpTo 125 [w0,w1,w61,[-1,1,0,1,1],w4]]⟩,
  ⟨[w10,w6,w14], .coll (pairList [1,2,4,3,13,14,15,24,26,25,35,36,46,47,56,57,67]) [jumpTo 128 [w0,w1,w4,w49],growTo 156 3,jumpTo 128 [w0,w1,w62,w4],growTo 157 3]⟩,
  ⟨[w10,w6,w12,w13,w68], .coll (pairList [1,2,4,3,13,14,15,16,24,25,26,36,37,46,47,57,67]) [.farkas [1,-1,-1,-1,-1,1],jumpTo 139 [w0,w1,w4,w3,[1,0,1,1,1,-1],w5],jumpTo 34 [w63,w1,w0,w3,w2,w5],jumpTo 139 [w0,w1,w52,w3,[1,1,1,1,0,-1],w5],.farkas [-1,1,0,0,-1,1]]⟩,
  ⟨[w10,w6,w12,w13], .coll (pairList [1,2,4,3,13,14,15,24,25,35,36,37,45,46,47,57,67]) [jumpTo 125 [w0,w1,w4,w3,w59],jumpTo 143 [w0,w1,w4,w3,w2],jumpTo 125 [w0,w1,w118,w3,[1,1,0,1,-1]],growTo 159 4,jumpTo 125 [w0,w1,w59,w3,w4]]⟩,
  ⟨[w10,w6,w12], .coll (pairList [1,2,4,3,13,14,15,24,26,25,35,36,37,46,47,57,67]) [jumpTo 137 [w0,w1,w4,w2],jumpTo 151 [w0,w1,w4,w2],growTo 160 3,jumpTo 137 [w0,w1,w59,w2]]⟩,
  ⟨[w10,w6], .coll (pairList [1,2,4,3,13,14,15,24,25,35,36,45,46,47,56,57,67]) [growTo 138 2,growTo 152 2,growTo 158 2,growTo 161 2]⟩,
  ⟨[w10,w14,w13,w18,w50,w121], .ray [2,2,1,1,1,1,1] [1,1,1,1,1,1] [[2,0,0,0,2,-2],w102,[0,-1,1,0,1],[2,1,-1,0,1],[0,1,1,0,1],[0,-1,1,2,1]] []⟩,
  ⟨[w10,w14,w13,w18,w50,[0,-1,0,1,1,1,0]], .ray [2,3,1,1,1,1,1] [1,1,1,1,1,1] [[2,1,1,0,3,-2],w102,[0,-1,1,0,1],[2,1,-1,0,1],[0,1,1,0,1],[0,-1,1,2,1]] []⟩,
  ⟨[w10,w14,w13,w18,w50], .coll (pairList [1,2,3,12,13,14,15,16,23,24,25,26,27,37,47,57,67]) [.farkas w143,jumpTo 54 [w4,w0,w20,w2,w5,w40],growTo 163 5,jumpTo 54 [w35,w0,w4,w2,w5,w40],growTo 164 5,jumpTo 163 [w0,w1,w2,w3,w5,w67],jumpTo 54 [w67,w0,w44,w2,w5,w40]]⟩,
  ⟨[w10,w14,w13,w18,w162,w194], .ray [3,2,1,1,1,1,1] [1,1,1,1,1,1] [[1,2,1,0,-3,2],[-1,1,-1,0,0,1],[-1,-2,2,0,0,1],[2,1,-1,0,0,1],[-1,1,2,0,0,1],[-1,-2,2,3,0,1]] []⟩,
  ⟨[w10,w14,w13,w18,w162], .coll (pairList [1,2,3,4,5,12,13,14,15,16,17,26,27,37,47,57,67]) [jumpTo 119 [w0,w4,w49,w2,w131,w40],jumpTo 163 [w0,w1,w2,w3,w4,w131],jumpTo 119 [w0,w62,w4,w2,w131,w40],growTo 166 5,jumpTo 163 [w0,w1,w2,w3,w92,w131],jumpTo 119 [w0,w92,w35,w2,w131,w40],.farkas w179]⟩,
  ⟨[w10,w14,w13,w18], .coll (pairList [1,2,3,4,12,13,14,15,16,24,25,26,27,37,47,57,67]) [jumpTo 125 [w0,w4,w49,w2,w3],growTo 165 4,jumpTo 125 [w0,w62,w4,w2,w3],jumpTo 60 [w35,w0,w4,w2,w3],growTo 167 4,jumpTo 60 [w67,w0,w44,w2,w3]]⟩,
  ⟨[w10,w14,w13,w34,w162,w50], .ray [2,2,1,1,1,1,2] [1,1,1,1,1,1] [[2,2,0,0,-2,2],[0,1,-1,0,0,1],w110,[2,1,-1,0,0,1],w153,[2,0,0,2,0,2]] []⟩,
  ⟨[w10,w14,w13,w34,w162], .coll (pairList [1,2,3,4,12,13,14,15,16,25,26,36,27,47,37,57,67]) [jumpTo 120 [w0,w4,w49,w2,w131,w82],growTo 169 5,jumpTo 120 [w0,w62,w4,w2,w131,w82],.farkas w159,.farkas [1,-1,1,0,-1]]⟩,
  ⟨[w10,w14,w13,w34], .coll (pairList [1,2,3,12,13,14,15,16,24,25,26,36,27,47,37,57,67]) [jumpTo 127 [w0,w4,w49,w2,w3],jumpTo 62 [w35,w0,w4,w2,w3],growTo 170 4,jumpTo 62 [w67,w0,w44,w2,w3],.farkas [1,-1,1,0,-1]]⟩,
  ⟨[w10,w14,w13], .coll (pairList [1,2,3,12,13,14,15,24,25,26,37,36,46,47,56,57,67]) [jumpTo 128 [w0,w4,w49,w2],jumpTo 63 [w35,w0,w4,w2],growTo 168 3,growTo 171 3,jumpTo 168 [w0,w1,w2,w20]]⟩,
  ⟨[w10,w14,w12,w11], .coll (pairList [1,2,3,12,13,14,23,24,26,25,35,37,36,46,47,57,67]) [jumpTo 155 [w0,w4,w1,w3,w2],jumpTo 60 [w4,w0,w3,w45,w83],jumpTo 60 [[1,-1,-1,0,1],w0,w3,w4,w59],jumpTo 60 [w83,w0,w3,w59,w4]]⟩,
  ⟨[w10,w14,w12], .coll (pairList [1,2,3,12,13,14,15,24,26,25,35,37,36,46,47,57,67]) [jumpTo 157 [w0,w4,w1,w2],growTo 173 3,jumpTo 168 [w0,w1,w4,w59],jumpTo 168 [w0,w1,w59,w4]]⟩,
  ⟨[w10,w14], .coll (pairList [1,2,3,12,13,14,23,24,26,25,35,36,46,47,56,57,67]) [jumpTo 158 [w0,w4,w1],jumpTo 77 [w4,w0,w1],growTo 172 2,growTo 174 2]⟩,
  ⟨[w10,w12,w13,w11,w68,w50], .ray [3,1,1,2,1,1,1] [1,1,1,1,1,1] [[2,-1,-1,-3,1,1],w107,[1,1,1,0,-1,2],[2,-1,-1,0,1,1],[-1,-1,2,0,1,1],[2,2,-1,0,1,1]] []⟩,
  ⟨[w10,w12,w13,w11,w68,w16], .ray [2,1,1,2,1,1,1] [1,1,1,1,1,1] [[1,-1,-1,-2,1,1],w107,[0,0,0,0,0,2],[1,-1,-1,0,1,1],[-1,-1,1,0,1,1],[1,1,-1,0,1,1]] []⟩,
  ⟨[w10,w12,w13,w11,w68], .coll (pairList [1,2,3,4,12,13,14,23,24,25,26,36,37,46,47,57,67]) [jumpTo 139 [w0,w4,w3,w2,[1,0,1,1,1,-1],w5],growTo 176 5,growTo 177 5,jumpTo 139 [w0,[1,0,-1,-1,-1,1],w3,w2,w4,w5],.farkas [1,1,-1,-1,-1,1],.farkas w192]⟩,
  ⟨[w10,w12,w13,w11], .coll (pairList [1,2,3,12,13,14,23,24,25,35,36,37,45,46,47,57,67]) [jumpTo 143 [w0,w4,w3,w2,w1],jumpTo 60 [w4,w0,w3,w2,w118],jumpTo 60 [w111,w0,w3,w2,w20],growTo 178 4,jumpTo 60 [w118,w0,w3,w2,w4]]⟩,
  ⟨[w10,w12,w13,w68], .coll (pairList [1,2,3,12,13,14,15,16,24,25,26,36,37,46,47,57,67]) [jumpTo 159 [w0,w4,w1,w2,w3],jumpTo 178 [w0,w1,w2,w4,w3],jumpTo 80 [w69,w0,w1,w2,w3],jumpTo 178 [w0,w1,w2,w44,w3],.farkas [-1,1,0,-1,1]]⟩,
  ⟨[w10,w12,w13], .coll (pairList [1,2,3,12,13,14,15,24,25,35,36,37,45,46,47,57,67]) [jumpTo 160 [w0,w4,w1,w2],growTo 179 3,jumpTo 168 [w0,w4,w2,w20],growTo 180 3,jumpTo 168 [w0,w35,w2,w4]]⟩,
  ⟨[w10,w12,w18,w71,w50,w121], .ray [2,2,1,1,1,2,1] [1,1,1,1,1,1] [[2,0,0,0,2,-2],w180,w133,[1,-1,1,0,1],[0,0,0,2,2],[1,1,1,0,1]] []⟩,
  ⟨[w10,w12,w18,w71,w50], .coll (pairList [1,2,3,12,13,14,15,23,24,25,35,36,26,37,47,57,67]) [.farkas [-1,0,-1,1,0,1],jumpTo 64 [w4,w0,w49,w2,w5,w30],growTo 182 5,jumpTo 64 [w62,w0,w4,w2,w5,w154],.farkas w160]⟩,
  ⟨[w10,w12,w18,w71], .coll (pairList [1,2,3,4,12,13,14,15,24,25,35,36,26,37,47,57,67]) [jumpTo 131 [w0,w4,w20,w3,w2],growTo 183 4,jumpTo 131 [w0,w35,w4,w3,w2],jumpTo 68 [w62,w0,w4,w2,w3],.farkas w146]⟩,
  ⟨[w10,w12,w18], .coll (pairList [1,2,3,12,13,14,23,24,26,25,35,36,45,46,47,57,67]) [jumpTo 137 [w0,w4,w20,w1],jumpTo 69 [w4,w0,w49,w2],jumpTo 168 [w0,w35,w4,w2],growTo 184 3,jumpTo 168 [w0,w4,w20,w2]]⟩,
  ⟨[w10,w12], .coll (pairList [1,2,3,12,13,14,23,24,26,25,35,36,37,46,47,57,67]) [jumpTo 161 [w0,w4,w1],jumpTo 82 [w4,w0,w1],growTo 181 2,growTo 185 2]⟩,
  ⟨[w10], .coll (pairList [1,2,3,12,13,14,23,24,25,35,36,45,46,47,56,57,67]) [growTo 162 1,jumpTo 83 [w4,w0],growTo 175 1,growTo 186 1]⟩,
  ⟨[w14,w6,w16,w18,[0,-1,0,0,0,1,1],w127], .ray [1,2,1,1,2,1,1] [1,1,1,1,1,1] [[1,0,2,1,-1],w0,w1,[0,1,1,1,-1,1],w53,[0,0,1,1]] []⟩,
  ⟨[w14,w6,w16,w18,[0,-1,0,0,0,1,1]], .coll (pairList [1,2,3,13,14,16,23,24,25,34,26,36,46,47,56,57,67]) [.farkas [-1,-1,0,0,-1,1],.farkas w195,jumpTo 119 [[1,0,-1,1,1,-1],w1,w2,w77,w92,w144],.farkas w191,growTo 188 5,jumpTo 119 [w4,w1,w2,w77,[1,-1,1,-1,-1,1],w144],.farkas [1,-1,1,-1],jumpTo 119 [w182,w1,w2,w77,w97,w144]]⟩,
  ⟨[w14,w6,w16,w18], .coll (pairList [1,2,5,3,4,14,15,16,17,25,26,27,37,47,56,57,67]) [jumpTo 125 [w67,w1,w2,w77,w3],jumpTo 21 [w92,w1,w2,w77,w3],growTo 189 4,jumpTo 21 [w38,w1,w2,w77,w3],.farkas w76,.farkas w76,.farkas w31,jumpTo 125 [w182,w1,w2,w77,w3]]⟩,
  ⟨[w14,w6,w16,w34], .coll (pairList [1,2,3,13,14,23,24,25,27,34,26,36,46,47,37,57,67]) [jumpTo 22 [w4,w1,w2,w77,w3],jumpTo 127 [w4,w1,w2,w77,w3],.farkas [1,-1,1,-1,-1],.farkas w183,jumpTo 127 [w38,w1,w2,w77,w3],.farkas [1,-1,1,-1],.farkas w38]⟩,
  ⟨[w14,w6,w16,w12,w128,[-1,-1,0,1,1,0,0]], .ray [1,2,1,1,2,1,2] [1,1,1,1,1,1] [[0,1,2,-1,1,-1],w0,w1,w109,w53,[0,1,1,0,1]] []⟩,
  ⟨[w14,w6,w16,w12,w128], .coll (pairList [1,2,5,3,4,14,23,24,25,34,35,37,36,46,47,57,67]) [.farkas [1,0,-1,-1,1,-1],growTo 192 5,jumpTo 16 [[1,0,-1,0,1,-1],w1,w2,w77,w67,w5],.farkas [-1,0,0,1,-1,1],.farkas w54,jumpTo 16 [w4,w1,w2,w77,[1,0,0,0,-1,1],w5],.farkas [1,0,0,-1,1,-1],.farkas [1,0,-1,0,0,-1]]⟩,
  ⟨[w14,w6,w16,w12], .coll (pairList [1,2,3,13,14,23,24,25,27,34,26,37,36,46,47,57,67]) [jumpTo 23 [w4,w1,w2,w77,w3],jumpTo 125 [w4,w1,w2,w77,w154],.farkas [1,-1,1,-1,-1],jumpTo 125 [w38,w1,w2,w77,w62],growTo 193 4,.farkas [1,-1,1,-1],jumpTo 125 [w160,w1,w2,w77,w4]]⟩,
  ⟨[w14,w6,w16], .coll (pairList [1,2,3,13,14,23,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 24 [w4,w1,w2,w77],jumpTo 128 [w4,w1,w2,w77],growTo 190 3,growTo 191 3,growTo 194 3]⟩,
  ⟨[w14,w6,w11,w18,w173], .coll (pairList [1,2,3,4,14,17,5,15,25,16,26,27,37,47,56,57,67]) [jumpTo 188 [w0,w1,w196,w3,w4,w197],jumpTo 0 [w38,w1,w196,w2,w197,[1,0,0,0,-1,1]],.farkas w91,jumpTo 0 [[-1,-1,1,1,-1,1],w1,w196,w2,w197,[-1,-1,1,1,-1,2]],jumpTo 0 [w92,w1,w196,w2,w197,w174],.farkas w47,.farkas w31,jumpTo 0 [w146,w1,w196,w2,w197,[1,0,0,1,-1,1]]]⟩,
  ⟨[w14,w6,w11,w18], .coll (pairList [1,2,3,13,14,16,23,15,25,26,27,36,37,47,56,57,67]) [jumpTo 40 [w4,w1,w0,w2,w3],.farkas [1,-1,0,-1],jumpTo 40 [w92,w1,w0,w2,w3],.farkas w60,jumpTo 196 [w0,w1,w2,w3,w24],.farkas w31,.farkas w31,jumpTo 40 [w146,w1,w0,w2,w3]]⟩,
  ⟨[w14,w6,w11,w34,[0,-1,-1,-1,0,1,1]], .coll (pairList [1,2,3,4,14,5,15,25,27,16,26,36,46,47,37,57,67]) [jumpTo 1 [[-1,-1,1,0,-1,1],w1,[0,-1,1,-1,-1,1],w2,[0,0,0,0,-1,1],w5],.farkas w51,jumpTo 1 [w97,w1,[0,-1,1,-1,-1,1],w2,[0,0,0,0,-1,1],w5],jumpTo 1 [w92,w1,[0,-1,1,-1,-1,1],w2,[0,0,0,0,-1,1],w5],.farkas w38]⟩,
  ⟨[w14,w6,w11,w34], .coll (pairList [1,2,3,13,14,16,17,23,15,25,26,36,46,47,37,57,67]) [jumpTo 42 [w4,w1,w0,w2,w3],.farkas [1,-1,0,-1],jumpTo 42 [w92,w1,w0,w2,w3],.farkas w44,.farkas [1,-1,0,-1,-1],.farkas w72,jumpTo 198 [w0,w1,w2,w3,w24],.farkas w83,.farkas w60,.farkas w38]⟩,
  ⟨[w14,w6,w11,w12,w142], .coll (pairList [1,2,4,3,5,16,23,15,25,26,27,37,36,46,47,57,67]) [.farkas [-1,-1,1,-1,0,1],.farkas [-1,-1,1,0,0,1],.farkas [1,-1,0,-1],jumpTo 39 [w92,w1,w0,w2,[-1,1,0,1,1],w110],.farkas w60,.farkas w132,.farkas w198,jumpTo 39 [w83,w1,w0,w2,w4,w110]]⟩,
  ⟨[w14,w6,w11,w12,w13], .coll (pairList [1,2,3,4,14,5,15,25,27,16,26,37,36,46,47,57,67]) [jumpTo 0 [[-1,-1,1,1,0,1],w1,w110,w2,[0,0,0,1,0,1],w108],jumpTo 0 [w181,w1,w110,w2,[0,0,0,1,0,1],w108],jumpTo 192 [w0,w1,w110,w3,w4,[0,-1,1,1,0,1]],jumpTo 0 [w92,w1,w110,w2,[0,0,0,1,0,1],w108],jumpTo 0 [w83,w1,w110,w2,[0,0,0,1,0,1],w108]]⟩,
  ⟨[w14,w6,w11,w12], .coll (pairList [1,2,3,13,14,23,24,25,26,34,35,37,36,46,47,57,67]) [jumpTo 40 [w4,w1,w0,w2,w83],jumpTo 155 [w4,w1,w0,w2,w3],growTo 200 4,growTo 201 4,jumpTo 40 [w83,w1,w0,w2,w4]]⟩,
  ⟨[w14,w6,w11], .coll (pairList [1,2,3,13,14,23,24,25,34,35,37,36,46,47,56,57,67]) [jumpTo 43 [w4,w1,w0,w2],jumpTo 156 [w4,w1,w0,w2],growTo 197 3,growTo 199 3,growTo 202 3]⟩,
  ⟨[w14,w6,w12,w18,w185,w121], .ray [2,2,2,1,1,1,1] [1,1,1,1,1,1] [[-2,2,-2,0,2,-2],[0,2],[-1,1,0,-1,1],[-1,1,-2,1,1],[1,1,0,-1,1],[-1,1,0,1,1]] []⟩,
  ⟨[w14,w6,w12,w18,w185], .coll (pairList [1,2,4,3,13,14,15,23,24,25,26,27,36,37,47,57,67]) [.farkas [-1,-1,1,0,-1,1],.farkas [-2,-1,2,0,-1,1],jumpTo 39 [w4,w1,w0,[1,0,0,-1,1],w3,[0,-1,1,-1,0,1]],growTo 204 5,jumpTo 39 [w146,w1,w0,w4,w3,[0,-1,1,-1,0,1]],.farkas w97]⟩,
  ⟨[w14,w6,w12,w18], .coll (pairList [1,2,4,3,13,14,15,24,25,26,27,35,36,37,47,57,67]) [jumpTo 125 [[1,0,-1,-1,1],w1,w4,[1,1,-1],w3],jumpTo 40 [w146,w1,w0,w4,w3],jumpTo 125 [w161,w1,[1,-1,1],w4,w3],growTo 205 4,jumpTo 125 [w60,w1,w69,w52,w3]]⟩,
  ⟨[w14,w6,w12], .coll (pairList [1,2,4,3,13,14,15,24,25,26,35,37,36,46,47,57,67]) [jumpTo 194 [w0,w1,w4,w2],jumpTo 202 [w0,w1,w4,w2],jumpTo 194 [w0,w1,[1,-1,1],w2],growTo 206 3]⟩,
  ⟨[w14,w6], .coll (pairList [1,2,4,3,13,14,15,24,25,26,35,36,46,47,56,57,67]) [growTo 195 2,growTo 203 2,jumpTo 195 [w0,w1,[1,-1,1]],growTo 207 2]⟩,
  ⟨[w14,w12,w18,w185,w162,w50], .ray [3,2,2,1,1,1,1] [1,1,1,1,1,1] [[1,-3,1,2,-3,2],[1,0,1,-1,0,2],[-1,0,-1,1,0,1],[-1,-3,2,1,0,1],[2,0,-1,1,0,1],[-1,0,2,1,0,1]] (pairList [1,2,3,12,5,13,14,23,24,25,34,35,45,46,56,57,67])⟩,
  ⟨[w14,w12,w18,w185,w162,w16], .ray [1,2,2,1,1,1,1] [1,1,1,1,1,1] [[1,-1,1,0,-1,2],[1,0,1,-1,0,2],w5,w110,w105,[0,0,1,0,0,1]] []⟩,
  ⟨[w14,w12,w18,w185,w162], .coll (pairList [1,2,3,4,12,13,14,15,16,25,26,27,36,37,47,57,67]) [jumpTo 204 [w0,w4,w1,w2,w3,w64],growTo 209 5,growTo 210 5,.farkas w143,.farkas w111]⟩,
  ⟨[w14,w12,w18,w185], .coll (pairList [1,2,3,12,13,14,15,16,24,25,26,27,36,37,47,57,67]) [jumpTo 205 [w0,w4,w1,w2,w3],jumpTo 90 [w62,w0,w4,w2,[0,0,-1,0,1]],growTo 211 4,jumpTo 90 [w92,w0,w35,w2,[0,0,-1,0,1]],.farkas [-1,-1,0,0,1]]⟩,
  ⟨[w14,w12,w18], .coll (pairList [1,2,3,12,13,14,23,24,25,26,27,35,36,37,47,57,67]) [jumpTo 206 [w0,w4,w1,w2],jumpTo 91 [w4,w0,w49,w2],jumpTo 168 [w35,w0,w4,w2],growTo 212 3,jumpTo 168 [w67,w0,w44,w2]]⟩,
  ⟨[w14,w12], .coll (pairList [1,2,3,12,13,14,23,24,25,34,35,37,36,46,47,57,67]) [jumpTo 207 [w0,w4,w1],jumpTo 105 [w4,w0,w1],jumpTo 174 [w4,w0,w1],growTo 213 2]⟩,
  ⟨[w14], .coll (pairList [1,2,3,12,13,14,23,24,25,34,35,36,46,47,56,57,67]) [growTo 208 1,jumpTo 106 [w4,w0],jumpTo 175 [w4,w0],growTo 214 1]⟩,
  ⟨[w12,w6,w16,w68,w11,[0,-1,0,0,0,1,0]], .ray [2,1,2,2,1,1,1] [1,1,1,1,1,1] [[-1,0,1,1,-1,-1],[0,2],[0,0,2],[-1,0,1,1,1,-1],[-1,0,1,1,-1,1],[1,0,1,1,1,-1]] []⟩,
  ⟨[w12,w6,w16,w68,w11], .coll (pairList [1,2,3,4,14,16,5,15,25,26,27,36,37,46,47,57,67]) [growTo 216 5,.farkas w111,.farkas w182,.farkas w31,.farkas w31]⟩,
  ⟨[w12,w6,w16,w68], .coll (pairList [1,2,5,3,4,14,15,24,25,26,35,36,37,46,47,57,67]) [.farkas w111,.farkas w111,growTo 217 4,.farkas w182,.farkas w31]⟩,
  ⟨[w12,w6,w16], .coll (pairList [1,2,3,13,14,23,24,25,34,35,36,37,45,46,47,57,67]) [jumpTo 32 [w4,w1,w2,w0],jumpTo 137 [w4,w1,w2,w0],jumpTo 194 [w4,w1,w2,w0],growTo 218 3,jumpTo 137 [w35,w1,w2,w0]]⟩,
  ⟨[w12,w6,w11,w68,[0,-1,0,0,0,1,0]], .coll (pairList [1,2,3,13,14,23,24,25,26,34,35,36,37,46,47,57,67]) [.farkas [1,-1,0,0,1,-1],jumpTo 139 [w4,w1,w2,[1,0,0,-1,0,1],[1,1,1,0,-1,1],w3],jumpTo 216 [w0,w1,w45,w3,w2,w5],jumpTo 139 [w63,w1,w2,w4,[1,1,1,1,-1],w3],.farkas [-1,0,0,1,1,-1]]⟩,
  ⟨[w12,w6,w11,w68,[0,0,-1,0,0,0,1]], .coll (pairList [1,2,4,3,13,14,23,24,26,25,35,36,37,46,47,57,67]) [.farkas [1,0,-1,0,1,-1],jumpTo 139 [w64,w1,w2,[1,-1,-1,-1,1],w4,w3],.farkas w161,jumpTo 139 [w64,w1,w2,w4,[1,1,1,1,-1],w3],.farkas w31]⟩,
  ⟨[w12,w6,w11,w68], .coll (pairList [1,2,3,13,14,16,23,15,25,26,27,36,37,46,47,57,67]) [.farkas w161,.farkas w161,growTo 220 4,.farkas w161,growTo 221 4,.farkas w31,.farkas w31]⟩,
  ⟨[w12,w6,w11], .coll (pairList [1,2,3,13,14,23,24,25,34,35,36,37,45,46,47,57,67]) [jumpTo 48 [w4,w1,w0,w2],jumpTo 151 [w4,w1,w2,w0],jumpTo 202 [w4,w1,w2,w0],growTo 222 3,jumpTo 48 [[-1,1,0,1],w1,w0,w2]]⟩,
  ⟨[w12,w6,w13,w68,[0,-1,0,0,0,1,0]], .coll (pairList [1,2,3,13,14,23,24,25,27,34,26,36,37,46,47,57,67]) [.farkas w195,jumpTo 139 [w4,w1,[1,0,0,-1,0,1],w2,[1,1,1,0,-1,1],w3],.farkas [1,-1,0,-1],jumpTo 139 [w92,w1,[1,-1,0,-1,0,1],w2,[1,0,1,0,-1,1],w3],.farkas w156,.farkas w60,.farkas w31]⟩,
  ⟨[w12,w6,w13,w68], .coll (pairList [1,2,4,3,13,14,15,16,25,27,26,36,37,46,47,57,67]) [.farkas [1,0,-1,-1,1],growTo 224 4,jumpTo 159 [w92,w1,w0,w2,w3],.farkas w156,.farkas w31]⟩,
  ⟨[w12,w6,w13,w18,w145,[0,-1,0,0,0,1,0]], .ray [1,1,1,2,2,1,2] [1,1,1,1,1,1] [[0,1,1,0,0,-1],w0,[0,1,1,0,1,-1],[-1,1,1,1,1,-1],[0,1,1],[0,1,1,1,1,-1]] []⟩,
  ⟨[w12,w6,w13,w18,w145], .coll (pairList [1,2,3,13,14,16,4,5,25,15,26,36,27,37,47,57,67]) [growTo 226 5,.farkas w106,.farkas w51,.farkas w184,.farkas [1,0,1,0,-1,-1]]⟩,
  ⟨[w12,w6,w13,w18], .coll (pairList [1,2,4,3,13,14,23,24,25,34,35,36,45,46,56,57,67]) [jumpTo 125 [[1,-1,-1,0,1],w1,w4,w2,w3],growTo 227 4,jumpTo 50 [w4,w1,w0,w2,w3],jumpTo 125 [w4,w1,w45,w2,w3],jumpTo 125 [w111,w1,w95,w2,w3]]⟩,
  ⟨[w12,w6,w13], .coll (pairList [1,2,3,13,14,23,24,25,34,35,36,37,45,46,47,57,67]) [jumpTo 51 [w4,w1,w0,w2],jumpTo 160 [w4,w1,w0,w2],jumpTo 194 [w4,w1,w95,w0],growTo 225 3,growTo 228 3]⟩,
  ⟨[w12,w6,w18,w145], .coll (pairList [1,2,3,13,14,4,24,25,26,27,15,35,36,37,47,57,67]) [.farkas w38,jumpTo 227 [w0,w1,w4,w2,w3],.farkas w183,.farkas w183,.farkas w157]⟩,
  ⟨[w12,w6,w18], .coll (pairList [1,2,4,3,13,14,23,24,25,34,35,36,45,46,47,57,67]) [jumpTo 137 [w35,w1,w4,w0],growTo 230 3,jumpTo 48 [w4,w1,w0,w134],jumpTo 137 [w4,w1,w20,w0],jumpTo 206 [w4,w1,w0,w2]]⟩,
  ⟨[w12,w6], .coll (pairList [1,2,4,3,13,14,15,24,25,35,36,37,26,46,47,57,67]) [growTo 219 2,growTo 223 2,growTo 231 2,growTo 229 2]⟩,
  ⟨[w12], .coll (pairList [1,2,3,12,13,14,23,24,25,34,35,36,45,46,47,57,67]) [growTo 232 1,jumpTo 117 [w4,w0],jumpTo 186 [w4,w0],jumpTo 214 [w4,w0]]⟩,
  ⟨[], .coll (pairList [1,2,12,13,14,23,24,25,34,35,36,45,46,47,56,57,67]) [growTo 118 0,growTo 187 0,growTo 215 0,growTo 233 0]⟩
]

private lemma eight_0 : checkRange 7 11 17 false [] eightNodes 0 12 = true := by decide
private lemma eight_12 : checkRange 7 11 17 false [] eightNodes 12 12 = true := by decide
private lemma eight_24 : checkRange 7 11 17 false [] eightNodes 24 12 = true := by decide
private lemma eight_36 : checkRange 7 11 17 false [] eightNodes 36 12 = true := by decide
private lemma eight_48 : checkRange 7 11 17 false [] eightNodes 48 12 = true := by decide
private lemma eight_60 : checkRange 7 11 17 false [] eightNodes 60 12 = true := by decide
private lemma eight_72 : checkRange 7 11 17 false [] eightNodes 72 12 = true := by decide
private lemma eight_84 : checkRange 7 11 17 false [] eightNodes 84 12 = true := by decide
private lemma eight_96 : checkRange 7 11 17 false [] eightNodes 96 12 = true := by decide
private lemma eight_108 : checkRange 7 11 17 false [] eightNodes 108 12 = true := by decide
private lemma eight_120 : checkRange 7 11 17 false [] eightNodes 120 12 = true := by decide
private lemma eight_132 : checkRange 7 11 17 false [] eightNodes 132 12 = true := by decide
private lemma eight_144 : checkRange 7 11 17 false [] eightNodes 144 12 = true := by decide
private lemma eight_156 : checkRange 7 11 17 false [] eightNodes 156 12 = true := by decide
private lemma eight_168 : checkRange 7 11 17 false [] eightNodes 168 12 = true := by decide
private lemma eight_180 : checkRange 7 11 17 false [] eightNodes 180 12 = true := by decide
private lemma eight_192 : checkRange 7 11 17 false [] eightNodes 192 12 = true := by decide
private lemma eight_204 : checkRange 7 11 17 false [] eightNodes 204 12 = true := by decide
private lemma eight_216 : checkRange 7 11 17 false [] eightNodes 216 12 = true := by decide
private lemma eight_228 : checkRange 7 11 17 false [] eightNodes 228 7 = true := by decide
set_option maxRecDepth 10000 in
private lemma eightLen : eightNodes.length = 235 := by decide +kernel
private lemma eightValid : ∀ i < eightNodes.length, checkNode 7 11 17 false [] eightNodes i = true := by
  intro i hi
  rw [eightLen] at hi
  by_cases h0 : i < 12
  · exact checkRange_sound 7 11 17 false [] eightNodes 0 12 eight_0 i (by omega) h0
  by_cases h12 : i < 24
  · exact checkRange_sound 7 11 17 false [] eightNodes 12 12 eight_12 i (by omega) h12
  by_cases h24 : i < 36
  · exact checkRange_sound 7 11 17 false [] eightNodes 24 12 eight_24 i (by omega) h24
  by_cases h36 : i < 48
  · exact checkRange_sound 7 11 17 false [] eightNodes 36 12 eight_36 i (by omega) h36
  by_cases h48 : i < 60
  · exact checkRange_sound 7 11 17 false [] eightNodes 48 12 eight_48 i (by omega) h48
  by_cases h60 : i < 72
  · exact checkRange_sound 7 11 17 false [] eightNodes 60 12 eight_60 i (by omega) h60
  by_cases h72 : i < 84
  · exact checkRange_sound 7 11 17 false [] eightNodes 72 12 eight_72 i (by omega) h72
  by_cases h84 : i < 96
  · exact checkRange_sound 7 11 17 false [] eightNodes 84 12 eight_84 i (by omega) h84
  by_cases h96 : i < 108
  · exact checkRange_sound 7 11 17 false [] eightNodes 96 12 eight_96 i (by omega) h96
  by_cases h108 : i < 120
  · exact checkRange_sound 7 11 17 false [] eightNodes 108 12 eight_108 i (by omega) h108
  by_cases h120 : i < 132
  · exact checkRange_sound 7 11 17 false [] eightNodes 120 12 eight_120 i (by omega) h120
  by_cases h132 : i < 144
  · exact checkRange_sound 7 11 17 false [] eightNodes 132 12 eight_132 i (by omega) h132
  by_cases h144 : i < 156
  · exact checkRange_sound 7 11 17 false [] eightNodes 144 12 eight_144 i (by omega) h144
  by_cases h156 : i < 168
  · exact checkRange_sound 7 11 17 false [] eightNodes 156 12 eight_156 i (by omega) h156
  by_cases h168 : i < 180
  · exact checkRange_sound 7 11 17 false [] eightNodes 168 12 eight_168 i (by omega) h168
  by_cases h180 : i < 192
  · exact checkRange_sound 7 11 17 false [] eightNodes 180 12 eight_180 i (by omega) h180
  by_cases h192 : i < 204
  · exact checkRange_sound 7 11 17 false [] eightNodes 192 12 eight_192 i (by omega) h192
  by_cases h204 : i < 216
  · exact checkRange_sound 7 11 17 false [] eightNodes 204 12 eight_204 i (by omega) h204
  by_cases h216 : i < 228
  · exact checkRange_sound 7 11 17 false [] eightNodes 216 12 eight_216 i (by omega) h216
  exact checkRange_sound 7 11 17 false [] eightNodes 228 7 eight_228 i (by omega) hi

private lemma eightRoot : (eightNodes[234]?.map Node.eqs) = some [] := by decide

theorem solvedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1.H1 := by
  intro A l hc h0 hl hg hlarge
  let a : Fin 8 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i = x := by
    exact (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hA : Finset.univ.image a = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  obtain ⟨i, hi⟩ := (hmem 0).mp h0
  have hz : a 0 = 0 := by
    have := hs.monotone (Fin.zero_le i)
    omega
  obtain ⟨j, hj⟩ := (hmem l).mp hl
  have ht : 11 ≤ a 7 := by
    have hm := hs.monotone (Fin.le_last j)
    change a j ≤ a 7 at hm
    omega
  by_contra hb
  have hnd : ∃ nd, eightNodes[234]? = some nd ∧ nd.eqs = [] := by
    have hre := eightRoot
    cases h : eightNodes[234]? with
    | none => simp [h] at hre
    | some nd => exact ⟨nd, rfl, by simpa [h] using hre⟩
  obtain ⟨nd, hget, heqs⟩ := hnd
  have hv : Valid 7 11 17 false a :=
    ⟨hs, hz, by rwa [hA], ht, by rw [hA]; omega, by simp⟩
  have hres := checkDAG_sound eightNodes eightValid 234 (by rw [eightLen]; omega) nd hget a hv
    (by rw [heqs]; simp)
  exact absurd hres.1 (by decide)

end SmallA

-- Eleven-element cases. Transcription of the two collision trees into the
-- proof checker above. Each equality and every pruning decision is rechecked.
-- H3, @lxc83683625, using the scaling and collision argument by @gityosnax:
-- https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H3.lean
-- H4, companion certificate (PR #208453):
-- https://github.com/lefttosolve2/open-math-agents/blob/f467120b786169fe286af5962f9c702de77b7927/proofs/arxiv-2402.01471.R2.H4.R1.H2.R1.H4.lean
namespace ElevenData
open SmallB.OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2

-- Shared tables use blocks of 48 for lookup. Each quadruple (a,b,c,d)
-- gives the gap row for the equality x_a + x_d = x_b + x_c.
noncomputable def quads : List (List (ℕ × ℕ × ℕ × ℕ)) := [
  [(0,1,2,3),(7,8,9,10),(6,7,9,10),(0,1,3,4),(0,1,4,5),(5,6,9,10),(0,2,3,4),(6,7,8,10),(5,6,8,10),(0,2,4,5),(5,7,8,10),(0,2,3,5),(0,1,5,6),(0,3,4,5),(5,6,7,10),(4,5,9,10),(1,2,4,5),(1,2,3,4),(6,7,8,9),(4,5,8,10),(0,2,5,6),(4,5,8,9),(5,6,8,9),(3,4,6,7),(1,2,5,6),(0,3,5,6),(4,5,7,10),(2,3,5,6),(4,6,8,10),(4,5,6,10),(0,4,5,6),(0,2,4,6),(0,3,4,6),(0,2,3,6),(4,6,7,10),(3,4,7,8),(0,1,4,6),(2,3,6,7),(4,6,9,10),(5,7,8,9),(2,4,6,7),(1,3,4,6),(4,7,8,10),(1,2,5,7),(4,6,7,9),(1,2,6,7),(0,1,5,7),(3,4,5,6)],
  [(2,3,8,9),(1,2,5,8),(2,4,5,6),(3,4,8,9),(0,2,5,7),(4,5,7,8),(2,4,8,9),(1,2,3,5),(4,5,6,8),(0,1,6,7),(3,4,5,8),(2,3,7,8),(3,5,8,10),(3,5,9,10),(2,5,8,9),(0,3,5,7),(4,5,7,9),(4,6,7,8),(3,4,5,7),(2,5,6,7),(1,2,6,8),(2,6,8,9),(4,6,8,9),(3,4,6,8),(0,2,6,7),(0,2,3,7),(0,2,4,7),(3,5,7,10),(0,1,8,9),(4,5,6,7),(5,6,7,8),(0,1,6,8),(3,4,9,10),(1,3,5,6),(1,2,4,6),(1,2,7,8),(0,2,6,8),(0,3,6,7),(0,4,6,7),(0,5,6,7),(1,2,3,6),(3,5,6,8),(0,2,8,9),(0,3,8,9),(0,4,8,9),(0,5,8,9),(0,6,8,9),(0,7,8,9)],
  [(1,2,8,10),(1,3,8,10),(1,4,8,10),(1,5,8,10),(1,6,8,10),(1,7,8,10),(2,7,8,9),(1,2,3,10),(1,2,4,10),(1,2,5,10),(1,2,6,10),(0,2,3,9),(0,2,4,9),(0,2,5,9),(1,2,3,7),(1,2,3,8),(1,2,4,8),(3,5,6,10),(0,4,5,7),(3,4,7,9),(3,4,8,10),(3,6,8,10),(3,7,8,10),(0,3,6,8),(0,4,6,8),(2,4,9,10),(1,3,6,7),(3,5,6,9),(3,5,7,9),(3,6,7,9),(3,6,8,9),(3,7,8,9),(4,7,8,9),(3,4,5,9),(2,4,7,8),(1,3,5,7),(3,4,6,9),(2,5,6,9)]]

noncomputable def equations (indices : List ℕ) : List (List ℤ) :=
  indices.map fun i =>
    let q := (quads.getD (i / 48) []).getD (i % 48) (0,0,0,0)
    quadRow 10 q.1 q.2.2.2 q.2.1 q.2.2.1

-- Integer coefficient vectors for Farkas inequalities and implications.
-- An implication vector starts with its positive denominator.
set_option maxHeartbeats 3000000 in
private noncomputable def c0 : List (List ℤ) := [[1,0,0,0,0,1],[1,0,0,1],[1,0,0,0,0,0,1],[1,0,0,0,1],[1,0,0,0,0,0,0,1],[1,0,1],[1,0,0,0,0,0,0,0,1],[1,1],[1,0,0,0,0,0,0,0,0,1],[1,0,0,-1],[-1,0,0,0,1],[-1,1],[-1,0,0,1],[1,0,-1],[-1,0,1],[1,-1],[1,0,0,0,-1],[1,0,0,0,0,-1],[1,-1,0,0,0,-1],[1,0,0,1,1,0,0,-1],[1,0,0,1,1],[1,0,0,1,1,0,-1],[-1,0,1,0,0,0,1],[-1,0,0,0,0,1],[-1,0,0,0,0,0,1],[1,-1,-1,1],[-1,1,0,-1,1],[1,0,0,1,0,1,0,-1],[1,1,0,0,0,-1],[-1,1,0,0,0,-1],[-1,0,0,0,0,0,0,0,1],[1,-1,-1,0,0,1],[1,1,0,-1,0,0,0,-1],[1,-1,0,0,0,0,-1,-1],[1,1,0,0,0,-1,0,-1],[-1,1,1,0,0,0,0,-1],[-1,0,0,0,0,0,0,1],[1,-1,0,0,0,0,0,-1],[-1,1,0,0,-1],[1,-1,-1,0,1,0,0,1],[1,-1,-1,0,1],[-1,0,0,1,0,-1],[1,-1,-1,0,0,1,0,1],[1,-1,1,-1],[1,0,-1,0,0,0,0,0,0,1],[1,1,0,-1,0,0,0,1],[1,-1,-1,0,0,1,0,-1],[1,0,0,-1,0,0,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c1 : List (List ℤ) := [[-1,1,1,0,0,-1,0,-1],[-1,0,1,0,-1],[1,-1,0,0,0,0,-1],[-1,0,1,0,0,-1],[2,-1,0,0,0,-1],[1,-1,-1,1,0,1],[-1,0,-1,0,0,0,1],[1,0,0,0,0,1,0,-1],[-1,1,1,-1,0,0,0,-1],[1,0,0,0,0,0,0,0,2],[1,0,0,0,0,0,0,0,0,2],[1,0,0,0,0,0,-1],[-1,1,0,1,0,0,0,-1],[1,1,0,0,0,0,0,0,1],[1,-1,-1,0,0,0,0,0,1],[1,1,-1,0,1,-1,0,-1],[1,0,0,0,0,-1,0,1],[-1,1,1,0,-1,0,0,-1],[-1,1,1,-1],[1,0,0,-1,0,0,-1],[-1,1,-1,-1,0,0,1,1],[1,1,-1,-1,1,0,0,-1],[-1,1,1,0,0,0,-1],[1,-1,0,-1,1],[-1,0,1,1,-1],[-1,1,0,-1],[1,0,-1,-1,0,0,0,0,1],[1,0,-1,-1,1],[1,1,-1,0,0,0,1],[1,1,-1,-1,0,0,1,-1],[1,-1,0,0,0,0,0,1],[1,0,0,-1,0,1,0,-1],[-1,0,-1,0,1,0,0,1],[-1,1,0,-1,0,0,0,1],[-1,0,1,0,1,0,1],[-1,1,1,0,0,-1,-1],[-1,1,0,0,-1,1],[1,-1,0,0,0,1],[1,0,0,0,0,0,0,-1],[-1,1,1,0,0,-1],[1,0,0,1,0,1],[-1,1,0,1,-1,0,-1],[1,1,0,-1,0,0,1],[1,0,1,-1,-1,1,0,-1],[-1,0,0,0,-1,0,1],[-1,1,0,1,0,-1],[1,0,-1,-1,0,-1,1,0,1],[-1,1,-1,1,0,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c2 : List (List ℤ) := [[-1,1,0,1,-1,0,0,-1],[-1,0,1,0,-1,1],[-1,1,0,1,-1],[1,-1,-1,1,1],[1,1,0,-1,0,0,0,0,-1],[-1,1,0,0,-1,0,-1,-1],[-1,1,0,1,0,0,-1],[1,0,-1,-1,1,-1,1],[1,1,0,-1,0,1],[1,0,0,1,1,-1],[1,1,-1,0,0,0,1,-1,1],[1,1,-1,-1,0,0,0,-1],[-1,-1,0,0,0,-1,0,0,1],[1,0,0,0,0,0,0,0,-1],[-1,1,0,0,1,0,-1],[1,-1,-1,0,0,0,0,1],[-1,1,1,0,-1],[1,1,0,0,0,0,0,0,0,1],[1,-1,0,1,0,0,0,-1],[1,0,0,-1,0,0,-1,-1],[1,-1,-1,0,0,1,-1,-1],[1,0,-1,-1,0,1,0,0,1],[1,1,-1,0,0,0,0,0,0,1],[1,0,1,0,0,0,0,0,1,1],[1,0,1,0,0,0,0,0,1],[1,0,0,-1,0,0,0,-1],[-1,0,-1,0,1,1],[1,-1,0,-1],[1,1,0,0,0,-1,0,1],[1,1,0,0,0,0,0,1],[1,0,-1,0,-1,0,0,0,-1],[-1,0,1,0,-2,1],[1,0,0,1,0,1,-1],[1,0,0,0,0,2],[1,1,0,0,-1,0,0,1],[1,0,-1,2,1,0,-1],[1,-1,-1,1,-1,1],[1,0,1,1,0,1,-1,0,0,-1],[1,0,1,-1,-1,1,0,0,-1],[1,1,0,0,1,-1,0,-1],[-1,0,0,-1,0,1,0,1],[-1,0,0,0,0,0,1,-1],[1,-1,0,0,0,0,0,-1,-1],[1,0,-1,0,0,1],[1,0,0,-1,0,0,0,-1,-1],[1,0,-1,0,1,0,0,0,-1],[1,-1,0,-1,0,1],[-1,1,0,0,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c3 : List (List ℤ) := [[1,1,0,0,0,-1,0,0,1],[1,-1,0,0,0,1,0,0,0,1],[1,0,0,-1,-1,1,0,-1],[1,1,-1,0,0,0,1,0,-1],[1,1,0,0,0,-1,1,-1],[-2,0,1,0,0,0,1],[-1,0,0,0,1,-1,1],[-1,1,0,1],[1,1,0,0,0,0,0,0,1,1],[1,0,-1,1,-1],[1,0,-1,0,0,-1,1],[1,1,0,0,-1,0,1],[1,-1,0,-1,-1,0,1,0,1],[1,1,0,0,0,0,0,-1,1],[-1,0,1,1,-1,-1],[1,0,-1,0,0,0,0,0,-1],[1,1,-1,-1,1,0,0,0,-1],[-1,1,0,-1,0,0,0,0,1],[1,0,0,-1,0,1,0,-1,-1],[-1,0,0,0,1,0,0,-1],[1,1,-1,0,0,-1,1,-1],[1,0,-1,-1,1,0,0,-1],[1,1,-1,-2,0,0,0,-2],[-1,-1,0,0,0,-1,0,1],[-1,1,0,0,0,-1,-1,-1],[1,-1,0,0,1],[-1,0,1,1,0,-1],[1,-1,-1,-1,0,1,0,0,1],[1,-1,0,-1,0,0,0,1],[-1,1,1,-1,1,0,0,0,-1],[1,1,-1,-1,0,0,1],[-1,0,1,1,0,0,-1,0,-1],[1,1,-1,-1],[1,0,-1,0,0,0,0,-1],[1,-2,0,-1,-1,1,1,0,1],[1,0,1,0,0,1],[1,0,-1,1],[1,0,-1,-1,0,0,1],[-1,1,1,0,1,-1,0,0,-1],[1,-1,-1,0,1,0,0,-1],[1,-1,-1,0,1,0,-1],[1,0,0,1,0,-1],[1,1,0,0,0,0,1,1],[-1,0,1,0,-1,0,1],[1,0,-1,0,0,1,0,0,1,1],[1,1,0,0,0,0,1,-1,1],[-1,1,-1,0,1,-1,0,0,1],[-1,0,-1,-1,0,0,1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c4 : List (List ℤ) := [[-1,1,0,0,0,-1,0,1],[-1,1,0,0,0,-1,0,0,1],[-1,1,0,-1,-1,0,1,1],[-1,0,0,0,-1,0,1,-1,1],[-1,0,0,1,-1,1],[1,-1,-1,1,0,0,0,1],[-1,1,0,0,0,0,-1,-1],[1,0,-1,-1,0,1],[-1,1,1,-1,1,0,0,-1],[1,-1,0,0,0,0,0,0,-1],[1,-1,0,0,-1,1],[-1,0,1,1,-1,0,0,-1,-1],[1,-1,-1,-1,1,1],[1,-1,0,1,-1],[1,0,1,1,1,0,-1],[1,-1,0,-1,1,0,0,1],[1,-1,1,-1,-1,1],[-1,1,0,0,-2,1,-1,-1],[-1,1,0,0,-2,1],[-1,1,-1,0,1],[1,-1,1,-1,0,0,0,1],[-1,1,0,-1,0,0,1],[-1,1,0,-1,1,-1,1],[1,-1,0,-2,-1,1,1,0,1],[1,-1,0,0,-1,0,0,0,1],[1,0,1,0,-1,0,1],[1,0,1,0,1,0,-1],[1,0,1,0,1,0,1,-2],[1,0,1,0,1,0,1],[1,-1,-1,-1,0,0,1,0,1],[1,-1,0,-1,0,0,-1,-1],[1,0,-1,0,0,-1,-1],[1,0,-1,-1,0,0,1,0,1],[-1,1,-1,-1,1],[1,0,1,1,1,0,-1,0,0,-1],[1,0,1,1,0,0,-1,0,0,-1],[1,1,0,0,0,0,1,-1,0,1],[1,-1,-1,0,0,1,-1],[1,0,0,0,0,1,0,0,0,-1],[1,1,-1,0,0,0,0,0,1],[-1,0,0,0,1,0,0,0,-1],[1,1,0,0,-1,0,1,1],[1,0,-1,0,0,1,0,0,0,1],[1,0,0,0,-1,0,0,-1],[1,1,-1,-1,0,0,1,0,-1],[1,0,0,-1,-1,1,0,0,-1],[-1,0,0,0,1,0,1,-1],[1,0,0,-1,0,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c5 : List (List ℤ) := [[1,1,0,0,0,1,0,-1,1],[-1,0,-1,0,0,0,1,1],[-1,0,0,0,1,0,1],[1,1,1,0,0,-1,1,-1],[1,1,-1,0,0,-1,0,-1],[-1,1,-1,0,1,-1,0,1],[-1,-1,1,0,0,-1,0,1],[1,1,1,0,1,-1,1,-1],[-1,-1,0,-1,0,0,0,1],[1,1,0,0,-1,0,1,-1,1],[1,1,0,-1,-1,0,1,-1],[1,1,0,1],[-1,1,0,-1,1,0,0,1],[-1,1,-1,1,0,0,0,1],[-1,1,0,0,1,-1],[1,0,-1,0,0,0,-1],[-1,0,1,1,0,0,0,0,-1],[-1,1,0,0,0,0,0,0,1],[1,0,0,-1,-1,1],[1,-1,0,-1,0,0,0,0,1],[1,-1,-1,0,0,1,0,0,1],[1,0,1,0,0,0,0,0,0,1],[-1,1,0,-1,0,1],[-1,1,0,-2,0,1],[1,1,-1,0,0,-1,1],[1,1,0,-1,-1,1,0,0,0,1],[1,1,0,-1,-1,0,0,1,0,1],[1,1,0,0,0,0,1],[-1,0,1,1,0,-1,0,0,-1],[1,0,1,1,0,1],[1,-1,0,1,0,0,0,0,-1],[1,-1,0,1],[-1,0,1,0,0,0,0,1],[1,0,1,0,0,0,0,1],[1,-1,0,-1,1,0,1],[1,1,0,0,0,-1,0,0,-1],[1,0,-1,0,-1,0,0,-1],[-1,0,-2,1,0,1],[1,0,-1,3,2,0,-1,-1],[-1,0,1,1,-1,-1,0,-1,-1],[1,1,0,0,0,1,0,-1,0,1],[1,0,1,0,-1,1],[-1,0,0,1,-1,0,0,0,-1],[1,-1,-1,1,1,0,-1,-1],[-1,1,0,-1,1,0,0,0,-1],[1,0,0,0,1,0,-1],[1,-1,0,-1,0,0,-1],[1,-1,-1,1,0,1,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c6 : List (List ℤ) := [[1,0,0,0,1,0,0,0,-1],[1,1,0,0,0,0,1,-1],[1,0,1,1],[1,2],[1,-1,0,1,0,1,0,0,0,-1],[1,-1,-1,0,1,0,-1,-1],[1,0,-1,0,-1,0,0,0,1],[1,0,-1,1,0,0,0,0,0,1],[-1,1,1,-1,0,-1],[1,0,-2,-1,-1,1,0,0,-1],[-1,1,1,-1,-1],[1,0,1,0,-1,0,0,-1],[1,1,0,0,0,1,0,-1,1,1],[1,1,0,-1,0,-1,0,1,-1],[1,1,-1,0,0,0,1,1],[1,0,-1,0,1,0,0,-1,-1],[1,0,0,0,0,0,0,-1,-1],[1,0,0,-1,-1,1,1,-1],[1,0,0,-1,-1,0,1,-1],[1,0,0,0,1,0,0,-1],[-1,1,-1,0,0,-1,1,1],[1,0,0,0,1,0,-1,-1,-1],[-1,0,-1,0,0,-1,1,1],[1,1,-1,-1,0,0,1,-2],[1,-1,1,0,1,-1,1],[1,-1,-1,0,0,-1,1,-1],[1,0,0,-1,-1,1,1,-1,-1],[-1,0,0,0,-1,0,1,1],[1,0,0,-1,0,1,0,0,-1],[1,1,0,0,-1,-1,1,-1],[-1,0,1,0,-1,0,1,-1],[-3,0,1,0,-2,0,1,2],[-1,0,1,0,1,0,1,-1],[-1,1,1,0,-1,0,-1],[1,0,-1,0,0,0,-1,-1],[1,-1,0,-1,1,0,-1],[1,1,0,-1],[1,1,0,0,-1,0,0,0,1],[1,1,-1,0,1,0,0,0,1],[1,1,-1,0,0,1,0,0,1],[1,-1,0,-1,0,0,1],[1,-2,-1,-1,1,0,-2,-1],[1,0,-1,-1,0,0,0,1],[-1,0,1,0,0,0,0,-1,-1],[-1,1,0,0,0,0,-1],[1,-1,0,0,-1,0,0,0,-1],[1,0,-1,-1,-1,0,1,0,1],[1,-1,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c7 : List (List ℤ) := [[-1,0,0,0,1,0,0,-1,-1],[1,0,-1,1,1,-1],[1,1,1,0,0,0,0,0,0,1],[1,-1,0,-1,0,0,0,-1],[-1,0,1,0,0,0,-1],[1,-1,-1,0,0,0,1,0,1],[1,-1,1,0,0,1,0,0,0,1],[1,1,0,0,-1,1,0,0,0,1],[1,1,0,1,0,0,-1],[1,-1,0,-1,0,1,0,1],[1,0,-1,0,-1,1],[-1,1,0,0,0,0,0,-1,-1],[-1,1,0,1,-2,1,-1],[-1,1,0,1,-2,1,0,-1],[-1,1,-1],[-1,1,-1,1,0,0,-1],[1,-1,-1,0,-1,1,0,0,-1],[1,0,-3,-2,-1,1,1,0,-1],[1,1,0,-1,-1,0,0,1,1],[1,1,0,-2,-2,0,1,1,1,1],[1,1,0,0,0,1,0,0,-1],[1,1,0,-1,0,0,0,0,1],[-1,1,0,-1,1,0,0,-1],[1,0,1,1,0,1,-1],[1,0,1,1,0,1,0,-1],[1,0,1,0,0,1,-1],[1,0,1,0,0,1,0,-1],[1,-1,1,0,0,1],[1,-1,0,0,-1,0,1,0,1],[-1,1,-1,-1,1,0,0,-1,-1],[1,-1,0,0,0,0,0,0,0,1],[1,1,0,0,0,-1,0,0,0,1],[1,1,0,0,0,0,1,0,0,1],[1,1,-1,-1,0,1,0,-1],[1,0,-1,-1,1,1],[-1,-1,0,0,0,1,1],[1,1,-1,-1,0,1],[1,-2,-1,0,0,1,-1,-2],[-1,0,0,1,0,0,-1],[1,0,-1,2,1,-2,-1,0,0,2],[-1,1,1,-1,-1,0,0,1],[-1,1,-1,-1,1,0,0,0,-1],[-1,1,0,-1,1,0,0,-1,-1],[-1,1,0,-1,1,0,0,-1,-2],[1,0,-1,0,0,0,0,0,1],[1,0,-1,1,0,0,0,0,1],[-1,0,0,1,0,0,0,-1],[1,-2,-1,-1,1,0,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c8 : List (List ℤ) := [[1,0,1,1,1,0,0,0,0,-1],[1,0,1,0,-1,1,0,0,0,-1],[1,1,0,0,0,0,0,-1,0,1],[1,-1,-1,-1,1,0,1],[1,0,0,0,-1,0,0,0,-1],[1,-2,-1,0,0,1,-2,-2],[1,1,1,0,0,-1,0,-1],[-1,1,-1,-1,0,0,1,0,1],[1,0,1,0,0,0,1,0,-1],[-1,0,-1,0,1,0,0,0,1],[-1,1,0,-1,1,0,-1,0,1],[1,0,1,0,0,1,-1,0,0,1],[1,0,0,-1,0,1,0,1,-1],[1,1,-1,1,0,0,1,-1,1],[1,1,-1,1,0,0,1,-1],[2,2,-2,-1,2,-1,0,1,-1],[-1,0,0,0,0,0,1,0,-1],[-1,0,0,-1,0,0,1,-1],[1,1,-1,-1,1,0,1,-1,-1],[-1,1,-1,-1,1,0,0,1],[1,0,-1,-1,0,0,1,-1],[1,1,1,0,1,-1,0,-1],[1,-1,-1,0,1,-1,0,-1],[1,-1,0,0,0,-1,1,-1],[1,0,0,-1,-1,0,1,0,-1],[-1,0,0,-1,0,1,0,0,1],[-1,0,0,-1,-1,0,1,0,1],[1,1,-1,-2,1,1,0,-1,-2],[-1,1,0,0,0,-1,0,1,1],[1,1,1,-1,-1,0,0,-1],[-1,1,0,0,-1,-1,1,1],[-1,0,1,0,-2,0,1],[-1,0,0,-1,0,0,0,1],[1,1,0,1,-1,0,1,-1],[-1,0,0,-1,0,0,0,0,1],[-1,1,1,0,-1,-1,0,0,1],[1,0,0,0,-1,-1,1,-1],[1,1,-1,0,-1,-1,1,1,-1],[-1,0,1,1,-1,-1,0,0,2],[-2,1,1,0,1,-2,-2,-2],[-2,1,-1,0,1,-2,-2,-2],[-1,0,0,0,1,0,-1],[-1,1,1,-1,0,0,-1,-1],[-2,1,2,0,1,-2,-2],[1,0,0,0,1,0,0,0,0,-1],[1,-1,0,0,0,-1,-1],[-1,1,1,-1,0,0,-1],[1,0,1,0,0,1,-1,0,1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c9 : List (List ℤ) := [[1,0,1,-1,-1,1,0,0,1,1],[-2,1,1,0,-1,0,0,-1],[-1,0,1,1,-1,0,0,-1,-2],[1,-1,0,0,1,0,0,0,-1],[1,0,-1,0,0,0,1],[1,-2,-1,0,0,1,1,1,-1],[1,-2,-1,0,0,1,0,1],[1,0,-1,-1,0,0,0,-1,-1],[-1,1,1,-1,-1,1,0,-1],[1,0,0,2,2,0,-2],[-1,0,1,1,0,0,-1,-1],[1,1,-1,0,0,-1,1,0,1,1],[1,0,1,-1,-1,0,1,0,1,1],[1,1,0,1,0,-1],[1,-1,-1,0,1,0,1],[1,1,0,1,0,0,0,-1],[1,1,0,0,-1,0,0,0,0,1],[-1,0,1,0,0,-1,1],[1,-1,1],[-1,0,1,1,0,0,0,-1],[-1,0,1,1,0,-1,0,-1],[1,1,-1,-1,0,0,1,0,1],[1,-1,0,1,-1,1],[1,-1,1,0,1],[1,-1,1,1],[-1,0,1,0,0,0,-1,-1],[1,1,-1,0,0,0,0,0,-1],[1,-1,-1,0,0,0,0,-1],[1,-1,1,-1,0,0,-1,-1],[-1,1,-1,1,0,0,-1,-1],[-1,1,-1,1],[-1,0,1,-1,-2,1,0,-1],[1,0,0,0,-1,0,0,-1,-1],[1,0,1,2,-1,3,0,-1],[1,1,1,0,0,-1],[-1,0,1,-1,-1,0,0,-1],[1,1,0,0,0,0,-1,1],[-1,2,0,1,-1,-1,0,-1],[1,-1,-1,0,-1,1],[1,1,0,-2,-2,1,1,1,0,1],[1,1,-1,1,0,0,-1,0,-1],[1,1,1],[1,-1,-1,0,-1,0,0,-1],[1,0,-2,-1,1,1,0,-1,1],[-3,1,3,0,-2,-2,1,-3,-3],[-1,0,1,1,-1,-1,0,-1,-2],[-1,0,1,1,-2,-1,0,-1,-2],[1,1,0,0,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c10 : List (List ℤ) := [[-1,1,1,0,0,-1,0,-1,-1],[-1,1,-1,0,0,0,0,0,0,1],[1,1,0,0,0,1,-1,0,0,1],[1,1,0,0,0,1,0,0,0,1],[1,0,1,1,0,0,0,0,0,-1],[-1,0,1,0,-1,0,0,0,-1],[1,-1,0,0,-1,1,0,0,1],[1,-1,1,0,0,-1],[1,0,1,0,-1],[1,-1,-1,0,0,-1,1,0,1],[1,-1,-1,1,0,1,-1,1],[1,-2,-1,0,1,0,-1,-2],[1,-3,-2,0,1,1,-2,-3],[1,-2,-2,0,1,1,-1,-2],[1,0,0,2],[-1,1,1,-1,0,0,0,0,-1],[1,1,0,0,-1,1,1],[-2,1,0,-1,1,-1,1,-2,-2],[-2,1,0,-1,-1,-1,1,-2,-2],[1,-1,0,0,-1,1,0,1],[1,1,-1,-1,1],[1,-1,0,1,0,0,0,0,0,1],[1,-1,0,1,1,0,-1,0,0,1],[1,1,0,0,0,-2,1,0,-1],[1,0,1,1,0,0,-1],[1,0,-1,0,0,0,0,-1,-1],[1,1,-1,-1,0,0,1,-1,-1],[1,0,-1,1,0,0,0,0,-1],[1,-1,-1,1,-1,0,0,0,1],[-1,0,1,0,1,-1,0,0,-1],[-1,0,1,0,1,-1,0,-1,-2],[1,-1,1,0,0,0,0,-1],[-1,1,-1,-1,1,0,0,-1,-2],[-1,1,-2,-2,0,1,0,-1,-1],[1,-1,1,1,0,1,-1,0,0,-1],[-1,1,0,0,1,-1,0,0,-1],[1,-1,0,2,1,0,-1],[1,-1,0,2,1,1,-1,0,0,-1],[1,-1,-2,-1,0,2,0,1,1],[1,2,-1,-1,0,0,0,-1],[1,0,-1,1,1,-1,0,0,1],[1,-1,0,0,-1,1,0,-1],[1,1,0,-2,0,-1,1,0,1,1],[1,0,0,-1,-1,0,-1,1,1],[1,-3,-1,0,1,1,1],[1,1,0,0,0,0,-1,0,0,1],[1,1,-1,0,0,0,0,0,1,1],[1,-1,0,2,2,0,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c11 : List (List ℤ) := [[-1,1,1,1,-1,0,0,-1],[1,1,0,0,0,0,0,-1,1,1],[1,1,0,-1,-1,0,1,0,0,1],[1,0,-1,1,1,0,-1,0,0,1],[1,0,1,-1,0,0,1,0,1],[1,1,-1,0,0,0,1,-1,0,1],[1,0,-1,0,1,0,0,-1],[1,-2,-1,0,0,1,-1],[-1,0,0,1,0,-1,1],[1,0,0,1,0,1,0,-1,0,1],[2,0,1,-1,-1,1,0,1,-1],[1,-1,-1,0,1,1,0,-1,0,1],[1,0,0,0,0,2,0,-2],[1,0,0,2,0,2,0,-2],[1,0,0,0,1,0,-1,-1],[1,1,1,-1,0,0,-1,1,1],[1,0,-1,-1,0,1,1,-1,-1],[-1,0,1,-1,0,1,0,-1,1],[1,0,-1,0,0,0,1,-1],[1,0,-1,-1,1,1,0,0,1,-1],[1,1,-1,0,0,0,1,-1],[-1,1,-1,-1,0,0,1,-1,1],[1,0,-1,-1,0,1,0,1,-1],[1,1,0,0,0,-1,1,0,-1],[-1,1,0,-1,0,0,1,1],[-1,2,2,-1,0,-1,2,2],[-1,1,2,0,0,-1,2,1],[-1,1,2,0,1,-1,2,1],[1,1,0,-1,-1,0,0,-1],[-1,-1,0,-1,0,-1,1],[-1,1,-1,-1,1,0,0,0,1],[1,1,-1,-1,0,0,0,0,-1],[1,0,0,0,0,-1,1,-1],[1,0,0,0,1,-1,0,-1],[-1,0,1,0,0,0,1,1],[1,1,1,-2,-1,1,0,-2],[1,-2,-1,0,0,-2,1,-1],[1,2,-1,0,1,-2,0,-2],[1,-1,-1,0,0,-1,0,-1],[-1,1,-1,0,1,-1,0,0,2],[1,1,-2,-1,1,0,1,-1,-2],[2,2,0,-2,-1,0,1,-1,-2],[-1,-1,0,1,0,-1,0,0,1],[-1,-1,1,1,0,-1,0,0,1],[-1,-1,0,0,0,-1,1],[1,1,-1,0,0,-1,1,0,-1],[1,0,0,1,0,-1,0,1,-1],[1,-1,0,0,1,-1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c12 : List (List ℤ) := [[1,-1,0,-1,0,1,0,-1,-1],[1,3,-1,-1,-1,0,2,3,-1],[1,3,-1,0,-1,0,2,3,-1],[1,0,1,-1,0,0,-1,1,1,1],[1,1,-2,1,1,1,1,-2,-2],[1,1,-2,1,1,1,1,-2,-1],[-1,0,1,-1,0,1,-1,-1,1],[1,0,1,-1,0,1,0,-1],[1,0,1,-1,0,1,1,-1,-1],[-1,0,0,-1,1,1,0,-1,1],[1,2,1,-2,-1,0,0,-2],[-1,-1,-1,0,1,-1,0,1],[1,0,0,-1,0,-1],[-1,1,0,0,-1,0,1,-1,1],[-1,1,0,0,-1,0,1,1],[1,0,1,-1,1,1,0,-1,-1],[1,1,1,-1,-2,0,1,-2],[-1,0,1,0,1,0,1,1],[1,0,0,1,1,0,-1,-2,1],[1,0,0,2,1,0,-1,-2,1],[1,0,0,1,1,1,-1,-2,1],[1,0,0,1,1,0,-1,-1,1],[1,0,0,1,0,0,0,-1,1],[1,0,-1,1,1,0,0,-1,1],[1,0,0,1,1,0,0,-1,1],[-1,0,0,-1,-1,0,1,1],[1,0,1,-3,-2,0,1,-1,-3],[1,0,0,0,0,-1,0,0,1],[-1,1,0,0,-1,-2,1,1],[1,0,0,0,0,0,0,1,0,1],[1,0,0,0,0,-1,0,-1,1],[1,1,-1,-1,1,0,0,0,-2],[-1,0,-1,1,1,-1,0,2],[1,1,-1,-2,1,1,0,0,-2],[1,1,-2,-2,1,1,0,-1,-2],[1,1,0,0,-1,-1,1,1,-1],[1,-2,0,0,0,-2,1,-1],[1,4,1,0,-2,-4,1,3,-4],[-1,0,-1,1,0,-1,-1,-1],[-1,0,-1,1,0,-1,0,-1],[1,-1,0,-1,1,0,-1,0,1],[1,0,-1,-1,1,-1,1,0,1],[1,-1,-1,1,0,0,1],[-1,-2,0,1,0,1],[-1,0,-1,1,0,-1,-1],[-1,3,2,-1,-1,0,-1,-1],[1,0,-1,-1,1,0,0,0,1],[1,-1,-1,0,1,0,0,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c13 : List (List ℤ) := [[1,0,1,-1,0,0,0,-1,-2],[1,-1,0,-1,1,-1,1],[1,-1,0,0,1,-1,1,0,-1],[1,0,-1,0,0,-1,1,0,-1],[1,0,0,-1,0,-1,1],[-1,1,0,1,0,0,0,-1,-1],[1,0,1,0,-1,1,-1,0,-1],[1,0,1,-1,0,0,0,-2,-2],[1,0,1,-1,0,0,0,-1,-1],[1,1,-1,0,0,0,-1,-1],[1,-2,-2,1,0,1,0,1],[-2,1,1,0,-1,0,0,-2],[-2,1,-1,0,1,-2,0,-2],[-1,1,0,-3,2,1],[1,-1,1,0,0,0,-1,0,-1],[1,-1,0,0,0,1,-1],[-1,-1,0,1,1],[-1,0,-1,1,1],[-2,1,2,0,-1,0,-2],[-1,2,0,0,2,-1,-1,-1],[1,1,-1,0,-1,1,0,-1,0,1],[1,-1,0,0,1,0,-1,-1],[1,1,1,1,1,-1,0,0,0,-1],[1,2,1,1,0,-1,0,0,-1,-1],[1,1,-1,0,0,0,1,0,1],[-1,-1,1,-1,0,1,0,0,-1],[1,0,0,-1,0,0,0,0,0,1],[1,-1,0,0,0,1,0,0,0,-1],[1,-1,1,-1,0,-1,1],[1,-1,-1,0,0,0,-1,-1],[-1,1,0,1,0,-1,1,-1],[-1,1,0,1,0,0,1,-1],[-1,1,-1,1,0,-1,1],[1,-1,0,0,0,0,0,1,-1],[-1,0,1,0,1,0,-1,-1,-1],[-1,0,1,0,-1,1,0,-1,-1],[-1,0,0,-1,1,1],[-1,-1,1,-1,0,1,0,-2,-1],[2,1,-2,1,-2,-4,2,2,1],[-1,0,1,0,0,0,0,0,-1,-1],[1,-1,-1,1,-1,0,1,1,-1],[1,0,-1,-1],[1,-1,-1,0,-1,0,1],[-1,1,1,-1,-1,1],[-1,1,1,-1,-1,1,-1,-1],[-1,1,0,-2,0,1,-1,-1],[-1,0,1,1,0,0,-1],[-1,0,1,1,-1,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c14 : List (List ℤ) := [[1,0,-1,-1,0,1,0,1],[1,1,-1,1,1,-1],[1,-1,0,0,-1,0,0,0,0,-1],[1,-1,-1,-1,0,1],[1,1,0,-1,-1,1,0,0,1],[1,1,-1,1,1,-1,0,0,-1,-1],[1,1,-1,0,0,0,0,0,0,-1],[-1,1,1,1,-1],[1,-1,0,0,1,0,0,0,0,1],[1,0,1,0,1,0,0,0,1,1],[1,0,1,-1,0,0,1,0,1,1],[1,1,1,0,1],[1,1,1,-1,0,1,0,0,0,1],[1,-1,1,1,0,-1,0,0,-1],[1,1,2,2,-1,-1,0,-1,-1],[-1,0,0,-1,1,0,0,0,-1],[1,-1,0,-1,1,1],[-1,1,1,1,-1,0,0,0,-1],[1,1,0,0,0,-1,0,1,0,1],[-1,2,1,0,-1,0,0,-1],[1,1,-1,0,0,1,0,-1],[-1,1,0,0,0,0,0,-1],[1,-1,0,1,-1,0,1],[1,-1,0,1,-1,-1,1],[1,0,1,1,-1,0,0,0,-1],[1,1,-1,0,1],[1,-1,0,0,1,-1],[1,0,1,0,0,-1,0,0,-1],[1,1,1,1,0,0,-1,0,0,-1],[1,1,0,1,1,0,-1,0,0,-1],[1,0,1,0,1,-1,0,1,0,-1],[1,0,0,1,0,0,0,0,-1],[1,-1,1,0,0,0,-1],[1,0,-1,0,1,0,0,0,0,1],[1,1,-1,-1,1,-1,0,0,0,1],[1,-1,-2,1,-2,0,1,0,1],[-1,0,1,-1,1],[-1,1,-1,-1,0,0,1,0,-1],[1,1,-1,-1,0,0,0,1],[-1,1,1],[-1,1,-1,1,0,-1],[1,-1,1,-2,0,1],[1,0,-1,1,-1,-1,1],[1,1,0,-1,0,0,0,-1,-1],[1,0,-1,-1,0,0,0,-1],[1,-1,-3,-1,-1,1,0,-1,-1],[1,-1,-3,-1,-1,1,0,-1],[1,-1,-1,0,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c15 : List (List ℤ) := [[1,-1,0,-1,0,1,1],[1,-1,-1,1,0,0,0,1,-1],[1,0,-1,0,-1],[-1,0,1,-1,0,-1,-1,-1],[-1,0,1,-1,0,-1,0,-1],[-2,1,0,1,-2,1,-2],[-2,1,0,1,0,-1,-2,-2],[-1,1,0,1,0,-1,0,-1],[-1,1,0,1,0,-1,-1],[1,-1,1,-1,0,0,1],[-1,-2,1,0,0,1],[-1,-3,1,0,1,1],[-3,1,0,0,1,1],[1,0,0,2,-2,2],[1,0,1,0,0,1,-1,1],[1,0,1,0,0,1,1,-1],[1,0,-1,2,0,1,-1,-1],[1,0,1,0,0,1,1,1],[-1,1,0,0,1],[-1,1,0,0,-1,0,0,-1,-2],[-1,1,1,0,0,-1,0,0,-1],[-1,1,1,0,0,0,-1,0,-1],[1,-1,1,0,0,0,0,0,0,1],[1,-1,-2,0,-2,1,1,0,-1],[1,-1,1,-1,1,0,0,0,0,1],[1,-1,-1,0,-2,1,0,0,-1],[1,-1,-1,0,-2,1],[1,-1,1,-1,1],[-1,0,-2,1,-3,1,0,0,-1],[1,-1,0,0,-1,0,0,-1],[1,-1,-1,0,-2,1,0,-1],[1,-1,-1,0,-1,1,0,-1],[1,-1,1,-1,2,0,0,-1],[1,-1,-1,0,-1,1,0,-1,-1],[1,1,-1,0,0,1],[1,-1,-2,-2,0,1,1,1],[1,1,0,-1,-1,1,0,1],[1,1,-1,1,0,1,-1,0,1,1],[1,-1,0,-1,0,-1,1],[-1,1,-1,0,-1,1,0,-1,-1],[1,1,0,0,0,0,0,0,-1,1],[1,1,0,1,0,0,0,0,-1],[1,1,-1,0,-1],[1,1,-1,-1,-2,0,0,1,0,1],[-1,1,-1,0,-1,1,0,0,-1],[1,1,-1,1,0,0,0,0,-1,-1],[1,1,-1,0,-1,0,0,1,0,-1],[-1,1,1,1,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c16 : List (List ℤ) := [[1,0,1,0,0,1,0,0,1,1],[1,1,0,1,1,-1,-1,0,0,-1],[1,1,0,1,1,-1,-1],[1,1,0,1,1,-1,0,-1],[1,1,0,0,1,0,0,-1],[-1,0,1,1,-1,-1,0,0,-1],[-3,1,3,0,-2,-2,1,-3,-6],[-1,1,0,-1,2,-1,1,-1],[1,0,0,0,-1,-1,1],[-1,0,0,1,1,-1,-1,0,0,-1],[-1,0,0,1,1,-1,0,-1],[-1,1,-1,0,0,0,0,0,-1,1],[-1,0,-1,0,0,1],[1,1,-1,0,0,0,1,0,0,1],[1,1,0,0,-1,1],[1,0,1,-2,-1,2,1],[1,2,1,0,-1,0,1],[2,-1,-2,-1,0,1,0,0,-2],[-1,1,-1,0,0,1,-1],[-1,0,1,0,0,0,1,-1],[1,-1,0,-1,0,0,1,0,1],[1,1,-1,-1,1,1],[-1,1,1,-1,-1,0,-1],[-1,1,1,-1,-1,0,-1,-1],[-1,0,0,-1,-1,1,1,0,-1],[1,-1,0,-3,-1,2,1,0,1],[1,-1,-2,1,0,1],[1,-1,-1,1,1,0,-1,1],[1,-2,-2,0,0,1,-2,1],[1,-1,-1,1,0,0,-1,1],[1,-2,-2,0,1,1,-1,-1],[1,-4,-3,0,1,1,-3,-4],[1,-3,-3,0,1,1,-2,-3],[1,-2,-2,0,0,1,-1,-2],[1,-2,-2,0,0,1,-1,-1],[-1,1,1,0,1,-1,0,-1],[1,0,1,1,0,-1,0,-1],[3,-1,0,1,-4,1,-1,-3,-3],[2,-1,0,2,-3,0,-1,-2,-2],[-1,1,0,-1,2,0,0,-1],[-1,1,-1,-1,2,0,0,-1],[-1,1,0,-1,0,0,0,-1,-1],[-1,0,1,0,-1,0,0,-1,-2],[1,-1,0,1,-1,0,0,0,1],[1,1,0,0,-1,0,1,0,0,1],[1,-1,1,0,1,1,-1,0,0,-1],[1,-1,1,0,1,0,-1],[1,1,0,0,1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c17 : List (List ℤ) := [[1,-1,1,0,-1,1,0,1],[-2,1,2,-1,1,-1,1,-2,-2],[-2,1,2,-1,-1,-1,1,-2,-2],[-2,1,0,-1,1,-1,1,-2],[1,1,-1,-1,0,0,1,0,0,1],[1,-1,0,0,-1,0,1,1],[2,-1,0,2,0,0,-1,0,-2],[1,1,0,-1,0,1,1],[-1,1,0,0,1,0,-1,0,-1],[-1,1,0,0,0,0,-1,-1,-1],[1,-1,1,1,0,0,-1],[1,1,-2,0,0,-1,1,1,0,1],[2,-1,0,1,-3,1,-1,-2,-2],[2,-1,-1,-2,1,-2,1,0,0,-3],[1,1,0,-1,-1,1],[1,-2,0,-1,-1,2,0,0,1],[2,-1,-2,1,0,1,-1],[1,0,-1,0,-1,0,0,1],[1,1,-1,-1,-1,0,1,-1,1],[1,-1,-1,0,-2,0,0,-1],[1,0,1,0,0,1,0,0,0,-1],[1,1,-1,0,0,0,-1,1],[1,3,1,0,-1,0,2,-1,0,3],[-1,0,-1,1,0,0,1],[1,1,-1,-1,0,0,0,1,0,1],[1,1,0,-1,0,0,1,0,1],[1,1,0,-1,0,0,0,1,0,1],[-1,0,1,-1,1,0,0,0,-1],[-1,0,1,-1,0,0,1],[-1,0,1,0,1,-1],[-1,0,1,0,1,-1,0,-1,-1],[1,0,1,0,-1,0,1,0,0,-1],[1,0,-1,-2,1,-1,1],[-1,0,0,1,0,1,-1],[1,-1,-1,1,0,0,0,0,-1],[-1,0,2,2,0,-1,-1,-1,-1],[1,0,-1,0,-1,-1,1,0,1],[-1,1,-1,-1,0,0,0,-1,-1],[1,-1,0,3,2,0,-1,-1],[1,-1,0,3,2,1,-1,-1,0,-1],[1,-1,1,1,0,1,-1,0,0,-2],[-1,1,-2,-2,0,0,1,0,-1],[-1,1,-3,-2,0,0,1,0,-1],[-1,1,0,-2,0,0,1],[-1,1,-2,-1,0,0,0,0,-1],[1,-1,1,0,0,1,-1,0,0,-1],[1,-1,0,1,1,1,-1,0,0,-1],[1,-1,1,2,0,1,-1,0,-1,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c18 : List (List ℤ) := [[-1,1,-2,-2,0,1,0,0,-1],[1,1,0,0,-1,1,0,0,0,-1],[1,-1,0,1,1],[1,1,-1,-1,0,0,1,0,1,1],[1,-1,0,-2,0,2,1],[1,-1,0,-3,0,2,1],[1,0,-1,0,0,-1,1,0,1],[-1,1,-1,-1,1,1],[1,1,-1,-2,1,0,1],[-1,-1,-1,0,1,1,0,-1,-1],[1,-1,0,1,0,0,0,0,1],[1,0,-1,-1,1,1,0,0,-1],[1,0,-1,-1,1,0,1],[1,-2,-1,-1,1,0,-1,1],[1,-3,-2,-1,1,1,-2,-2],[1,-1,0,-1,1,-1,1,0,-1],[-1,2,2,0,0,1,-1,-1,-1],[-1,1,1,0,-1,-1,1,0,1],[1,1,0,-1,0,0,0,0,0,1],[1,-1,1,0,0,1,-1,-1],[1,-2,-1,0,0,1,1],[1,-2,-1,-1,1,1,1],[1,-1,1,0,0,1,0,0,0,-1],[1,-1,2,0,1,1,-1,-1,0,-1],[1,1,-2,0,-1,0,1,1,0,1],[1,2,-1,0,1,0,-1,-1,0,2],[-2,1,-2,-1,2,1,1],[1,-2,-1,0,1,0,1],[1,-2,-1,0,-1,0,1,1,0,1],[1,2,-1,-1,0,-1,1,-1],[1,0,0,1,0,-1,0,0,1,1],[1,0,1,0,0,0,1,-1],[1,0,0,1,1,-1,-1,0,1,1],[-1,1,-1,0,0,1,-1,-2,-1],[1,0,0,-1,0,0,1],[1,0,-2,-1,2,-1,1,-2,-1],[1,-1,-2,-1,2,0,1,-2,-1],[1,0,-1,-1,1,-1,1,-1,-1],[-1,0,0,1,0,0,-1,-1],[-1,0,1,0,0,-1,-1,-1],[-2,-1,2,0,0,1],[1,0,-1,-1,-1,1,0,0,1],[-1,1,0,1,0,0,-1,-1,-1],[-1,1,-1,0,0,1,-1,-1,-1],[1,2,-1,0,-1,0,0,0,-2],[-1,1,-2,-2,1,0,1,0,1],[1,-1,0,2,2,1,-1,-1],[1,0,-1,1,1,0,0,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c19 : List (List ℤ) := [[1,0,-1,1,1,0,0,0,0,1],[1,-1,0,0,0,0,1],[1,-1,0,0,-2,1,0,1],[1,-1,0,0,-1,1,-1,-1],[1,1,-1,-2,-1,0,-1,1,0,1],[1,0,0,-1,0,-1,0,0,1],[1,-1,0,0,0,-1,1],[1,1,0,0,0,-1,1,-1,1],[1,1,1,0,0,0,-1],[1,0,1,0,-1,0,0,-1,-1],[-3,-1,0,1,0,1,1],[1,-3,-1,1,0,1,1,0,-1],[1,-3,-1,1,-1,1,1],[-3,-1,1,0,1,1],[-1,1,0,-2,1],[-1,-1,1,1,0,0,0,-1],[1,0,-1,-1,0,1,-1],[-1,0,0,-1,0,1,1],[-1,2,2,-1,-1,-1,0,-1],[1,0,-1,-1,1,0,-1],[1,1,-1,0,0,0,1,-1,1,1],[1,1,0,0,-1,0,0,-1,-1],[-1,1,0,1,1,-1,-1],[-1,0,0,0,1,0,-1,0,1],[-1,2,-1,-1,2,-1,-1,1,3],[-1,0,-1,-1,1,1,0,-1,1],[-1,-1,0,1,0,0,1,-1,-1],[1,1,-2,1,1,0,1,-1,1,-1],[-1,1,0,0,1,-1,0,0,1],[2,0,0,-1,0,1,0,1,-1],[2,0,2,-1,-1,1,0,1,-1],[1,0,0,1,0,1,0,-1,-1,1],[-1,0,1,0,-1,0,0,1,1],[-1,1,1,-1,-1,0,0,1,1],[-1,0,0,-1,0,1,0,1,1],[1,1,0,0,0,0,0,0,0,-1],[1,-1,-1,-1,1,1,0,0,1,-1],[-1,0,-1,0,1,0,0,1,-1],[1,-1,0,-2,1,1,-1,1,2,-1],[-2,0,-2,0,1,0,1,-1,1],[-2,0,0,-1,1,0,1,-1,-1],[2,0,-1,0,0,-2,2,1,-1],[1,0,0,0,0,-1,1],[-1,0,1,0,0,1,-2,-1,1],[-2,0,1,0,0,1,-2,-1,1],[-2,-2,1,0,0,1,-2,-1,1],[-1,-1,1,0,0,1,-2,-1,1],[-1,0,1,-1,0,1,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c20 : List (List ℤ) := [[-1,2,0,-1,0,-1,2,-1,2],[1,0,-1,-1,0,1,1,0,-1],[2,2,-2,-1,2,-1,0,1,-2],[2,0,-1,-1,0,1,0,1,-1],[1,0,0,0,0,1,0,0,1],[1,1,0,0,1,-1,0,0,-1],[-1,0,0,-1,0,0,0,1,1],[-1,1,-1,0,0,0,1,1],[-1,1,0,0,0,-1,1,1],[-1,1,-2,-1,0,0,2,2],[-2,2,-1,-2,0,0,1,1],[-1,1,1,-1,0,0,1,1],[-1,2,3,-1,0,-1,3,2],[-1,1,1,0,0,-1,1,1],[1,0,1,-1,-1,0,1,-1],[1,1,1,-1,-1,0,1,-1],[1,0,1,0,-1,0,1,-1],[-1,0,0,1,1,-1,0,1],[1,1,-2,0,1,-1,0,-1],[1,0,-1,0,0,-1,1,-1],[-1,0,0,0,1,0,-1,-1,1],[-1,0,-1,0,1,0,1,-1,1],[-2,4,-2,-2,1,-2,1,-1,1],[-1,-1,1,0,0,0,0,0,1],[1,0,-1,-1,0,0,1,0,-1],[1,1,0,-1,-1,0,1,1,-1],[-1,-1,1,0,0,0,0,1],[1,1,0,0,1,-1,1,-1],[-1,0,0,0,0,-1,1,-1],[-1,0,0,0,1,-1,0,-1],[1,0,-1,-2,0,0,1,-2],[2,2,-1,-2,0,0,1,-2],[1,1,-1,-2,0,0,1,-2],[-1,-1,0,-2,0,-1,1,-1],[1,0,-2,0,1,0,1,-1],[-1,0,-1,-3,0,-1,1,-2],[1,0,1,0,0,-1,1,-1],[1,1,-2,0,1,-1,1,-1],[-1,-1,-1,1,1,-1,0,1],[1,-3,-2,0,1,-3,1,-2],[1,-2,-2,0,1,-2,1,-2],[1,-3,-2,0,1,-3,1,-3],[1,-2,-1,0,1,-2,0,-2],[1,2,-1,0,0,-2,0,-2],[-1,0,1,-1,0,1,0,1],[1,0,-1,1,0,-1,0,-1],[-2,4,-2,-2,1,-2,1,-1,3],[1,1,-1,-1,0,0,1,-1,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c21 : List (List ℤ) := [[1,1,-1,-2,0,1,1,-1,-2],[1,3,-2,0,1,-3,1,2,-3],[1,-1,0,0,0,-1,0,1,-1],[1,-1,-1,0,0,-1,1,1,-1],[1,-1,0,0,1,-1,1],[1,-1,1,0,1,-1,1,-1],[1,-1,1,0,1,-1,0,-1],[2,1,0,0,2,-1,0,-1],[1,0,0,1,0,-1,0,-1],[-1,-1,0,0,1,-1,0,-1],[1,-1,1,0,0,-1,1,-1],[1,-1,-2,0,1,-1,1],[1,-1,0,1,0,-1,0,-1],[1,1,2,-1,-1,-1,-1,2,-1,2],[1,1,2,-1,-1,-1,-1,1,-1,2],[1,-1,0,-1,0,2,0,-2,-1],[1,0,0,-1,-1,1,0,-1,-1],[-1,0,0,0,1,0,0,0,1],[1,1,0,-1,-1,0,0,0,-1],[1,2,1,-1,-1,-1,0,1,-1],[-1,0,-1,0,1,0,0,-1,1],[1,1,0,0,-1,0,1,-1,0,1],[1,3,0,-1,-1,-1,-2,2,1,1],[1,3,0,-1,-1,-1,1,2,-2,1],[1,3,3,-1,-1,2,-2,-1,1,1],[1,1,-1,1,1,0,1,-1],[1,1,1,0,0,-1,-1,1,1],[1,1,0,0,0,0,0,1,1],[1,1,3,-1,-1,-1,-2,2,3,1],[1,1,2,-1,-1,-1,-1,2,2],[1,1,2,-1,-1,-1,-1,2,2,1],[1,1,-2,0,1,1,1,-1,-2],[1,1,-2,0,1,1,1,-1,-1],[1,1,1,0,0,0,-1,0,1,1],[1,0,1,0,0,-1,-1,1,1,1],[-1,0,1,-1,-1,1,0,-1,1],[1,0,0,-1,-1,1,1,0,-1],[1,0,1,-1,-1,1,1,-1,-1],[1,1,1,0,0,0,-1,0,1],[1,0,0,-1,-1,1,1,-1,-2],[-1,0,0,0,0,0,0,1,1],[1,0,1,-1,-1,1,0,0,-2],[1,0,1,-1,0,1,0,0,-1],[1,0,1,-1,1,1,1,-1,-1],[-1,-1,1,0,1,1,-2,-1,1],[-1,0,1,0,0,0,1,-1,1],[1,1,0,0,0,1,0,0,-1,1],[1,1,-1,0,1,1,0,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c22 : List (List ℤ) := [[1,1,0,0,1,1,0,0,-1,1],[1,0,0,0,0,1,0,-1,1],[1,1,-1,0,1,0,0,-1,1,-1],[1,-1,-1,-2,1,3,0,-3,-2],[1,0,-1,-1,1,0,0,0,-1],[1,1,1,0,0,0,0,0,1],[1,2,-1,-1,1,-1,0,1,-1],[1,0,-1,-2,1,2,-1,2,-2],[1,1,-1,0,0,1,1,0,-1],[1,0,0,-1,1,1,0,0,1,-1],[-1,0,-1,0,0,0,1,1,-1],[1,0,0,0,-1,0,1,0,-1],[1,0,1,-1,0,0,-1,-1],[1,0,1,-2,-1,0,-1,-2],[1,-1,-1,1,0,0,1,0,1],[1,1,-1,0,0,1,1,-1],[1,0,0,-1,0,0,0,0,1],[-1,1,0,0,-1,-1,1,0,1],[-1,1,0,-1,0,-1,0,0,1],[-1,1,0,-1,-1,-1,1,0,1],[-2,0,0,1,-2,-1,2,-1],[-1,1,0,0,-1,-1,1,-1,1],[1,1,0,0,1,0,0,0,1],[-1,0,-1,-1,1,1,1,1,-1],[-1,2,-1,-1,-1,-1,2,2],[-1,2,-1,-1,0,-1,1,2],[1,0,0,0,0,1,0,1],[-1,1,0,0,-1,-1,1,1,1],[1,2,0,-2,-1,0,1,-1,-2],[1,0,1,-1,0,1,0,-1,-1],[-2,0,0,0,1,0,1,-1],[-1,0,1,0,-1,0,1,1],[-1,1,0,-1,-1,0,1,1,1],[-1,1,1,0,-2,-1,1,2,1],[1,2,1,-2,-2,0,1,-1,-3],[-3,0,1,0,1,0,1,-1],[1,1,0,0,1,0,-1,1,0,1],[-1,1,0,0,-1,-2,1,0,1],[1,0,0,-1,0,0,0,1,-1],[1,1,0,0,1,0,-1,1,1],[1,1,0,1,0,0,0,0,1],[-1,0,-1,0,0,-1,1,0,1],[1,-2,1,-1,-1,1,0,0,-2],[1,1,0,1,-1,-1,1],[-1,1,0,-1,-1,-1,1,1],[1,-1,0,-1,0,1,0,0,1],[-1,0,-1,0,1,-1,0,1],[-1,1,1,0,-1,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c23 : List (List ℤ) := [[-1,0,-1,0,0,-1,1,-1,1],[-1,1,1,-1,-1,0,0,0,1],[1,1,1,0,-1,-1,0,-1,1],[1,0,0,0,-1,0,1,-1,-1],[-1,-1,0,-1,0,1,0,1],[-1,0,-1,-1,0,0,1,-1,1],[1,1,-2,-2,1,0,1,-3],[1,1,-3,-3,2,0,1,-1,-4],[-1,0,0,-1,0,0,1,0,-1],[-1,0,-1,1,1,-1,0,1],[1,2,-1,-2,1,0,0,0,-2],[-1,-1,1,0,-1,-1,0,0,1],[-1,0,0,1,0,-1,0,1],[1,2,-1,-2,1,0,0,-2],[1,-1,0,-1,0,-1],[1,-1,0,0,-1,-1,0,-1],[2,3,-4,-6,4,3,0,-2,-6],[-1,-1,1,1,-1,-1,0,1,1],[1,2,-3,-4,2,2,0,-1,-4],[2,3,-4,-6,2,3,0,-2,-6],[1,-1,1,0,-1,-1,0,1,-1],[1,-3,1,0,-1,-3,0,2,-3],[1,2,1,0,-1,-2,0,1,-2],[1,-4,1,0,-2,-4,0,3,-4],[1,3,1,0,-2,-3,0,2,-3],[1,2,0,0,-1,-2,0,1,-2],[1,1,0,0,-1,-1,0,1,-1],[1,-3,1,0,-2,-3,0,2,-3],[1,1,0,1,-1,-2,0,1,-2],[1,-4,1,1,-2,-4,1,3,-4],[1,-1,0,1,0,-1,0,0,-1],[1,-2,0,1,-1,-2,0,1,-2],[1,-1,0,1,-1,-1,0,1,-1],[-1,2,2,-3,2,-1,-1,-1],[-1,1,0,-1,1,-1,-1,-1],[-1,1,0,-1,1,-1],[-1,2,1,-3,2,-1,0,-1],[1,0,1,2,3,-1,0,-1],[1,0,1,1,2,0,-1],[1,0,1,0,1],[1,-1,0,-1,1,0,-1,1],[1,-1,-1,-2,1,0,0,1,1],[1,-2,-2,1,0,1,1,1],[-1,2,1,-3,2,-1,-1],[1,-1,-1,-1,1,0,0,0,1],[-1,1,2,1,-1,0,-1,0,-1],[-1,2,2,1,-1,0,-1,-1,-1],[-1,2,2,0,-1,0,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c24 : List (List ℤ) := [[1,-1,-2,-1,1,0,1,1,1],[1,1,-2,-2,-1,1,0,1,1,2],[1,-2,-2,0,1,0,1,1,1],[-1,0,0,0,1,-1],[-1,2,1,-1,2,-1,0,2,-1],[-1,1,0,-1,1,-1,1,1],[-1,-1,1,-1,0,1,0,-1,-1],[-1,-1,1,-1,0,0,1,-1,-1],[1,-1,0,0,1,-1,0,0,-1],[-1,2,1,0,-1,2,-1,0,1],[1,-1,0,-1,1,-1,0,1,-1],[-1,2,0,0,-1,2,-1,-1,2],[-1,2,1,0,-1,2,-1,-1],[1,-1,0,-2,1,-1,1,1],[1,-2,0,-2,1,0,1,1],[1,-2,1,-2,1,0,1,1],[1,-2,1,0,2,-1,1,-1],[1,0,-1,0,-1,1,0,0,-1],[-1,0,1,0,1,0,0,0,1],[-1,0,1,0,1,0,-1,0,1],[1,0,-1,-1,0,-1,1],[1,0,-1,-1,0,-1,1,1,-1],[-1,1,1,1,0,0,0,-1,1],[-1,0,1,1,1,0,0,-1,1],[-1,0,1,1,1,0,-1,-1,1],[-1,1,1,1],[-1,1,-1,1,-1,1,-1,-1,-2],[-1,1,-1,1,-1,1,0,-1,-2],[-1,2,-2,1,-2,1,-1,-1,-3],[-1,1,-1,0,-1,1,-1,-1,-2],[-1,2,-3,1,-3,2,-1,-1,-4],[-1,1,-2,0,-1,1,-1,-1,-3],[-1,2,-4,1,-3,2,-1,-1,-5],[-1,1,-3,0,-2,2,-1,-1,-4],[1,-2,1,0,-1,1,-1,-2,-2],[1,-2,1,0,-1,1,-1,-2,-3],[1,-1,1,0,-1,1,-1],[1,-2,1,1,-1,1,-1,-1,-2],[-1,1,-1,-1,1,-1,1,0,1],[-1,1,-1,0,1,-1,1],[1,-1,-2,1,0,0,1],[1,-2,-2,1,0,1,1],[-1,2,0,-1,2,-1,0,-1,2],[-1,1,1,-1,1,-1,1,-1],[-1,-1,1,-1,0,1,0,-1,-2],[-1,-1,1,-1,0,0,1,-1,-2],[1,-2,2,-2,1,0,1,-2,-2],[1,-2,1,-2,1,0,1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c25 : List (List ℤ) := [[1,-2,-2,1,0,1,-2],[1,-1,-1,1,1,-1],[-1,1,0,-2,1,1],[1,-3,1,0,1,1,-3,0,-1],[1,-1,0,-1,0,1,-1],[1,-1,-1,-1,1,1,-1],[1,-1,-1,-2,1,1,-1,0,-1],[1,-3,1,0,1,1,-3],[1,-1,1,0,1,0,0,0,1,2],[1,-1,1,0,1,0,0,0,1,1],[1,-1,1,0,0,0,0,0,1,1],[1,-1,0,-1,0,0,0,-1,-2],[1,1,0,1,-1,1,0,-1],[1,1,1,2,-1,0,0,-1,-1],[1,-1,-1,1,1,-1,0,1],[1,-3,1,0,-2,1,0,-1,-1],[1,0,-2,0,1,1,0,0,-1],[-1,1,1,1,1,-1,-1,0,-1],[1,-2,0,-1,-1,1,0,1,1],[-1,2,1,1,1,-1,-1,-1,-1],[-1,0,1,1,0,0,-1,-1,-1],[-1,3,0,0,2,-1,-1,-1,-1],[-1,3,-1,-1,3,-1,-1,-1],[-1,0,1,1,0,0,-1,-1,-2],[-1,0,2,1,0,-1,-1,-1,-2],[-1,-1,2,1,-1,0,-1,-1,-2],[-1,-2,2,1,-1,0,-1,-1,-2],[1,1,0,-1,-2,1,0,0,1,2],[1,1,0,-1,-1,1,0,0,1,1],[1,1,0,0,-1,0,0,0,1,1],[1,1,0,0,-1,1,-1,0,1,1],[1,0,1,0,0,0,0,1,1],[1,-1,0,-1,1,0,-1,-1,1],[1,1,-1,0,-1,1,0,-1],[1,1,0,0,1,-1,1],[1,1,1,0,0,-1,1,0,-1],[1,1,2,1,0,-1,0,0,-1,-1],[1,-2,-2,-4,1,1,0,0,4],[1,1,1,0,1,-1,0,1,1,-1],[1,2,1,-1,0,-1,0,2,1,-1],[1,1,0,-1,0,0,0,1,1],[1,1,0,1,1,-1],[1,2,-1,1,0,-1,0,0,-1,1],[-1,-2,-1,0,1,1],[1,-2,-1,1,-2,1,0,0,1],[-1,2,1,-1,2,0,-1,0,-1],[-1,1,0,-1,2,0,-1],[-1,-2,1,-1,-1,1,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c26 : List (List ℤ) := [[1,0,0,-1,1,0,0,0,0,1],[1,1,0,0,0,1,-1,0,1,1],[1,1,-1,0,0,1,0,-1,1],[1,-1,0,0,1,0,0,1,-1],[1,-2,0,3,-3,1,1,0,0,-5],[1,-2,0,2,-2,1,1,0,0,-4],[1,-1,0,0,0,0,1,0,0,-1],[1,-2,0,-1,0,1,1,0,0,-1],[1,-1,0,0,-1,0,1],[1,-2,0,1,-2,1,1,0,0,-3],[1,0,-1,0,-1,0,0,1,1],[-1,1,-1,1,-1],[-1,-2,1,1,-1,1,1,0,0,-3],[1,-1,1,-1,-2,1,1],[1,-1,1,-1,-1,0,1],[1,-3,2,-2,0,1,1,0,-1],[1,-2,1,-1,0,0,1],[-1,0,1,-1,1,0,0,0,-2],[-1,0,1,-1,0,1,0,0,-2],[-1,0,1,-1,-1,1,1,0,-2],[1,1,-1,0,-1,1,0,0,1],[-1,1,0,1,0,-1,1],[-1,1,1,1,0,-1],[-1,1,-1,1,0,0,1],[1,-3,-1,0,1,1,1,1,-3],[1,0,-1,-1,-2,1,1,1],[1,0,-1,-1,0,-1,1,1],[1,-1,-1,0,0,0,1,1,-1],[1,-1,0,1,1,0,0,0,-1],[1,-1,-1,-1,0,0,1,1],[-1,1,0,0,-2,1,1],[1,-1,-1,-2,1,1,0,1],[1,-1,-1,0,-1,1,0,1],[1,1,0,-1,1,0,-1,1],[-1,3,1,-1,3,-1,-1,2,-1],[-1,2,0,-1,2,0,-1,1],[-1,1,1,-1,2,0,-1,0,-1],[-1,-2,1,-1,-1,1,1,-3,-1],[1,-3,-1,5,-2,-2,1,1,-4,-8],[1,-1,-1,0,1,-1,0,1,1,-1],[1,-1,0,1,0,-1,0,0,0,-2],[1,0,-1,1,-1,0,0,0,0,-1],[1,-3,-1,4,-1,-2,1,1,-3,-6],[1,-2,-1,0,2,-2,1,1,1,-1],[1,-1,-1,2,-1,-1,0,1,-1,-2],[1,-1,0,1,0,-1,0,0,0,-1],[2,-1,-2,1,0,-4,2,2,1],[1,-1,-1,1,0,-1,0,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c27 : List (List ℤ) := [[-1,0,1,0,0,1,0,-1,-1,-1],[-1,0,0,1,-1,1,0,0,-2,-2],[-2,1,2,-1,0,0,0,0,-1],[-1,-1,0,-1,2,0,1,0,0,-1],[-2,1,2,-1,0,-2,2,0,-1],[-1,-2,0,3,-1,-1,1,1,-4,-6],[1,-1,1,-1,1,0,0,-1,-1],[1,1,0,0,-1,1,0,-1,1],[1,-1,3,-1,3,-1,-1,-1,2],[1,0,-1,-1,0,0,0,-1,-2],[1,-1,2,-1,3,-1,-1,-1,2],[1,0,-2,-1,-1,1,0,-1,-3],[1,0,-2,-1,-1,1,0,-1,-2],[1,-1,1,-1,2,0,-1,0,1],[1,-1,2,-1,2,0,-1,-1,2],[-1,0,1,0,1,0,-1],[-1,1,-2,0,-2,1],[-1,2,-1,2,0,-1,-1,2],[-1,1,-1,2,0,-1,0,1],[1,1,-1,-2,-2,1,1,0,1],[1,-1,-1,1,0,-1,1,1,-1],[1,0,-1,-1,-2,1,1,0,1],[1,-2,-1,0,-2,1,1,-1,-1],[-1,1,0,-1,-1,1,1],[-2,1,1,0,-1,0,-2],[-2,1,1,0,-1,0,-2,-2],[1,-2,-1,3,3,1,-2,-2],[1,0,0,0,2],[1,0,-1,1,1,1,0,-2],[1,0,1,1,1,-1],[1,0,-1,1,1,1],[-2,-1,1,1,-1,0,0,-2],[-1,-1,2,2,0,-1,-1,-1],[-2,-1,1,1,1,0,-2,-2],[1,1,-1,-1,0,0,1,1],[1,1,-1,1,1,-1,0,0,1],[1,1,-1,0,0,-1,1,0,1],[1,1,-1,1,1,-1,0,0,1,1],[1,0,0,-1,-1,0,1],[1,-1,0,0,-1,0,0,0,-1,-1],[1,0,0,-1,-1,0,1,0,1],[1,-1,1,-1,-2,1],[1,0,0,-1,-1,0,1,0,0,1],[1,0,0,-1,-1,0,0,1,0,1],[1,-2,2,-2,-4,2,-1,1,-2,-1],[1,-1,1,0,-1,1,-1,0,-1],[1,-1,1,0,0,1,-1,0,-1],[1,-1,1,1,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c28 : List (List ℤ) := [[1,-1,1,0,0,1,-1,0,-1,-1],[1,-1,1,1,1,0,-1,0,-1,-1],[1,-1,1,1,0,0,-1,0,-1,-1],[1,0,-1,-2,1,0,0,-1,-1],[1,-1,-1,-2,0,1,0,1],[1,-1,1,1,2,-1,0,0,1,2],[1,-1,1,1,2,-1,0,0,1,1],[1,-1,1,1,1,-1,0,0,1,1],[1,-1,-1,-2,1,0,0,-2,-2],[1,1,-1,-2,1,0,0,1],[1,-1,-1,-2,1,0,0,-1,-1],[1,-1,0,1,2,-1,0,0,0,1],[1,1,0,1,1,-1,0,0,0,-1],[1,-1,0,-1,0,0,0,0,-1],[1,1,1,2,0,-1,0,-1,-1],[2,-1,0,1,-2,1,0,-1,-2,-3],[1,0,0,1,0,0,-1,0,0,-1],[-1,1,0,-1,0,0,0,0,0,1],[1,0,-1,0,0,0,0,0,0,-1],[-1,1,1,-1,0,0,0,0,0,1],[-1,1,1,0,0,-1,-1,1,0,1],[-2,1,2,-1,0,-1,0,1,-2,1],[-2,1,2,-1,-2,-1,0,1,-2,1],[-2,1,2,-1,-2,-1,0,1,-2,-1],[1,0,-1,0,1],[1,1,0,0,1,-1,0,0,0,1],[1,1,0,1,2,-1,-1,0,0,1],[1,1,0,0,1,0,0,-1,0,1],[1,1,0,0,1,0,0,0,0,1],[1,1,1,1,0,-1,-1,0,0,1],[1,1,1,0,-1,-1,0,0,0,1],[1,0,-2,-1,-1,1,1,0,1],[1,1,1,0,0,0,-1,0,0,1],[1,1,1,-1,-1,0,0,0,0,1],[1,1,1,0,0,-1,-1,1,0,1],[1,1,1,-1,-1,-1,0,1,0,1],[1,1,1,1,0,-1,0,-1],[1,1,0,-1,1,0,0,0,1],[1,1,-1,-1,1,1,0,0,1],[1,1,1,2,-1,-1,1,-1,-1],[1,-1,2,2,-1,-1,0,-1,-1],[-1,1,1,-1,-1,1,-1],[-1,1,1,0,-1,-1,1],[-1,2,1,0,-1,-1,1,-1],[-1,0,1,1,-1,-1,1,-1,-1],[-1,0,1,1,-1,-1,1,-1,-2],[3,-4,1,-1,0,2,0,-1,-3,-3],[3,0,1,-1,0,2,0,-1,0,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c29 : List (List ℤ) := [[-1,1,-1,1,1,0,0,-1,0,-1],[-3,-2,-1,1,3,-2,0,1,0,-3],[-3,1,-1,1,3,-2,0,1,-3,-3],[-3,-2,-1,1,3,-2,0,1,-3,-3],[-3,-2,-1,1,3,-2,0,1,-3,-6],[1,3,1,-1,-1,-1,0,2,0,4],[1,3,1,-1,0,-1,0,2,0,3],[1,2,1,0,0,-1,-1,2,0,2],[1,1,1,0,0,-1,0,1,0,1],[1,1,0,0,0,0,0,1,0,1],[-3,2,1,3,-2,0,1,-3],[-3,-1,-2,0,4,3,-2],[1,1,0,-1,-1,0,1,0,1,2],[1,1,0,-1,0,0,1,0,1,1],[1,0,1,0,0,-1,0,1,0,1],[1,0,1,0,0,0,0,1,0,1],[1,-1,-1,0,1,1,-1,0,-1],[1,-1,0,0,0,1,-1,0,-1],[-1,0,1,1,0,-1,0,-1,-2],[-1,1,1,1,0,-1,0,0,-1],[1,-2,0,0,0,1,-1,1,-1],[1,1,1,0,0,0,-1,1,-1,1],[-1,-2,1,0,1,0,-2],[1,2,1,0,0,1,-1,0,-1,-1],[1,1,0,0,0,1,0,-1,0,-1],[-1,0,1,1,-1,0,0,0,-1],[1,2,1,0,0,-1,-1,2,1,-1],[1,1,0,0,0,0,0,0,1,-1],[1,2,-1,0,0,1,-1,0,-1,1],[1,-1,-1,-1,1,1,0,1],[1,0,1,-1,-2,1,0,0,0,2],[1,0,1,-1,0,1],[1,0,1,1,0,-1],[1,2,0,-2,0,0,0,2,0,2],[1,0,1,1,0,1,0,-2],[1,2,-1,-3,0,-1,2,2,0,2],[-2,1,1,0,-1,0,0,-2,-2],[1,-1,-1,0,-1,1,1,0,1],[-1,1,0,-1,1,0,-1],[1,1,1,2,0,0,-1,-1,0,-1],[2,-1,1,0,-1,0,0,-1],[1,-2,1,2,-1,0,0,-2,-2],[-1,-1,1,1,0,0,0,-1,-2],[1,1,-1,-1,1,0,0,0,1],[-1,1,1,-1,0,0,-1,-2],[1,-2,-1,-1,0,1],[1,0,-1,-1,-1,1,1,0,1],[1,1,0,0,-1,0,0,1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c30 : List (List ℤ) := [[1,-1,1,0,1,1,0,-1],[1,-1,1,1,1,-1,0,0,0,-1],[1,1,0,-1,0,1,0,0,0,1],[1,1,0,0,1,-1,0,0,0,-1],[1,-6,2,-2,6,-3,1,3,-6,-5],[1,-5,2,-2,5,-3,1,3,-5,-4],[1,-3,1,-1,3,-2,0,2,-3,-2],[1,-2,1,-1,2,-1,0,1,-2,-1],[1,-4,1,-2,4,-2,1,2,-4,-3],[1,-2,0,-1,2,-1,0,1,-2,-1],[1,-1,0,-1,1,-1,0,1],[-1,-1,1,0,1,0,0,1,-1,-2],[-1,-2,1,0,2,-1,1,1,-2,-3],[-1,-3,2,-1,3,-1,1,2,-3,-4],[-1,-4,2,-1,4,-2,1,3,-4,-5],[-1,1,0,1,-1,0,1],[-1,1,0,1,-1,0,1,-1,-1],[-1,1,0,1,-1,0,1,-1,-2],[-1,0,1,0,0,0,0,-1],[1,1,-1,0,1,0,-1,0,0,1],[1,1,-1,1,1,0,-1,0,0,1],[1,1,-1,0,1,-1,0,0,0,1],[-1,1,-1,-1,0,1,0,0,-1],[1,-1,1,1,0,0,0,0,1,1],[1,-1,1,1,1,0,0,0,1,1],[1,0,1,-1,0,-1,1,0,1,1],[1,1,-1],[1,-1,-1,0,0,0,0,-1,-2],[1,-1,-1,-1,0,0,0,-1,-1],[1,1,0,-1,-1,0,1,0,1],[1,1,2,0,1,-1,0,-1,-1],[1,0,-1,1,0,0,0,-1],[1,-1,1,-2,0,1,0,1,-1],[1,-1,-2,1,0,1,0,-1,1],[1,1,-1,1,-1,-2,1],[2,1,-1,1,-2,-3,2,-1,1],[1,0,-1,1,-2,0,1],[-2,1,1,-1,2,-1,0,1,-1],[1,-1,1,-1,-1,1,-1,-1],[1,-1,1,-2,0,1,-1,-1],[1,0,-1,0,1,0,0,0,1,1],[1,1,0,-1,0,-1,1,0,1,1],[1,0,-1,0,-1,1,0,1],[1,0,-1,0,-1,1,0,0,1],[-1,1,1,-1,1,0,-1,-1,-1],[1,1,0,2,0,1,-1,0,-1,-1],[1,0,1,2,0,1,-1,0,-1,-1],[-1,0,1,0,1,0,-1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c31 : List (List ℤ) := [[-1,0,1,-1,1,0,-1],[-1,1,2,-1,1,0,-1,-1],[1,-1,-1,0,0,0,-2],[1,-2,-4,-3,-1,1,1,-6,-4],[1,1,-1,1,-1,-2,1,1,-1],[1,-2,1,-2,-1,1,1,0,1],[1,0,-2,2,-1,-1,1,1,-1],[1,-2,-2,2,0,1,0,1,-1],[1,-1,-2,0,-1,0,1,-1,-1],[1,-1,-1],[-1,-1,2,-2,1,1,0,-1,1],[-1,1,0,0,0,-1,1,-1,-1],[-1,0,1,-1,-2,1,-1,-1],[-1,1,-1,0,1,-1],[-2,1,0,1,0,-1,-2],[-1,2,-1,1,0,-1,0,-1],[1,1,-1,-2,1,-1,0,1,1],[1,1,-1,0,0,1,0,0,1,1],[1,1,-1,-2,1,-1,0,1,1,1],[1,-1,-1,1,-1],[1,-1,-2,1,-1,0,1],[1,-1,-2,1,-2,0,1,1],[1,-1,1,2,-1,4,0,-1,0,1],[1,-1,1,2,-1,4,0,-1],[1,-1,1,2,-1,3,0,-1],[1,-1,-2,1,-4,0,1,-1,-1],[1,-1,-2,1,0,0,1,0,-1],[1,-1,0,1,-1,0,-1],[1,1,-1,-2,1,-2,0,1,1],[-1,1,2,-1,3,0,-1,-1,-1],[1,-2,1,-2,0,1,1,1],[-3,1,0,1,-2,1,-3],[-3,1,0,1,-2,1,-3,-3],[-1,0,1,-1,-1,0,-1,-1],[-3,1,0,-2,1,-2,0,-3],[1,-2,1,0,0,1,-1,1],[1,-2,2,0,0,2],[-1,0,1,0,1,0,0,-1],[-2,-1,2,0,1,-1,-1,-2,-2],[-1,0,1,0,1,0,0,0,-1],[-2,1,-2,2,0,1,1],[1,1,-1,0,0,1,0,0,1,2],[1,1,0,-1,1,-1,0,0,1,1],[-1,1,1,1,0,-1,-1,0,-1],[-1,1,2,0,1,-1,-1,0,-2],[1,0,-2,1,-2,1,0,1,1],[1,0,-2,0,-2,1,1,1,1],[1,0,-1,0,-1,0,1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c32 : List (List ℤ) := [[1,1,0,1,-1,2,0,0,-1,-1],[1,1,0,2,-1,2,-1,0,-1,-1],[1,-1,1,-1,1,-1,0,0,0,1],[-1,1,-1,1,-1,0,0,0,1],[-1,1,0,1,-1,-1],[1,1,0,-2,0,-1,1,1,0,1],[1,-1,1,-1,1,-2,0,0,0,1],[1,-1,1,-2,1,-2,1,0,0,1],[1,1,0,-1,0,0,1,0,0,1],[1,-1,1,-2,1,-1,1,0,0,1],[1,-1,1,0,0,1,0,0,1],[1,-1,1,-1,1,0,0,0,1],[1,-1,-2,0,-3,1,1,-1],[1,-1,-2,0,-2,1,1,-1],[1,-1,2,-1,2,-1,0,-1],[1,-1,-2,0,-2,1,1,-1,-1],[1,0,-1,0,-1,0,1,1],[1,-1,1,-1,2,0,0,0,-1],[1,-1,2,-1,2,-1,0,0,-1],[1,1,-1,1],[1,1,-1,1,0,0,0,0,1],[1,1,-1,1,0,0,0,0,1,1],[1,1,-1,1,0,1,0,0,1,1],[1,1,-1,2,0,1,0,0,1,1],[1,1,-1,3,1,1,-1,0,1,1],[1,0,-3,-2,-1,1,1,-1,-1],[1,0,0,-2,-1,1,1],[1,-1,-2,-2,-1,1,1,0,-1],[1,-1,0,0,-1,-1,1],[1,-1,-1,-1,0,0,1],[1,-1,-1,-2,0,1,1],[1,1,-1,0,-1,0,0,1],[1,1,-1,-1,-2,0,1,1,1],[1,1,-1,-2,-2,0,1,1,1,1],[1,1,-1,1,0,0,-1],[1,1,-1,1,0,0,-1,0,1],[1,1,-1,1,0,0,-1,0,1,1],[1,1,-1,2,0,1,-1,0,1,1],[1,1,-1,3,1,1,-2,0,1,1],[1,-1,-2,-2,-1,0,1,0,-1],[1,-1,-2,-2,-1,0,1],[-1,1,0,0,0,1],[1,-1,0,0,-1,0,-1,1],[1,-1,-1,-1,0,0,0,1],[1,-1,-1,-2,0,0,1,1],[1,-1,-2,-2,0,0,1,1,1],[-1,1,-1,0,0,1,0,-1,-1],[-1,1,-2,0,-1,1,0,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c33 : List (List ℤ) := [[-1,1,-3,-1,-1,2,0,-1,-1],[-1,1,-4,-2,-1,2,1,-1,-1],[1,1,0,0,0,1,0,0,1,1],[1,1,0,1,0,1,0,0,1,1],[1,1,0,2,1,1,-1,0,1,1],[1,1,0,1,1,0,-1,0,-1],[1,1,0,1,0,1,0,0,-1,-1],[1,1,0,2,1,0,-1,0,-1,-1],[1,1,0,0,-1,1,0,0,-1],[1,1,0,1,0,1,-1,0,-1,-1],[1,1,0,1,0,0,-1,0,-1],[1,-1,1,4,3,1,-1,-1,1,1],[1,-1,1,4,3,1,-1,-1,1],[1,-1,1,4,3,0,-1,-1,1],[1,-1,1,3,3,0,-1,-1,1],[1,1,0,0,-1],[1,1,-1,0,-1,0,-1,1],[1,1,-1,-1,-1,0,0,0,0,1],[-1,1,1,1,0,0,0,0,-1],[1,1,-1,-2,-3,1,1,1,0,1],[-1,1,2,2,-1,0,-1,0,-1],[-1,1,1,2,-1,0,-1],[-1,1,0,1,-1,0,0,0,-1],[-1,0,0,1,-1,0,0,-1,-1],[-1,0,-1,0,-1,1,0,-1,-1],[-1,0,-2,-1,-1,1,1,-1,-1],[1,-1,1,3,2,1,-1,-1,1,2],[1,-1,1,3,2,1,-1,-1,1,1],[1,-1,1,3,2,0,-1,-1,1,1],[1,-1,-3,-2,-1,1,1,-2,-2],[1,-1,-3,-2,-1,1,1,-1,-2],[1,-1,-3,-2,-1,1,1,-1,-1],[1,-1,-3,-2,0,1,1,-1,-1],[1,-1,-2,-2,0,1,1,-1,-1],[1,1,0,0,0,0,0,1,-1],[1,1,-1,1,0,0,-1,1,-1,-1],[1,1,0,-1,-1,0,1,1],[1,1,0,-2,-1,0,1,1,0,1],[1,1,-1,-1,-1,0,0,1],[1,1,-1,-1,-2,0,1,1],[-1,1,2,2,-1,-1,-1],[-1,1,-1,0,-1],[-1,1,-2,-1,-1,1],[1,-1,0,2,1,1,-1,0,0,1],[1,-1,0,3,2,1,-1,-1,0,1],[1,1,0,1,0,-1,0,0,0,-1],[1,1,1,0,1,0,0,0,0,-1],[1,1,1,-1,0,0,0,0,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c34 : List (List ℤ) := [[1,1,0,2,2,-1,-1,-1,0,-1],[1,1,1,-1,0,1,1],[1,1,1,-1,-1,1,1,0,0,1],[1,1,1,-1,-1,1,1,1],[1,1,1,-1,-1,1,0,1,0,1],[1,-1,0,3,2,1,-1,-1],[1,0,1,1,0,1,0,0,1,1],[1,1,1,1,1,-1],[1,1,1,0,0,1],[1,1,1,0,0,0,1],[1,1,1,0,-1,1,1],[1,1,1,0,-1,0,1,1],[1,1,1,0,-1,1,0,1],[1,-1,-1,0,-1,0,0,0,-1],[1,-1,-1,0,-1],[1,-1,-1,0,0,0,0,-1,-1],[1,1,1,0,0,0,0,-1],[1,1,1,0,1,0,0,-1,-1],[1,1,0,-1,1,0,0,-1],[-1,1,1,0,1,0,-1,0,-1],[-3,1,3,0,-2,-2,1,0,-3],[-3,1,3,0,1,-2,1,-3,-3],[-2,1,2,0,-1,-2,1,-2,-2],[-2,1,2,0,-1,-2,1,-2,-4],[1,1,0,-2,-1,2,1,0,0,2],[1,1,0,0,1,0,1,-2],[1,-1,2,0,-1,2,-1],[1,1,0,0,1,0,1],[-1,1,1,0,0,-1,0,-1,-2],[1,0,0,-2,-1,1,1,0,-1,1],[3,-2,2,0,1,-3,1,-2],[-1,1,-1,0,-1,0,0,1,0,1],[-1,1,-1,1,-1,0,0,1],[-3,1,-1,3,1,-3,-2,1,0,-2],[-3,1,-1,3,1,0,-2,1,-3,-2],[-1,1,-1,-1,-1,1,0,1,-1,2],[-1,0,0,1,1,-1,-1,0,-1,-1],[-3,1,-1,3,1,-3,-2,1,-3,-5],[-1,0,0,1,1,-1,-1,0,-1,-2],[-1,0,0,1,1,-2,-1,0,-1,-2],[-1,1,-1,0,0,0,-1,1,0,1],[-1,0,0,1,1,-1,-1],[-1,1,-1,1,1,-1,-1],[-1,0,0,1,1,-1,0,-1,-1,-1],[1,0,-1,0,0,-1,0,1,1],[1,-1,0,0,0,-1,0,0,1],[-1,1,-1,0,0,0,0,1,-1,1],[-2,1,-1,0,1,0,0,1,-2,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c35 : List (List ℤ) := [[-2,1,-1,0,1,-2,0,1,-2,-1],[-1,1,-1,0,0,0,0,1],[-1,1,-1,-1,0,0,0,1,0,1],[-2,1,0,0,0,-1,0,1,0,1],[1,1,0,-1,-1,2,0,0,0,2],[1,1,0,1,0,-1,-1],[1,1,-1,1,1,-1,-1],[1,1,-1,1,0,-1,-1,1],[1,1,-1,0,-1,0,0,1,0,1],[-1,0,-2,-1,1,1,1,0,1],[1,1,1,1,1,0,-1,0,-1,-1],[1,1,1,0,0,1,0,0,-1],[1,1,0,-1,-1,1,1,0,0,1],[1,1,1,1,0,0,0,0,0,-1],[1,1,0,1,0,-1,0,0,1,-1],[1,1,0,0,-1,0,1,0,1],[1,1,0,1,1,0,0,0,-1],[1,1,1,1,0,1,-1,0,-1,-1],[1,1,0,1,0,0,-1,0,0,-1],[1,1,1,0,0,-1,0,0,-1],[1,1,0,-1,1],[-1,-1,0,0,0,1,0,1],[1,2,2],[-1,1,0,0,0,1,-1,-1],[-2,1,0,1,0,1,-2,-2,-2],[-2,1,0,1,-2,1,-2,-2,-2],[-1,1,0,0,0,1,-1,0,-1],[-2,1,0,1,-2,1,-2,0,-2],[1,0,1,-2,-1,2,1,0,1],[1,0,1,-1,-1,1,1,0,1],[1,0,1,-1,0,1,0,0,1],[1,0,1,-1,0,1,1,-1,1],[1,0,1,-1,0,1,1,0,1],[2,0,-1,0,1,0,-1,0,-1],[1,0,-1,1,0,-1],[1,0,-3,3,1,-3,-2,1,-3],[1,0,-2,2,0,-2,-1,1,-2],[2,0,-1,0,-1,0,-1,2,-1],[1,0,-1,1,0,0,-1,1],[1,-1,0,0,-1,-1,1,1,1],[1,-1,-1,1,1,-2,0,0,0,1],[1,-1,0,-1,0,0,1,0,0,1],[1,0,-1,1,0,0,-1],[1,-3,3,0,-2,-2,1,-3],[1,-2,2,0,-1,-2,1,-2],[-1,-1,1,1,-2,0,0,-1],[-1,-2,2,1,-3,-1,1,-2],[-1,-1,2,1,-1,-1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c36 : List (List ℤ) := [[1,-1,1,1,-1,-1,0,-1,-1],[-1,0,1,0,-1,0,0,-1],[1,-2,2,1,-2,-1,0,-2,-2],[1,-1,1,0,-1,0,0,-1,-1],[1,-1,0,0,-1,0,0,-1,-2],[-1,0,1,1,-1,-1,0,-1],[-1,-1,2,1,-1,-1],[1,-1,1,1,-1,-1,0,0,-1],[1,-2,2,1,-2,-1,0,-1,-2],[1,-1,1,0,-1,0,0,0,-1],[1,-1,1,0,-1,0,0,-1],[1,-3,3,0,-3,-2,1,-3,-2],[1,-2,2,0,-2,-2,1,-2,-1],[1,-2,2,0,-1,-2,1,-2,-1],[1,-2,2,0,-1,-2,1,-2,-2],[1,-1,1,0,0,-1,0,-1,-1],[1,0,-1,-1,1,0,-1,-1],[1,1,-1,-1,0,1,0,1],[-1,1,1,-2,-1,0,-1,-1],[-1,0,0,0,-1,1,0,0,-1],[1,1,1,0,-1,2,-1,0,0,1],[1,-3,-3,1,1,1],[1,-2,-2,0,1,1,-2,1],[1,-2,-2,1,1,1,0,1],[1,-3,-3,0,1,1,-3,1],[1,-3,-3,1,1,1,-3,1],[1,-2,-2,1,1,1,-2],[1,-3,-3,0,1,1,-2,-2],[1,-1,-3,1,1,1],[1,-2,1,0,-1,1,-1,1],[1,0,1,0,-1,1,-1,1],[1,0,1,0,-1,1,1,-1],[1,0,1,0,-1,1,1,1],[-2,1,0,-1,1,1,-1,-2,-2],[-1,1,0,-1,1,0,1,0,-1],[-2,1,0,-1,-1,1,1,0,-2],[-2,1,-2,-1,-1,1,1,0,-2],[-2,1,-2,-1,-1,1,1],[-2,1,-1,0,1,0,1],[1,-1,1,2,0,2,-1,0,0,1],[1,-1,1,2,0,2,-1],[1,-1,1,2,0,1,-1],[1,-1,1,1,0,1,-1],[1,-1,-2,0,-2,1,0,-1,-1],[1,-1,-2,0,-2,1],[-1,1,2,0,1,-1,0,-1,-1],[-1,-1,0,-1,1],[-1,-1,0,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c37 : List (List ℤ) := [[-2,1,1,-1,2,0,0,0,-1],[-2,1,-1,-1,2,0,0,0,1],[-3,1,-1,-1,2,-1,1,-3,1],[-3,1,-1,-1,2,-1,1,-3,-2],[-3,1,-1,-1,-1,-1,1,-3,-2],[-2,1,-1,-1,2,-1,1,0,1],[-2,1,1,-1,0,-1,1,-2,-1],[-1,1,-1,-1,2,0,0,-1,1],[-2,1,1,-1,0,-1,1,-2,-3],[-2,1,-1,-1,2,-1,1,-2,-1],[-2,1,-1,-1,0,-1,1,-2,-1],[1,1,-1,0,1,-1,0,1],[-1,2,1,0,1,-1,-1,0,-1],[-1,2,1,-2,1,1,-1,0,-1],[-1,1,-1,-1,2,1,-1,-1,1],[-1,2,-1,-1,3,0,-1,-1],[-1,1,-1,-1,2,1,-1],[-1,2,-2,-2,3,1,-1,-1,1],[-1,1,-1,-1,1,1,-1,-1],[-1,1,-2,-1,2,1,-1,0,1],[1,1,0,-1,0,1,0,0,1,2],[1,1,0,0,1,0,-1,0,1,1],[1,-1,2,1,0,1,-1,-1,0,-1],[1,1,-1,-1,0,0,1,1,0,1],[-1,2,1,0,1,-1,-1,0,-2],[1,-1,2,0,0,2,-1,0,-1,-1],[1,-2,0,0,-2,1,1,1,1],[1,1,0,0,-1,1,1,0,-1],[2,-1,-2,1,-1,1,-1,-2],[-2,1,2,-1,-1,-1,1,0,-2],[-2,1,2,-1,-1,-1,1,-2,-4],[3,-1,0,1,0,1,-1,0,-3],[-3,1,3,-1,0,-1,1],[-1,1,1,0,1,0,-1,-1],[-3,1,3,0,-2,-2,1,-3],[-1,2,1,1,1,0,-3,-1],[-3,1,-1,-1,2,-1,1,-3,-3],[-3,1,-1,-1,-1,-1,1,-3,-3],[-2,1,1,-1,0,-1,1,-2],[-2,1,-1,-1,2,-1,1,-2],[-2,1,1,-1,0,-1,1,-2,-2],[-2,1,-1,-1,2,-1,1,-2,-2],[-2,1,-1,-1,0,-1,1,-2,-2],[1,1,-1,0,1,-1,0,1,1],[-1,1,0,0,1,0,-1,-1],[-1,2,0,0,2,-1,-1,-1,-1],[-1,2,0,0,1,-1,-1,0,-1],[-1,1,0,-1,0,1,-1,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c38 : List (List ℤ) := [[1,1,1,-1,0,1,0,0,0,-1],[1,-1,1,1,1,0,-2],[1,-2,-1,0,-2,1,1,0,-1],[1,-1,1,1,1,0,-1,-1],[1,-1,1,1,0,0,0,-1],[1,1,0,-1,0,1,0,1],[1,-1,0,1,1,-1,-1],[1,1,0,0,0,1],[1,-1,1,0,1,1,-1],[2,-1,-2,1,-1,1,-1,0,-2],[-2,1,2,-1,-1,-1,1,-2],[-1,0,0,0,0,0,0,0,0,1],[-1,0,0,1,0,-1,0,0,-1],[-1,1,0,0,-1,1,0,0,-1,1],[1,-2,0,0,1,-2,0,1,0,-2],[2,-3,-1,0,1,-4,1,2,0,-3],[1,-1,0,0,0,-1,0,1],[1,0,1,-1,-1,1,-1,1,0,-1],[-1,0,0,1,1,0,-1],[1,-1,0,-1,0,0,0,1,1,-1],[-1,0,0,1,1,-1,-1,0,-1],[-1,1,1,1,0,1,0,0,-1],[1,0,0,-1,0,0,0,0,0,-1],[1,-1,-1,-1,1,-2,0,1,0,-2],[1,-1,-1,-1,1,-1,0,1,1,-1],[1,-1,0,0,1,-1,0,0,1],[2,-3,-1,0,3,-4,-1,2,2,-3],[1,-2,0,0,1,-2,0,1,1,-2],[-1,1,0,0,0,1,0,0,-1],[1,0,-1,-1,0,0,0,0,0,1],[1,-1,0,-1,-1,1,0,0,1],[1,1,-1,0,-1,0,1,0,0,1],[1,-1,0,1,0,1,0,0,0,1],[1,-1,0,1,1,1,-1,0,0,1],[1,1,-1,0,0,-1,1,0,0,1],[1,-1,0,1,1,0,-1,0,-1],[2,-1,-2,1,-3,1,-1,0,-2],[1,0,-1,1,0,1,0,0,1],[1,0,-1,1,1,1,-1,0,1],[1,1,-1,0,-1,0,0,-1],[1,1,-1,-1,-1,1,0,-1,1],[1,1,-1,-1,0,1,0,0,1],[1,1,0,0,0,1,-1,1,0,-1],[1,1,-1,-1,0,-1,1,-1],[1,1,0,0,0,1,-1,0,0,-1],[1,-2,-1,0,-3,-1,1,-1],[1,-2,-1,0,-2,-1,1,-1],[1,0,-1,-1,1,1,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c39 : List (List ℤ) := [[-1,1,-1,0,1,1],[1,-3,-4,-1,1,2,1,-4],[1,-2,-3,-1,1,1,1,-3],[1,-1,-2,-1,1,1,0,-2],[1,-2,-2,-1,1,1,1,-2],[1,-3,4,-4,-1,-3,2,1,-4,-4],[1,-2,3,-3,-1,-2,1,1,-3,-3],[1,-1,2,-2,-1,-1,1,0,-2,-2],[1,-1,1,-1,0,0,0,0,-1,-1],[1,-2,2,-2,-1,-1,1,1,-2,-2],[1,-1,1,-1,-1,0,1,0,-1,-1],[-1,0,1,-1,0,-2,1,0,-1,-1],[-1,-1,2,-2,0,-3,1,1,-2,-2],[1,1,-1,0,-1,0,0,-1,-1],[1,1,-1,0,-1,0,0,0,-1],[1,2,-2,-1,-2,0,1,-1,-2],[1,1,-1,-1,-1,0,1,0,-1],[1,1,-1,-1,-1,0,1],[1,1,-1,-1,-1,0,1,-1],[1,1,-1,-1,0,1,0,-1,-1],[-3,1,0,3,1,-2,-3],[-1,0,1,-1,0,-1,-1],[1,-2,-1,1,0,0,0,-1,-1],[-1,1,2,-1,1,-1,0,0,-1],[-2,-1,1,0,2,-2,1,0,-2],[-1,2,2,-1,1,-1,0,-1,-1],[-2,1,3,-2,2,-2,1,-2,-2],[-2,-1,1,0,2,-2,1,-2,-2],[-2,1,3,-2,2,-2,1,-2,-4],[-2,-1,1,0,2,-2,1,-2,-4],[-2,-3,1,0,2,-2,1,-2,-4],[-2,1,0,2,0,-1,-2],[-1,1,2,-1,1,0,-1,0,-1],[-1,2,2,-1,1,0,-1,-1,-1],[-1,2,2,-1,0,0,-1,-1],[2,-5,1,-3,2,0,-1,2,-2,-2],[2,0,1,-3,2,0,-1,2,0,-2],[1,-1,0,-1,1,-1,0,0,0,1],[-1,1,0,2,-1,1,0,-1,0,-1],[-1,2,0,2,-1,1,0,-1,-1,-1],[-2,1,-1,3,-2,2,1,-2,-2,-2],[-2,1,-1,3,-2,2,1,-2,-2,-4],[1,2,1,-1,0,-1,1,0,0,3],[1,2,1,-1,0,0,1,0,0,2],[1,0,-1,1,-1,0,0,0,1],[1,1,-2,1,-2,0,1,0,2],[-1,0,1,0,1,-1,0,-1],[1,-1,1,-1,-1,1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c40 : List (List ℤ) := [[1,1,-1,-1,0,-2,0,1,0,3],[1,3,-1,1,-2,0,0,1,0,3],[1,1,-1,1,0,0,-2,1,0,1],[1,1,-1,1,0,0,0,-1,0,1],[1,1,1,-1,0,0,0,1,0,1],[1,1,-1,1,0,0,0,1,0,1],[1,2,1,2,-1,1,0,-1,-1,-1],[1,-1,0,1,-1,0,-1,0,1],[1,2,1,0,-1,1,2,-1,1,-1],[1,2,1,0,-1,1,0,1,-1,1],[1,2,-1,2,-1,1,0,-1,-1,1],[-1,-1,-1,1,0,0,1],[-1,1,-1,1,-1,1,0,-1],[-1,2,1,-1,0,0,0,-1],[-1,0,1,-1,1,0,0,-1,-1],[-1,0,1,-1,1,0,0,-1,-2],[1,3,1,-1,0,-1,2,-1,0,1],[1,3,1,-1,0,0,2,-1],[-1,-1,1,0,1,0,-1],[-1,-1,1,0,1,0,-1,0,-1],[-1,1,-1,0,0,0,-1,-1],[-1,2,0,1,-2,-1,0,-1,2],[-2,1,3,-1,2,-2,0,-2,-4],[-2,-1,3,-1,2,-2,0,-2,-4],[1,-2,1,-1,0,0,0,-1,-1],[-1,2,0,1,1,-1,0,-1,-1],[-1,2,0,1,0,-1,0,-1],[-1,-1,2,-1,1,-1,0,-1,-2],[1,0,1,-1,1,-2,0,0,1,2],[1,0,1,-1,1,-1,0,0,1,1],[1,0,1,0,0,-1,0,0,1,1],[1,-1,1,0,1,-1,-1,0,1,1],[1,-2,1,-1,2,0,0,-3,-3],[1,-2,1,-1,2,0,0,-2,-2],[1,1,0,-1,1,-1,0,0,0,1],[-1,-1,2,-1,2,-1,0,-2,-3],[-1,1,-1,1,0,0,-1,-2],[1,0,1,0,0,-1,0,0,0,1],[1,1,1,0,0,-1,0,0,1,2],[1,0,1,1,0,0,0,-1],[1,1,0,-1,1,-1,0,0,1,2],[-1,1,0,1,1,0,-1,-1],[-1,0,0,1,0,1,0,-1,-1,-1],[-1,0,0,1,0,1,0,-1,0,-1],[-1,1,0,0,1,0,0,-1,-1],[-1,1,1,0,0,0,0,0,-1],[-3,1,2,-1,1,0,0,0,-3,-3],[-1,1,1,0,0,0,0,0,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c41 : List (List ℤ) := [[-1,1,0,1,0,0,0,0,0,-1],[-3,-2,-1,2,1,0,0,0,0,-3],[1,1,-1,-1,1,-2,0,0,0,2],[1,1,-1,1,1,0,-2],[1,1,-1,1,1,0,0,-2],[1,1,1,-1,1],[1,1,-1,1,1],[1,-4,3,2,-3,4,1,0,-5,-5],[1,-4,3,2,-3,4,1,0,-4,-4],[1,-3,2,1,-2,3,1,0,-3,-3],[2,-1,1,-1,-1,0,2,0,-1],[1,-3,2,1,-2,2,1,0,-3,-2],[1,-2,1,0,-1,1,1,0,-2,-1],[1,-2,1,0,-1,1,1],[-1,0,0,1,0,1,-1,0,-1,-2],[-1,-1,1,2,-1,2,-1,0,-2,-3],[1,-4,3,2,-3,4,1,0,-5,-9],[1,-4,3,2,-3,4,1,0,-4,-8],[1,-3,2,1,-2,3,1,0,-3,-6],[1,-1,1,0,-1,1,1,0,-1],[1,-3,2,1,-2,2,1,0,-3,-5],[1,-2,1,0,-1,1,1,0,-2,-3],[1,-3,2,1,-2,2,1,0,-2,-5],[1,-2,1,0,-1,1,1,0,-1,-3],[-1,0,0,1,0,1,-1,0,-1,-1],[2,1,1,1,-1,1,0,0,1,-1],[2,1,-1,-1,1,-1,0,0,1,1],[1,1,-1,0,0,1,0,1],[-1,-2,1,0,1],[1,2,-1,0,-1,0,-1,0,0,2],[1,2,-2,2,0,0,-2,0,0,2],[1,2,-1,2,-1,0,-1,0,0,2],[1,2,0,2,0,0,-2,0,0,2],[1,-1,0,0,0,0,-1,0,1],[1,-1,0,-1,0,-1,1,0,1],[1,-2,1,-1,0,-1,1,0,1],[1,1,-1,1,0,0,-1,1],[-1,1,-1,0,0,1],[-2,1,-2,1,0,1,0,0,-2],[-1,0,-1,0,0,1,0,0,-1],[-2,-1,-2,-1,0,1,2,0,-2],[1,-1,1,1,0,-1],[-3,2,-1,1,1,-1,0,-3,-4],[1,-1,0,-1,0,0,1,1],[-1,1,1,0,-1,1,-1,-1],[-3,2,-1,1,-2,2,-3,-3,-1],[-1,0,1,1,-1,0,-1],[1,-1,1,0,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c42 : List (List ℤ) := [[-1,2,1,-1,-1,0,-1,1],[-1,2,1,-2,-1,0,-1,2],[-1,2,1,-2,-1,0,0,1],[-1,1,1,1,-1,0,-1],[1,1,-1,3,3,-1,-1,-1,0,1],[1,1,-1,3,3,0,-1,-1],[3,-2,-3,0,0,1,1],[-1,1,-2,-2,1,1,0,0,-1],[-1,1,-3,-3,1,1,1,0,-1],[1,0,-2,-1,-1,0,1,1,1],[-1,1,-2,-2,1,1,0,-1,-1],[-1,1,-3,-3,1,1,1,-1,-1],[-1,1,-2,-2,1,1,0,-1,-2],[-1,1,-3,-3,1,1,1,-1,-2],[-1,1,-3,-3,0,1,1,-1,-1],[-1,1,-3,-2,0,1,0,-1,-1],[-1,1,-4,-3,0,1,1,-1,-1],[-1,1,-5,-4,0,2,1,-1,-1],[-1,1,0,-1,1,-1,1,0,-1],[-1,1,0,0,1,0,0,0,-1],[1,-1,1,2,1,1,-1,-1,0,-1],[1,-1,1,2,0,1,-1,0,0,-1],[1,1,1,0,-1],[1,-1,1,1,-1,1,0,0,0,-1],[1,-1,1,1,-1,1,0,0,-1,-1],[1,-1,1,1,-1,1,0,0,0,-2],[1,1,-1,0,1,0,0,0,0,1],[1,-1,1,0,-1,1,0,0,0,-1],[1,-1,1,0,-1,1,1,0,0,-1],[1,1,-1,1,1,0,-1],[1,-1,1,3,1,1,-2,0,0,-1],[-1,0,2,2,-1,-1,-1,-1],[1,1,0,-1,-2,1,1,1],[1,-1,0,2,2,0,-1,-1,0,-1],[1,1,0,0,-1,1,0,1,0,-1],[1,1,0,-1,1,0,0,0,-1],[1,-1,-1,0,1,1],[1,-3,-3,3,1,1],[1,1,-3,-3,3,1,1,-3,-3],[1,1,-2,-2,2,0,1,-2,-2],[1,2,-1,-2,0,0,1,-1],[-1,-1,-2,-1,2,1,1,-2,-2],[1,-1,0,1,1,-1,0,0,1],[1,-1,1,0,1,0,0,0,0,1],[1,0,-2,-1,1,1,0,-2,-1],[1,0,-2,-1,2,1,0,-2,-2],[1,1,-1,1,1,-1,0,0,1,-1],[1,1,0,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c43 : List (List ℤ) := [[1,1,-1,1,0,0,0,0,1,-1],[-1,1,-1,0,0,0,0,0,1],[-1,1,-2,-1,1,1,0,-2],[-1,1,-2,-1,2,1,0,-2,-1],[1,-2,-1,1,1,0,-2,-1],[1,-2,-1,2,1,0,-2,-2],[1,-1,-1,1,1,0,0,-1],[1,-3,-2,2,1,1,-3,-2],[1,-3,-2,3,1,1,-3,-3],[1,-2,-2,2,1,1,-2,-2],[1,-1,-1,1,0,1,0,-1],[1,-2,-1,0,1,0,-2,-2],[1,-4,-3,-1,1,1,-3,-3],[1,-2,-2,0,0,1,-2,-1],[4,-2,1,-5,2,-1,2,-2,-4,-3],[2,-1,-2,0,1,-3,1,-1,0,1],[-4,2,-1,1,-2,1,-2,2,0,-1],[2,-1,-2,0,1,0,1,-1,0,-2],[-1,1,0,1,-1,1,0,0,0,-1],[-2,1,0,2,-1,-1,-1,1,0,1],[-4,2,1,-1,-2,3,-2,2,0,-3],[-4,2,1,3,-2,3,-2,2,-4,-3],[-4,2,3,1,-2,1,-2,2,-4,-1],[-4,2,1,-1,-2,3,-2,2,-4,-3],[-4,2,3,1,-2,1,-2,2,-4,-5],[-4,2,1,-1,-2,3,-2,2,-4,-7],[-4,2,3,-3,-2,1,-2,2,-4,-5],[1,0,-1,1,0,-1,0,0,0,1],[1,0,-1,1,0,1,0,0,0,-1],[1,0,1,1,0,-1,0,0,0,1],[1,2,0,2,0,0,-2],[1,2,0,2,0,0,0,-2],[1,0,1,1,2,-1,-2,0,0,1],[1,2,0,2],[1,-1,0,-1,1,0,0,0,-1],[1,1,-1,0,0,1,0,0,0,-1],[1,1,0,1,0,0,0,0,0,-1],[1,1,0,1,-1],[1,1,-1,0,-1,1,1,0,0,-1],[-1,1,0,0,1,0,0,-1,-2],[-1,1,1,0,0,1,-1],[-1,2,3,0,-1,1,-1,-1],[-1,1,0,0,1,0,0,-1],[1,-1,1,0,1,1,0,0,0,-1],[-1,0,1,1,-1,-1,0,-1,1],[-1,2,1,1,1,0,-1,0,-2],[-1,0,1,1,-2,-1,0,0,1],[-1,2,2,1,0,0,-1,-1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c44 : List (List ℤ) := [[1,-2,-1,-1,0,0,1,0,1],[3,-5,-4,-2,-3,5,1,-1,0,-5],[3,-4,-2,-1,-3,4,-1,1,0,-4],[1,-1,0,1,0,0,-1],[-1,0,0,-1,0,0,1],[-3,-1,-2,-4,0,1,2,1,0,-1],[1,1,0,0,1,0,0,0,0,-1],[-1,1,1,0,0,-1,1],[1,-1,0,0,-1,1,-1],[-1,1,2,0,-1,-1,1,-1,1],[-1,1,2,0,-2,-1,1,-1,2],[-1,1,2,0,-2,-1,1,0,1],[-1,1,1,0,-1,-1,1,-1],[-1,1,1,0,1,-1,1,-1],[-1,1,0,-1,0,0,-1,1],[1,1,0,0,0,0,-1],[-1,1,-1,0,0,0,0,0,-1],[-1,1,-1,0,0,-1,1,0,-1],[-1,1,-2,-1,0,0,1,0,-1],[-1,0,-1,0,-1,1],[-1,1,1,2,0,0,-2,0,-1],[2,-1,-1,1,0,1,-1,-2,-2],[-2,1,-1,-1,-1,-1,1,-2,-1],[1,1,-2,0,0,-2,1,1,0,2],[1,1,-2,0,0,0,1,1],[1,1,-2,0,0,-2,1,1,1,2],[1,1,-2,0,0,-1,1,1,1,1],[1,1,-1,0,0,-1,0,1,1,1],[1,1,-1,0,0,-1,1,1,1,1],[1,-4,5,-2,-1,4,-2,-3,-3,-8],[1,-3,3,-2,-1,3,-1,-2,-2,-6],[1,0,0,-1,-1,0,0,0,1],[1,0,0,-2,-1,0,-1,1,1,1],[1,-3,3,-1,-1,3,-1,-2,-2,-5],[1,-2,2,-1,-1,2,-1,-1,-1,-3],[1,-1,1,-1,-1,1,0,-1,0,-1],[1,-2,1,-1,-1,2,0,-1,-1,-3],[1,-1,0,-1,-1,1,0,0,0,-1],[-1,0,1,1,1,0,-1,0,0,-1],[-1,0,1,0,1,0,-1,0,-1,-1],[-1,0,1,-1,0,0,0,0,-1,-1],[-1,-1,2,0,1,1,-1,-1,-2,-3],[-1,1,0,-1,0,-1,0,1,0,1],[-1,1,0,-1,0,-1,-1,2,0,1],[1,-2,-1,0,0,1,1,-1,-1],[1,-1,1,1,0,1,0,-1,0,-1],[1,1,-1,0,0,0,0,1],[1,-1,-1,0,-1,0,1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c45 : List (List ℤ) := [[1,-1,2,1,0,2,-1,-1,0,-2],[1,1,-1,-1,0,-1,1,1,0,1],[1,1,0,-1,0,-1,0,0,1,1],[1,-1,2,2,0,2,-1,-1,-1,-2],[1,1,-1,-2,0,-1,1,1,1,1],[1,1,-2,-1,0,-1,1,1,1,1],[-1,1,0,0,1,0,-1,-1,-1],[-1,1,0,0,1,0,-1,-1,-2],[-1,2,0,0,1,-1,-1,-1,-2],[-1,1,-1,0,0,0,-1,-1,-1],[1,1,1,1,0,0,-2,-1,-1],[1,-1,1,1,-1,1,-1,1,0,-1],[1,-1,1,1,0,0,-1,1],[1,-1,1,2,-1,2,-1,1,-1,-2],[1,-1,1,2,0,1,-1,1,-1,-1],[-2,1,0,-1,-1,-1,1,-2,-1],[-1,1,1,0,1,-1,0,0,-2],[1,-2,-2,0,-2,1,1,1,3],[-1,1,1,0,1,0,-1,0,-2],[1,-2,-2,0,0,1,1,1,1],[1,1,-1,-1,0,0,0,1,1,1],[1,-1,-2,-1,0,1,1,1,1],[1,-3,-1,-1,1,2,1],[1,2,-1,0,1,-1,-1,-1,0,3],[1,2,-1,1,1,-1,-1,-1,0,3],[1,2,-1,1,2,-1,-2,-1,0,3],[2,-3,-4,1,4,1,-1],[2,-3,-2,1,2,1,-1],[2,-1,-2,-1,2,1,-1],[1,1,-1,-1,1,-2,1],[2,-1,-3,-2,1,2,1,-1,-4,-4],[2,-1,-3,-2,1,2,1,-1,-2,-4],[2,-1,-3,-2,1,2,1,-1,-2,-2],[2,-1,-1,-2,1,2,1,-1,-2,-2],[2,-1,-1,-2,1,0,1,-1,-2,-2],[2,-1,-1,-2,1,0,1,-1,-2],[1,0,1,-1,0,0,0,0,-1],[-2,1,-1,0,-1,2,-1,1,0,-2],[-2,1,-1,0,-1,2,-1,1,-2,-2],[-2,1,-1,2,-1,0,-1,1,0,-2],[-2,1,-1,0,-1,2,-1,1,-2,-4],[-2,1,-3,0,-1,2,-1,1,-2,-4],[1,1,1,-1,-1,1,-2,1,-1],[1,-3,-3,-4,-1,4,2,1,-4,-3],[1,-2,-2,-3,-1,3,1,1,-3,-2],[1,-1,-1,0,-1,0,1,0,0,1],[1,-1,-1,0,0,0,0,0,0,1],[1,0,1,-1,-1,1,-1,1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c46 : List (List ℤ) := [[1,-1,0,-1,-1,1,1],[-1,0,-1,0,1,0,0,0,0,-1],[-1,0,-1,1,0,-1,1,0,1],[-1,-1,-2,-2,0,2,1,1,-2,-3],[-1,-1,-1,0,1,0,1,-1,-1],[1,-1,0,1,1,-2,-1,0,1,2],[1,-1,0,1,1,-1,-1,0,1,1],[1,0,1,0,0,0,1],[1,-1,1,0,0,0,1],[1,1,-1,0,0,0,-1,1,0,1],[1,1,-1,1,0,-1,-1,1,1,1],[1,-1,1,0,0,1,1,-1,0,-1],[-1,1,0,0,-1,1,-1],[1,1,0,-1,-1,2,1,0,-1],[1,1,1,-1,-1,1,2,0,-1],[1,-1,0,1,1,-1,-1,0,1],[1,1,-1,0,-1,1,0,1],[1,1,-1,1,-1,0,0,1,1],[1,-1,1,0,1,0,0,-1],[-1,1,-1,0,1,1,-1,0,-1],[-1,1,-1,0,1,1,0,0,-1],[1,-1,1,1,0,0,0,0,1,-1],[1,-1,2,1,1,0,-1,-1,1,-1],[-1,1,-1,0,1,0,0,-1,-2],[-1,0,-1,0,0,1,0,-1,-1],[-1,-1,-1,0,-1,1,1,-1],[1,-1,-2,-1,2,1,0,-2,-1],[1,0,1,1,0,-1,-1,0,1,1],[1,0,1,1,0,-1,0,-1,1,1],[1,0,1,1,0,-1,0,0,1,1],[1,-1,-2,0,1,1,0,-2,-1],[1,-1,-2,0,2,1,0,-2,-2],[1,-1,-1,0,1,1,0,0,-1],[1,-2,-3,0,2,1,1,-3,-2],[1,-2,-3,0,3,1,1,-3,-3],[1,-2,-2,0,2,1,1,-2,-2],[1,-1,-1,0,1,0,1,0,-1],[1,-1,1,1,0,0,0,-1,1],[1,-1,-2,-1,2,1,1,-1,-2],[1,1,0,0,0,-1,1,0,1],[1,0,-1,-1,1,0,0,-1,-1],[1,-1,-1,0,1,0,0,-1,-1],[1,-2,-1,0,1,0,1,-1,-1],[1,-1,-1,-1,1,1,0,-1,-1],[1,-2,-1,-1,0,1,-1,-1],[1,-1,-1,0,-1,1,-1],[1,-1,-1,1,0,0,-1,-1],[1,-1,-1,1,0,0,-1,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c47 : List (List ℤ) := [[1,-1,1,-2],[-1,1,-1,0,1,-1,-1,-1],[-1,1,0,1,-2,1],[-1,1,0,0,-1,1,-1,-1],[-1,1,-1,0,1,0,-1,-1],[-2,-1,2,0,0,1,-2,-2],[1,1,0,-1,1,-1,-1,1,1],[1,1,0,-1,1,-1,0,0,1],[1,-1,-1,2,-1,2,0,-1,-1,1],[1,1,0,-1,1,-1,0,1,1],[1,1,0,0,-1,0,0,-1,-2],[1,0,-1,1,-2,0,0,1],[-1,-1,2,-1,2,0,-1,-1],[1,-1,1,-1,-1,1,1],[-1,1,-1,1,-2,0,1,1],[-1,0,-2,1,0,1,1],[-1,-1,0,0,-1,1,0,-1,-2],[-1,1,-1,0,-2,1,1,1],[1,-1,1,-2,0,0,1],[1,-2,1,-2,0,1,1],[1,1,-2,2,0,0,-1,1],[1,1,-2,2,0,2,-1,1],[1,-2,1,0,2,-1,1,-1,-1],[1,-2,1,0,1,-1,1,0,-1],[-1,1,0,0,0,1,-1],[1,0,-1,0,-1,-1,1,1],[-1,1,1,1,0,0,-1,-1],[-1,1,-1,0,0,1,-1,-1],[-1,1,1,1,0,0,-1,0,-1],[-1,2,-2,0,-1,1,-1,-1,-1],[-1,1,-2,0,0,1,-1,-1,-1],[-1,2,1,0,-1,0,-1],[-1,1,1,0,-1,0,-1,-1],[1,-1,-1,1,1,0,-1,0,0,1],[1,2,-1,0,-1,0,0,-1,-3],[1,1,-1,0,-1,0,0,0,-2],[-1,-1,2,1,0,-1,0,-1],[-1,0,1,1,0,-1,0,-1,-1],[-1,-1,1,1,1,-1,0,-1],[1,-1,-1,0,0,0,0,0,-2],[1,-2,-1,0,0,-1,1,0,-3],[1,-1,-1,1,1,0,-1,0,0,-1],[1,1,-3,-2,0,0,1,0,1],[1,1,-2,-2,0,0,1,0,1],[1,-2,-1,1,1,0,1,0,0,-1],[1,1,-2,-2,1,0,1,0,1],[1,1,0,-1,-1,1,-1,1,0,1],[1,-2,-1,3,3,-2,1,-2,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c48 : List (List ℤ) := [[-1,0,1,2,-1,0,-1],[-2,-1,-1,1,1,1],[-2,1,-1,1,1,1],[-2,1,-3,-1,3,1,2],[1,1,-1,0,0,-1,0,0,1,1],[1,1,-1,1,0,-1,0,0,2,1],[1,1,0,0,0,0,-1,0,1,1],[1,-1,0,0,-1,0,0,1],[1,-2,-2,-1,2,1,1,-1,1],[-1,0,0,1,0,0,0,-1,-1],[-1,-1,0,1,0,1,0,-1,-1],[-1,-1,2,0,-2,1,1,1,-1],[-1,0,1,1,1,0,-1,-1,-1],[-1,1,0,0,0,-2,1],[-1,1,0,-3,0,1,1],[-1,1,0,-2,0,1,1],[1,-1,1,0,0,1,-1],[-1,1,-1,-1,1,-1,1],[1,-1,1,-1,-1,1,0,0,0,1],[1,-1,1,1,1,1,-1,-1],[1,-1,1,-2,-1,1,0,0,0,1],[1,-1,1,0,-1,1,0,0,0,1],[1,-1,0,1,-1,0,0,1],[1,-1,1,0,-1,1,0,0,-1],[1,-1,1,-2,-2,1,1,0,0,1],[1,-1,1,1,-1,-1],[1,-1,1,1,0,1,-1,0,0,1],[-1,0,1,1,1,-1,0,-1,-1],[1,-1,-1,0,-1,1,0,1,1],[-1,0,2,2,-1,-1,-1,0,-1],[1,1,-2,-2,0,1,1,0,-1],[1,-3,-3,0,1,1,0,1],[3,-1,4,-2,1,-4,1,-1,-3,-7],[3,-1,4,-2,1,-4,1,-1,0,-7],[3,-1,4,-2,1,-4,1,-1,0,-4],[-3,1,-1,-1,-1,1,-1,1,0,1],[3,-1,1,-2,1,-4,1,-1,0,-4],[-1,1,0,0,-1,1,-1,1],[-3,1,2,-1,-1,1,-1,1,0,-2],[-3,1,2,2,-1,1,-1,1,-3,-2],[-3,1,2,-1,-1,1,-1,1,-3,-2],[-3,1,2,2,-1,1,-1,1,-3,-5],[-3,1,2,-1,-1,1,-1,1,-3,-5],[-3,1,5,-1,-1,-2,-1,1,-3,-8],[2,-1,3,-1,1,-3,1,-1,-2,-5],[2,-1,3,-1,1,-3,1,-1,0,-5],[2,-1,3,-1,1,-3,1,-1,0,-3],[-1,1,-1,-1,-1,1,0,0,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c49 : List (List ℤ) := [[2,-1,1,-1,1,-3,1,-1,0,-3],[-2,1,1,-1,-1,1,-1,1,0,-1],[-2,1,1,1,-1,1,-1,1,-2,-1],[-2,1,1,-1,-1,1,-1,1,-2,-1],[-2,1,1,1,-1,1,-1,1,-2,-3],[-2,1,1,-1,-1,1,-1,1,-2,-3],[-2,1,3,-1,-1,-1,-1,1,-2,-5],[1,1,-1,0,0,1,-1,0,0,1],[1,1,-1,0,0,1,0,-1,0,1],[1,1,-1,0,0,1,0,0,0,1],[1,-1,2,-2,0,-2,1,0,0,-2],[1,-2,1,-2,0,-2,1,1,0,-1],[1,-1,0,-1,0,-1,0,1],[1,-1,0,0,0,-1,0,1,1],[1,-1,0,-1,0,0,0,1,1],[1,0,0,-1,-1,0,0,1,1],[1,-1,1,0,0,-1,0,0,1],[1,-1,0,-1,0,0,0,0,0,1],[1,1,-1,-2,-1,1,1,0,0,1],[2,1,1,2,1,-1,-1,1,0,-1],[2,1,-1,-2,-1,1,1,1,0,1],[-1,1,-1,0,-1,0,1,0,-1],[1,-1,3,1,1,-1,1,-1,3],[1,-1,3,1,1,0,1,-1,3],[1,0,1,0,0,0,1,-1,1],[1,0,1,0,0,0,1,0,1],[1,1,-1,-1,-1,1,0,0,-1,1],[-1,1,0,0,-1,1,0,1],[1,1,-2,0,-1,1,-1,1,-2,1],[1,1,-1,1,0,0,-1,1,-1],[-1,1,0,1,-1,0,0,1],[-1,1,-1,0,0,1,0,1],[-1,-1,-1,0,0,0,1,-1],[1,-3,-2,-1,-3,2,1,0,1],[1,-2,0,0,-1,0,1,0,1],[-1,-1,-1,0,1,1,1],[1,2,-1,0,1,-1,-1,-1,0,2],[1,2,-1,1,1,-1,-1,-1,0,2],[1,2,-1,1,2,-1,-2,-1,0,2],[2,-3,-4,1,-3,1,-1,0,2],[1,1,0,-1,-1,1,1],[-2,-1,-2,1,2,1,1],[1,-3,-5,-1,-3,2,1,0,1],[1,-3,-4,-1,-2,2,1,0,1],[-1,-1,0,1,0,1],[1,0,-1,1,0,0,0,0,1,1],[1,0,-1,1,1,0,-1,0,1,1],[-2,3,2,3,-2,-2,1,-2,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c50 : List (List ℤ) := [[-2,1,2,1,-2,0,1,-2,-1],[-2,-1,2,1,-2,0,1,-2,-3],[-1,-1,1,0,-1,1,0,-1,-2],[-1,-1,1,0,-1,0,1,-1,-2],[1,0,1,0,-1,0,0,-2,-2],[1,-2,2,1,-2,0,1,-2,-2],[1,-2,1,1,-2,0,1,-2,-1],[1,-2,1,1,-2,0,1,-1],[-3,4,-1,3,4,-3,-2,1,1,-3],[-1,1,0,1,1,-1,0,0,0,-1],[-3,2,1,3,2,-3,-1,2,-1,-3],[-3,1,-1,3,1,-3,1,1,-2,-3],[-3,-1,1,3,2,-3,-1,2,-4,-3],[-3,-2,-1,3,1,-3,1,1,-5,-3],[-3,-2,2,3,1,-3,1,1,-5,-3],[-1,-1,0,1,0,-1,1,0,-2,-1],[-3,-4,1,3,-1,-3,2,2,-7,-3],[1,0,0,-1,0,1,0,0,1,1],[1,-3,-1,4,1,-4,1,1,-5,-5],[1,-3,-1,0,1,0,1,1,0,-1],[1,-3,-1,4,1,-4,1,1,-4,-4],[1,-3,-1,3,1,-3,1,1,-3,-3],[1,-3,-1,3,1,-4,1,1,-4,-4],[1,-3,-1,3,1,-4,1,1,-4,-3],[1,-3,-1,2,1,-3,1,1,-3,-2],[1,-3,-1,0,1,-1,1,1],[1,-3,-1,2,1,-3,1,1,-2,-1],[1,1,0,-1,0,0,-1,-1],[1,-2,1,-2,0,1,-2],[1,-2,1,-2,0,1,0,1],[-1,2,-1,2,-1,0,-1,-1,2],[-1,1,0,1,-1,0,0,0,1],[-3,2,1,2,-3,-1,2,-3,2],[-3,1,-1,1,-3,1,1,-3,1],[-3,0,-1,1,0,1,1],[-3,0,1,-1,0,2,2],[1,-3,-1,1,-4,1,1,-4],[1,-3,-1,1,-3,1,1,-3],[1,-3,-1,1,-3,1,1,-2,1],[1,0,-1,0,0,-1],[1,-1,1,2,0,0,-1,-1,-1],[2,-1,0,1,0,1,-1,0,-2],[1,0,-1,0,-1,0,0,-1,-1],[1,-1,1,2,-1,0,-1,-1],[-1,0,1,1,1,-1,0,0,-1],[-1,2,2,-1,0,-1,-1],[-1,1,2,-1,0,-1],[1,-1,-1,1,1,0,-1,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c51 : List (List ℤ) := [[1,-1,-1,1,1,0,0,-1,-1,1],[1,-1,-1,1,1,0,0,0,-1,1],[1,0,1,0,-1,-1,1,-1],[1,1,-1,0,-1,-1,1,-1,-1],[-1,1,0,1,-1,0,0,-1,-2],[1,1,-1,-2,-2,1,0,1,1,1],[1,1,-1,-1,-1,1,0,0,1,1],[1,1,-1,0,-1,1,0,0,1,1],[1,-1,-3,-3,1,1,1,1,1],[-1,1,1,1,-1,0,0,-1,-1],[-1,1,-2,-1,-1,1,1,-1,-1],[1,-1,1,4,4,-1,-2,-1,-1],[1,-1,1,4,4,0,-2,-1],[1,1,-1,-3,-3,1,1,1,1,1],[-1,1,2,2,-1,-1,0,-1],[-1,1,2,3,-1,-1,-1,-1],[-1,1,1,2,-1,-1],[1,-2,-1,-1,1,0,-1],[-1,1,1,-1,-1,0,-2,-1],[1,-3,-2,-1,1,1,-1,-1],[1,-3,-2,-1,1,1,-1],[-1,1,1,-1,0,-1,-2,-1],[-1,2,2,0,-1,-1,-1,-1],[-1,2,2,-1,-1,-1,-1],[1,-2,-1,0,1,0,1,1],[1,-1,0,-1,0,0,-2],[1,-2,-2,0,1,1,-1],[1,0,-2,-1,1,1,-1],[1,-1,0,1,0,0,1,-1],[1,1,-1,0,0,0,1,0,1,1],[1,2,-1,1,1,-1,1,-1,-1,1],[1,2,1,1,1,-1,1,-1,1,-1],[1,2,1,1,1,-1,-1,1,-1,1],[-1,1,1,1,-1,-1,0,-1,-1],[1,2,1,3,1,-1,-1,-1,-1,-1],[1,-3,3,-4,-1,1,2,1,1,-3],[1,-2,2,-3,-1,1,1,1,1,-2],[1,-2,0,-2,-1,1,1,1,1],[-1,0,2,-1,0,-1,1,0,-1,-2],[-1,-1,3,-2,0,-1,1,1,-1,-3],[1,0,-1,0,0,0,0,1],[1,-1,-2,-1,1,0,1,1],[1,-2,-2,0,1,0,1,1],[1,-1,-2,-1,1,1,0,1],[1,-2,-2,-1,1,1,1,1],[-1,1,1,1,-1,-1],[1,-3,5,-5,-1,0,2,1,-5,-4],[1,-3,4,-4,-1,0,2,1,-4,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c52 : List (List ℤ) := [[1,-2,3,-3,-1,0,1,1,-3,-2],[1,-1,2,-2,-1,0,1,0,-2,-1],[1,-1,1,-1,0,0,0,0,-1],[1,-3,3,-4,-1,1,2,1,-3,-2],[1,-2,2,-3,-1,1,1,1,-2,-1],[1,-1,1,-2,-1,1,1,0,-1],[1,-2,1,-2,-1,1,1,1,-1],[-1,1,1,0,0,-1,0,0,-1,-2],[-1,0,1,0,1,-1,0,0,-1,-2],[-1,0,2,-1,0,-1,1,0,-2,-3],[-1,-1,3,-2,0,-1,1,1,-3,-4],[1,1,-1,0,-1,0,0,-2,-1],[1,2,-2,-1,0,0,1,-1,-2],[1,-1,0,1,1,1,-1,0,-1,1],[1,2,0,0,-1,1,1,-2,2,1],[1,-2,0,1,1,1,-1,1,-2],[1,-2,1,1,0,1,-1,1,-2],[1,-2,1,1,1,1,-2,1,-2],[1,1,1,0,-1,-1,0,1,0,1],[1,1,2,0,-1,-1,-1,1,-1,2],[-1,1,0,0,1,-1,-1,1,1],[-2,0,0,1,2,-1,-2,1,2],[-1,0,0,-1,1,1,-1,-1,1],[-1,2,-2,-1,2,-1,0,1,3],[-2,0,-2,1,2,-1,0,-1,2],[-1,2,0,-1,1,-1,-1,1,2],[1,-2,1,1,-1,1,1,-1,-2],[1,-2,1,1,-1,1,0,-1,-2],[-1,1,0,-1,1,0,0,0,1],[-1,2,-1,-1,2,-1,0,1,2],[-1,3,-1,-1,3,-2,0,1,3],[-1,3,0,-1,3,-2,0,1,3],[-1,1,0,-1,1,-2,1,1,1],[-1,0,0,-1,0,-2,1,1],[1,1,-1,1,1,0,0,-1,1,-1],[1,1,0,1,0,1,0,-1,1],[1,1,-1,1,1,0,1,-1,1,-1],[1,-1,0,0,0,1,0,-1,-1],[3,1,0,-2,0,1,0,-1,-2],[3,-1,3,-1,2,2,3,-2,-1],[3,1,3,-2,1,1,3,-1,-2],[3,1,-1,-2,1,1,0,-1,-2],[3,-1,1,-1,-1,2,0,-2,-1],[3,1,2,-2,-2,1,0,-1,-2],[1,-2,1,0,1,1,-2,1,-1,1],[-3,1,0,1,0,-2,3,-1,1],[3,-2,2,1,-2,1,0,-1,-2],[3,-2,3,1,-2,1,0,-1,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c53 : List (List ℤ) := [[1,-1,1,-1,0,1,-1,1,0,1],[-1,-1,0,-1,0,-1,1,1,-1],[2,0,0,-1,1,1,0,-1,1],[2,0,-1,-1,1,1,0,1,-1],[2,0,2,-1,1,1,0,1,-1],[2,0,0,-1,-1,1,0,1,-1],[-1,0,0,-1,0,1,1,1,-1],[1,0,0,0,1,1,-1,-1,-1,1],[1,0,0,0,0,2,0,-2,0,2],[1,0,-2,0,1,1,1,-1,-1,1],[1,0,0,0,1,1,-1,-1,1,1],[1,0,0,0,1,1,1,-1,-1,1],[1,0,0,2,-1,2,1,-2,-1,2],[1,0,-1,1,0,1,1,-1,-1,1],[1,0,0,1,0,1,1,-1,-1,1],[1,2,0,0,-1,-1,-1,1,1,1],[1,1,0,1,0,0,0,-1,1],[1,2,2,2,-1,-1,-1,-1,1,1],[1,2,0,0,-1,-1,1,-1,1,1],[1,2,0,-1,-1,1,1,2,1,-1],[1,2,0,0,-1,1,1,2,1,-1],[1,1,1,0,-1,1,0,1,1],[1,0,1,0,0,1,-1,0,1],[1,1,1,1,-1,-1,0,0,1,1],[-1,0,1,-1,-1,1,0,1,1],[1,1,-1,-1,1,1,0,0,-1,-1],[1,1,-1,-1,1,1,0,0,0,-1],[1,1,-2,0,1,1,1,-1,-2,-1],[1,1,-2,0,1,1,1,-1,-1,-1],[1,1,-1,1,0,0,1,-1,-1],[1,0,0,0,1,0,-1,-2,-1],[-1,0,-1,0,1,0,1,0,-1],[1,1,0,0,1,-1,-1,-2,-1],[2,-1,2,0,2,1,-4,-3,1],[1,1,1,0,0,-1,-1,-2,-1],[1,1,-1,1,1,0,0,-1,-2,-1],[1,1,-1,1,1,0,0,-1,-1,-1],[-1,1,0,-1,0,0,0,2,1],[-1,1,0,0,1,-1,0,-1,-1],[1,0,-1,-1,0,1,1,-1,-2],[1,0,-1,-1,0,1,1,-1,1],[1,-1,-2,0,1,1,1,-1,1],[-1,-1,-1,0,1,-1,0,1,-1],[-1,-1,-1,0,1,-2,0,1,-1],[-1,-1,-2,0,1,-3,1,1,-2],[-1,0,1,0,1,0,1,1,1],[1,-1,0,-2,1,1,-1,1,1,-2],[-1,0,0,0,1,0,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c54 : List (List ℤ) := [[-1,0,0,0,1,0,-1,1,1],[1,0,-2,0,1,0,1,0,-1],[1,-1,0,-2,1,1,-1,1,1,-1],[1,1,0,-2,1,1,-1,1,1,-2],[-2,0,0,-1,1,0,-1,-1,1],[-2,0,-2,-1,1,0,1,-1,1],[1,-2,0,-2,1,1,-1,1,-1,1],[1,-1,-1,-1,1,1,0,0,-1,1],[1,-2,0,0,1,1,-1,-1,1,1],[1,-2,0,0,1,1,-1,1,-1,1],[1,-1,-1,0,1,1,0,0,-1,1],[1,1,0,0,1,-1,2,0,-1],[1,1,0,0,1,-1,1,0,-1],[-1,-1,-1,0,0,1,0,-1,1],[-2,-2,-1,0,0,1,0,-1,1],[-1,0,-1,-1,0,1,0,-1,1],[-1,0,0,-1,0,1,-1,0,1],[-1,0,2,-1,0,1,-4,2,2],[-1,0,0,0,0,0,-1,0,1],[-1,1,-1,0,0,-1,1,0,1],[-1,1,-1,0,0,-1,2,-1,2],[-1,3,-1,-1,0,-2,4,-2,4],[1,1,0,-1,0,-1,1,0,1],[-1,0,-1,0,0,0,1,-1,1],[-1,2,-1,-1,0,-1,3,-2,3],[-1,2,-2,-1,0,-1,2,-1,2],[-1,1,0,-1,0,0,1,-1,1],[-1,2,-1,-1,0,-1,2,-1,2],[-1,3,0,-1,0,-2,3,-2,3],[-1,3,0,-1,0,-2,4,-2,3],[-2,0,0,1,0,-1,2,-1],[-1,1,0,0,0,-1,1,-1,1],[-1,1,0,0,0,-1,2,-1,1],[-1,1,0,0,1,-1,2,-1,1],[2,0,-1,-1,2,1,-1,-1,-1],[2,2,-2,-1,0,-1,2,1,-2],[2,2,-1,-1,2,-1,-1,1,-1],[2,2,0,-1,2,-1,-2,1,-1],[2,0,1,-1,0,1,0,1,-1],[-2,0,1,1,0,-1,2,-1,1],[-2,0,1,1,2,-1,-1,-1,1],[1,0,1,0,0,2,-2,0,1,1],[1,0,1,0,-1,2,-1,0,1,1],[1,0,0,0,0,1,-1,0,0,1],[-1,0,0,0,1,0,1,0,-2],[1,0,1,0,1,-1,1],[-1,1,-1,0,0,0,2,2],[-1,2,-1,-1,0,0,1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c55 : List (List ℤ) := [[1,1,0,-1,0,-1,1,1],[1,0,0,0,1,-1,-1],[-1,1,-1,-1,0,0,2,2],[-1,2,0,-1,0,-1,2,2],[1,0,-1,0,1,-1,1,1,-1],[1,1,-1,0,1,-1,1,0,-1],[1,-1,0,-1,1,1,-1,1,1,-1],[-2,0,1,-1,0,1,0,-1,1],[1,1,-1,0,0,-1,2,0,-1],[2,2,-1,0,2,-2,0,-1,-1],[-1,-1,1,-1,-1,2,-1,1,1],[-1,-1,1,0,-1,1,-1,1,1],[1,1,0,-1,1,1,-1,1,-1,-1],[-1,0,1,-1,-1,1,-1,1,1],[-1,0,-1,0,0,0,2,0,-1],[-1,1,2,-1,0,0,2,2],[-1,2,3,-1,0,-1,3,3],[-1,1,3,0,0,-1,3,2],[-2,2,1,-2,0,0,1,1],[1,0,1,-1,-1,1,1,-1],[-1,-1,-1,1,2,0,-1,2],[1,1,1,-1,-1,0,1,-2],[1,0,1,0,0,1,-1,-2,-1,1],[1,0,1,1,0,1,-1,-2,-1,1],[1,0,1,0,0,2,-1,-2,-1,1],[1,0,1,0,0,1,-1,-1,-1,1],[1,0,2,0,-1,2,-1,-2,-1,2],[1,0,0,0,0,1,0,-1,-1,1],[1,0,1,0,0,1,-1,-1,0,1],[1,0,1,0,0,1,0,-1,-1,1],[-1,0,0,0,0,-1,0,1,1],[1,1,1,-3,-2,0,0,-3,1],[2,2,2,-5,-3,0,-1,-5,1],[1,1,1,-2,-2,0,0,-3,1],[2,2,2,-3,-3,0,-1,-5,1],[-1,-1,0,0,1,0,0,1],[1,-1,-1,-1,1,2,0,0,2,-1],[1,0,0,-1,1,1,-1,0,1],[-2,-2,0,-1,1,0,1,1,-1],[-2,-2,0,-1,1,-2,1,1,-1],[-1,-1,0,1,0,-1,1,-1],[-2,0,0,-1,1,0,-1,1,-1],[1,0,1,-1,-1,0,0,-2,1],[2,0,2,-1,-1,0,-1,-3,1],[-1,0,-1,0,1,0,1,1,-1],[-2,0,0,1,1,-2,1,1,-1],[-1,0,0,1,0,-1,1,1],[-1,0,0,1,1,-1,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c56 : List (List ℤ) := [[1,0,-2,0,1,-2,1,-2],[1,0,-1,0,1,-1,0,-1],[1,1,-1,0,1,-2,0,-2],[1,1,-1,0,0,-2,0,-2],[-1,0,-1,0,1,-1,1,-1],[-2,2,-2,-2,1,0,1,-1,1],[1,0,0,0,0,0,0,1,-1],[-2,1,-2,-2,1,0,1,-1,1],[-2,1,-2,-2,1,1,1,-1,1],[-2,2,0,-2,1,0,-1,1,2],[-1,2,-1,-1,2,-1,-1,1,2],[-2,1,0,-2,1,1,-1,1,1],[-2,2,-2,0,1,-2,1,-1,2],[-1,1,0,0,1,-1,-1,0,1],[2,2,-2,-2,1,0,1,-1,-2],[1,1,-2,-3,1,0,1,-1,-3],[1,1,-3,-4,1,0,2,-2,-4],[1,1,-1,-2,0,0,1,-1,-2],[1,1,-4,-5,1,0,2,-2,-5],[1,1,-2,-2,0,0,1,-1,-2],[1,1,-2,-3,0,0,1,-1,-3],[-1,-1,1,0,0,-1,0,0,1],[-1,-1,-2,-3,1,-1,2,-1,-2],[1,0,-3,-3,1,0,2,-1,-3],[1,0,-1,-1,1,0,1,-1,-1],[-1,2,-1,-1,1,-1,0,1],[-1,1,-1,-1,1,-1,0,1],[-1,1,0,0,1,-1,0,1],[2,0,-1,-2,0,0,1,-2],[2,2,-3,-2,2,0,1,-4],[1,1,-1,-3,0,0,1,-3],[1,1,-1,-2,0,0,1,-3],[1,1,-1,-1,0,0,0,-2],[2,0,-1,0,0,0,1,-2],[-1,0,-1,-2,0,0,1,-2],[-1,-1,-1,1,1,-1,0,2],[-1,-1,0,1,0,-1,0,1],[-1,-1,0,1,1,-1,0,1],[-1,-1,0,1,1,-1,-1,1],[1,-3,-1,0,0,-3,1,-2],[1,-1,0,0,1,-1,1,-1],[1,-1,-2,0,1,-1,0,-1],[-1,2,0,-1,0,-1,1],[-1,-2,-1,0,1,-2,1,-1],[-1,-1,-1,0,1,-1,1,-1],[1,0,1,0,0,0,0,0,-1],[-2,1,0,0,0,-1,0,0,2],[-1,1,-2,-1,1,0,1,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c57 : List (List ℤ) := [[-4,1,-4,0,2,-1,2,-2,2],[-1,2,-1,-1,3,-1,-2,2,3],[-4,1,0,0,2,-1,-2,2,2],[-4,3,-4,0,2,-3,2,-2,6],[-2,2,-2,0,1,-2,1,-1,1],[-2,1,-2,0,2,-1,0,0,2],[-1,1,0,0,2,-1,-2,0,2],[-1,0,2,1,-1,-1,-1,1,2],[1,2,-1,-2,0,0,1,-1,-2],[-1,0,1,0,0,0,-1,1,1],[1,2,-3,-3,1,1,2,-2,-4],[-1,0,1,1,0,-1,-1,1,2],[-1,1,1,0,0,-1,-1,1,1],[1,0,-1,0,1,0,1,-1,-1],[-1,-1,2,1,-1,-1,-1,1,2],[1,1,-2,-2,1,1,1,-1,-2],[1,1,-2,-3,1,1,1,-1,-3],[-1,-1,1,1,0,-1,-1,1,1],[2,2,-2,-4,-1,2,1,-1,-4],[2,3,-4,-6,0,3,2,-2,-6],[1,1,-2,-2,0,1,1,-1,-2],[1,-5,-3,0,1,-5,2,3,-4],[1,-4,-3,0,1,-4,2,3,-4],[1,1,0,0,0,-1,0,1,-1],[1,-3,-2,0,1,-3,1,2,-3],[1,2,-2,1,1,-3,1,2,-3],[1,-6,-4,0,1,-6,3,3,-5],[1,-5,-4,0,1,-5,3,3,-5],[1,4,-3,0,1,-4,2,2,-4],[1,2,-1,0,0,-2,1,1,-2],[1,-4,-3,0,1,-4,2,2,-4],[1,1,-1,1,0,-2,1,1,-2],[1,-1,-1,0,0,-1,1,0,-1],[1,-2,-1,0,0,-2,1,1,-2],[1,-7,-5,0,1,-7,3,4,-6],[1,-6,-5,0,1,-6,3,4,-6],[1,5,-4,0,1,-5,2,3,-5],[1,3,-2,0,0,-3,1,2,-3],[1,2,-2,0,0,-2,1,1,-2],[1,1,-1,0,0,-1,0,1,-1],[1,-5,-4,0,1,-5,2,3,-5],[1,4,-4,1,1,-5,2,3,-5],[1,-2,-2,0,0,-2,1,1,-2],[1,-3,-2,0,0,-3,1,2,-3],[1,1,-2,1,0,-2,1,1,-2],[-1,4,-2,-1,1,-3,2,1,-2],[1,-2,-1,0,0,-2,1,1,-1],[1,-1,-1,1,1,-1,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c58 : List (List ℤ) := [[1,-3,-2,1,1,-3,1,2,-3],[1,-4,-3,1,1,-4,2,2,-4],[1,-1,-1,1,0,-1,1,0,-1],[1,-5,-4,1,1,-5,2,3,-5],[1,-2,-2,1,0,-2,1,1,-2],[1,-1,-1,1,0,-1,0,1,-1],[-1,-3,-2,-1,1,-3,2,1,-2],[2,1,0,0,0,-1,0,1,-1],[1,2,-2,0,1,-2,1,1,-2],[1,1,-2,1,1,-2,1,1,-2],[-1,-3,-2,0,1,-3,2,1,-2],[-1,-2,-2,0,1,-2,2,1,-2],[-1,-1,-1,0,1,-1,1,0,-1],[1,1,0,-1,-2,0,1,-1],[1,3,-2,-3,1,0,0,-3],[1,2,-1,-2,0,0,0,-2],[-1,1,1,0,0,-1,0,1],[-1,0,1,1,0,-1,0,1],[1,-1,1,0,0,-1,0,-1],[2,1,0,0,0,-1,2,-1],[2,1,0,0,1,-1,0,-1],[-1,-1,0,0,0,-1,1,-1],[1,-1,-2,0,1,-1,1,-1],[1,-1,0,0,0,-1,0,-1],[2,1,1,0,0,-1,1,-1],[-1,-1,1,-1,0,-1,1],[1,-2,1,1,1,2,-2,1,-2,1],[1,-1,1,1,0,2,-1,0,-1,1],[1,0,1,1,0,2,-1,-1,0,1],[1,1,0,1,0,2,0,-2,1,1],[1,2,0,1,-1,2,1,-3,2,1],[1,1,1,0,0,-1,-1,1,-1,1],[1,1,1,-1,0,0,-1,1,-1,1],[-1,1,0,-1,0,0,1,0,1],[1,-2,1,1,0,1,-2,1,-2],[1,1,1,-1,0,-1,-1,1,-1,1],[1,1,2,-1,-1,0,-1,1,-1,2],[1,-1,0,0,0,1,-1,1,-1],[1,1,3,-1,-1,-2,-2,2,-2,3],[1,-1,0,-1,-1,2,1,-2,-1],[3,-1,0,-1,2,2,-2,-2,-1],[1,-3,1,-3,-2,6,1,-6,-3],[2,-4,2,1,-2,3,0,-3,-4],[1,-1,1,-1,-1,2,0,-2,-1],[2,0,2,-1,-2,1,0,-1,-2],[1,-4,1,-4,-3,8,1,-8,-4],[1,-3,1,-3,-2,6,0,-6,-3],[1,-2,1,-2,-2,4,0,-4,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c59 : List (List ℤ) := [[1,-1,0,-1,-1,2,0,-2,-1],[1,-1,1,-2,-2,3,0,-3,-2],[2,-2,0,1,-2,-1,2,-1,-2],[1,-1,0,-1,-1,-1,1,1,-1],[2,-2,0,-1,-2,1,2,-1,-2],[1,-2,0,-3,-1,-4,1,3,-2],[3,-1,0,-1,2,-1,-2,1,-1],[1,-2,0,-2,-1,3,1,-3,-2],[1,-1,0,0,-1,1,0,-1,-1],[1,0,0,1,1,1,-1,-1,1],[1,0,0,1,0,1,0,-1,1],[1,0,-1,1,1,1,0,-1,1],[1,0,0,1,1,1,0,-1,1],[1,0,0,-1,-1,1,0,1,-1],[2,0,0,-1,-2,1,0,1,-1],[2,2,-1,-1,1,-1,0,1,-1],[-1,-1,-1,0,1,-1,0,0,1],[1,0,1,0,0,1,-2,0,-1,1],[1,0,1,0,-2,1,0,0,-1,1],[1,0,-1,0,0,1,0,0,-1,1],[1,0,1,0,0,1,-2,0,1,1],[1,0,1,0,0,1,0,0,-1,1],[1,1,-1,0,0,0,1,0,1,-1],[1,3,0,-1,-1,-1,1,2,1,-2],[1,3,0,-1,-1,-1,1,-1,1,1],[1,2,0,0,-1,0,1,-2,1,2],[1,1,0,1,1,1,-1,-1,0,1],[1,1,0,1,0,1,0,-1,0,1],[1,1,-1,1,1,1,0,-1,0,1],[1,2,0,2,1,2,-1,-2,1,2],[1,1,0,1,1,1,0,-1,0,1],[1,1,-1,0,1,1,1,-1],[1,3,0,2,-1,-1,1,-1,1,1],[1,1,0,0,0,1,0,1,0,1],[1,2,0,0,-1,1,1,2,0,1],[-1,-1,1,1,1,0,-2,-1,1],[-1,0,1,0,0,0,1,0,1],[-1,0,-1,0,0,0,1,0,1],[1,1,1,-1,0,-1,-1,2,1],[1,4,-1,-1,-1,0,2,4,1,-1],[1,4,-1,0,-1,0,2,4,1,-1],[1,1,1,-1,0,0,-1,1,1,1],[1,1,-2,1,1,0,1,-1,-2,-1],[1,1,-2,1,1,0,1,-1,-1,-1],[-1,1,0,-1,0,0,0,1,1],[1,1,0,0,0,1,0,-1,-1,-1],[1,1,-2,1,1,1,1,-2,-3,-1],[1,1,-2,1,1,1,1,-2,-2,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c60 : List (List ℤ) := [[-1,1,0,-1,-1,0,1,2,1],[-1,1,0,0,-1,-1,1,2,1],[-1,1,-1,-1,-1,0,2,2],[1,-1,0,0,1,1,-1,-1,-1],[1,0,0,-1,0,1],[1,1,0,-2,-1,0,1,-2],[-1,0,1,-2,-1,2,0,-2,1],[1,0,1,-3,-2,3,1,-1,-3],[1,-2,-2,1,1,1,1,-2,0,3],[1,-1,-2,1,1,1,1,-2,0,2],[-1,0,1,0,0,0,-1,0,1],[1,-2,0,1,1,-1,-1,0,0,1],[1,-1,-1,1,1,0,0,-1,0,1],[1,-2,0,-1,1,1,-1,0,0,1],[1,1,0,1,0,0,0,-1,1,1],[1,-2,0,1,1,1,-1,-2,2,1],[1,-1,-1,1,1,1,0,-2,1,1],[1,0,0,-1,0,1,1,-1,-1],[1,0,-1,-1,-1,1,1,-1,-1],[1,-2,0,1,1,1,-1,0,0,1],[1,-1,-1,1,1,1,0,-1,0,1],[1,0,1,-2,-2,3,-2,-3,3,-2],[1,0,1,0,-2,3,-2,-3,3,-2],[1,0,1,0,0,1,-2,-1,1],[1,0,1,0,-2,1,0,-1,1],[1,0,-1,0,0,1,0,-1,1],[1,0,1,0,0,1,-2,1,1],[1,0,1,0,0,1,0,-1,1],[-2,-2,1,-2,0,1,-2,-1,1],[-1,-1,1,0,0,1,-1,-1,1],[-1,0,1,-1,-1,1,-1,-1,1],[-1,0,0,-1,-1,1,0,-1,1],[-2,0,-1,-2,0,2,0,-1,1],[-1,0,1,0,0,0,0,-1,1],[1,0,1,-1,0,1,1,-1,-2],[1,0,1,-2,-2,2,1,-1,-3],[1,0,0,-1,-2,1,1,-1,-1],[1,0,0,-2,-1,2,0,-1,-2],[1,0,0,0,1,0,-2,-1],[-3,-3,1,0,1,1,-2,-1,1],[-2,-2,2,0,-1,2,-1,-1,2],[-1,-1,1,0,-2,1,1,-1,1],[-3,-3,2,0,-1,2,-1,-2,2],[-3,-3,1,0,-2,1,1,-1,1],[-3,-3,1,0,-2,-2,1,-1,1],[-1,0,1,-1,1,1,-2,-1,1],[-1,0,1,-1,-2,1,1,-1,1],[-3,0,1,0,-2,0,1,-1,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c61 : List (List ℤ) := [[-1,0,0,-1,0,1,0,-1,1],[-1,0,0,-1,-1,1,1,-1,1],[-3,0,-1,0,-1,0,2,-2,2],[-3,0,-2,0,1,0,1,-1,1],[2,0,0,0,-1,-2,1,1],[-1,0,1,0,1,1,-2,-1,1],[-2,0,1,0,1,1,-2,-1,1],[-2,-2,4,0,1,4,-5,-1,4],[-2,-2,1,-2,1,1,-2,-1,1],[-1,-1,1,0,1,1,-1,-1,1],[-2,0,1,-2,1,2,-2,-1,1],[-2,0,2,-2,-1,2,-1,-1,2],[1,0,0,0,0,0,1,-1],[1,1,-1,0,0,1,1,-1,-1],[1,0,0,0,0,0,0,-1,1],[1,0,0,0,-1,0,1,-1,1],[2,0,0,1,0,-1,0,1,-2],[1,1,0,0,0,1,0,0,1,-1],[1,2,0,-1,-1,0,-2,1,0,1],[1,1,-1,0,0,0,0,0,-1,1],[1,1,0,0,0,1,1,0,0,-1],[1,2,0,-1,-1,0,0,1,-2,1],[1,0,0,-1,0,-2,0,-1,2],[1,1,1,1,0,0,0,0,1,-1],[1,2,2,1,-1,-2,-2,1,0,1],[1,1,0,0,0,0,1,0,1,-1],[1,2,0,-1,-1,-2,0,1,0,1],[1,1,-1,0,0,-1,0,0,-1,2],[1,2,0,-1,-1,-2,-2,1,-2,3],[1,0,-1,0,1,1,0,-1,1],[1,1,0,0,-1,1,1,-1,0,1],[1,0,0,0,1,1,0,-1,1],[1,1,0,-1,-1,0,1,1,-2,2],[1,-1,-1,0,0,1,1,0,-1,1],[1,1,1,-1,-1,0,0,1,-1,2],[1,0,1,1,-2,-1,0,1,-2],[1,-1,0,0,-1,1,1,1,-1,2],[1,1,0,-1,0,0,0,0,-1,1],[-1,0,0,0,1,0,0,-1,1],[-1,0,0,-1,1,1,0,0,1],[1,-1,0,0,0,0,0,1,-1,1],[1,1,-1,0,0,1,1,-1,1],[1,1,0,-1,-1,1,1,0,-1,2],[1,-1,-1,0,0,1,1,0,0,1],[1,-1,0,-1,-1,1,1,1,-2,3],[3,-1,-1,-1,3,2,0,-2,-1],[1,-2,-1,-2,1,4,0,-4,-2],[1,-3,-2,-3,2,6,-1,-6,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c62 : List (List ℤ) := [[1,-2,-2,-3,2,5,-1,-5,-3],[1,-2,-1,-2,0,4,0,-4,-2],[3,-1,-1,-1,0,2,0,-2,-1],[-1,0,1,0,0,0,0,0,1],[1,-1,-1,-2,0,3,0,-3,-2],[1,0,-1,-1,0,1,0,-1,-1],[2,-2,-2,1,2,-1,0,-1,-2],[3,-1,-1,-1,3,-1,0,1,-1],[1,-1,-1,-1,1,0,0,0,-1],[3,2,-1,-1,3,-1,0,1,-1],[1,-1,-1,0,0,1,0,-1,-1],[1,1,0,1,1,-1,0,0,0,1],[1,-1,-1,1,2,-1,0,0,-1,2],[1,0,0,-1,1,1,-1,1,-1],[1,0,-1,-2,0,2,0,2,-2],[-1,-1,0,0,0,1,0,-1,1],[-1,-1,0,1,0,0,0,-1,2],[1,1,1,1,0,-1,-1,0,1],[1,1,0,0,0,1,1,-1,1],[1,1,0,0,0,1,0,1,-1],[1,1,0,1,0,1,0,1,-1],[1,1,-1,0,0,1,1,0,-1,-1],[1,2,0,-1,-1,1,1,0,0,-1],[1,1,0,-1,0,0,0,1,0,-1],[1,2,2,1,-1,-1,-1,0,0,1],[1,1,1,0,0,-1,-1,1],[1,2,0,-1,-1,-1,1,0,0,1],[1,1,0,-1,0,-1,0,1],[1,1,0,0,0,-1,0,0,1,1],[1,2,2,-1,-1,-1,-1,0,2,1],[1,1,1,-1,0,-1,-1,1,1],[1,0,-1,0,2,0,-1,0,-2],[1,-1,0,-1,1,0,-1,1,1,-1],[1,1,-1,0,1,1,1,-1,1],[1,-1,-1,-1,1,1,0,0,2],[1,0,0,-1,0,1,0,0,1],[1,0,1,-2,-1,2,0,-2],[1,0,1,-1,0,1,-1,-1],[1,0,1,-2,-2,2,0,-2],[1,0,1,-2,-1,2,-1,-2],[1,1,0,1,0,-1,0,0,1],[-1,0,1,-1,-1,1,0,1],[1,1,0,-1,1,1,-1,0,-2],[1,1,0,0,1,0,-1,0,-1],[1,-1,0,1,0,-1,0,1,1],[1,1,1,-1,0,1,0,0,-1],[1,2,1,-1,0,1,0,0,-1,-1],[1,0,-1,0,1,0,0,-2,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c63 : List (List ℤ) := [[1,1,-1,0,1,-1,0,-2,-1],[1,1,1,0,0,0,0,0,-1],[1,1,-1,0,2,-2,-1,-2],[1,1,0,0,1,-1,-1,-1],[1,1,1,0,0,1,0,-1,0,1],[1,2,1,1,0,1,0,-2,1,1],[1,1,1,1,0,-1,0,0,1,2],[2,1,-1,0,1,-1,0,-1,-1],[1,-1,-1,0,1,1,0,-2,-2],[1,1,-1,-1,1,1,0,0,-2,-2],[1,1,0,-1,1,1,0,0,-2,-1],[1,1,0,0,1,0,0,0,-1],[2,-1,-1,0,1,1,0,-1,-1],[1,1,-1,0,1,-1,0,-2,-2],[1,1,-1,0,0,-1,0,-1,1],[2,-2,0,1,0,-1,0,1,-2],[-1,0,0,0,-1,1,1,-2,1],[-2,2,0,1,-2,-1,2,-3,4],[-1,0,0,1,-1,0,1,-1,1],[-2,0,0,3,-2,-1,2,-3,2],[1,0,0,-1,0,-2,0,1],[-1,3,0,-1,-1,-2,1,-2,4],[-2,0,0,1,-2,-1,2,-1,2],[-1,0,0,1,-1,-1,1,-1,1],[-1,2,0,-1,-2,-1,2,-2,3],[-1,0,0,-1,-1,1,1,-2,1],[-2,0,0,1,-2,-1,2,-3,2],[-2,0,0,1,0,-1,0,-1,2],[-1,0,0,-1,0,1,0,-2,1],[-1,2,0,-1,-1,-1,1,-1,2],[-1,1,0,-1,-1,-2,1,0,1],[1,-2,1,1,1,1,-1,1,-2],[-1,2,-1,-1,-1,-1,2,-1,2],[-1,1,-1,-1,0,-1,1,0,1],[-1,3,-1,-1,-1,-2,3,-2,3],[-1,3,-3,-1,0,-2,3,-2,3],[-1,1,0,-1,0,-2,1,0,1],[1,0,0,0,-1,1,1,-1,-1,1],[1,-1,0,0,-1,1,1,-1,-1],[-1,1,0,-1,0,-1,0,1,1],[-1,-1,0,0,-1,-1,1,0,-1],[-1,-1,0,0,-1,0,1,0,-1],[-1,-2,0,0,-1,2,1,-2,-2],[1,1,1,0,0,1,-1,-1,1,2],[1,1,-1,-1,1,-1,0,1,-1],[-1,0,0,0,0,0,0,-1,1],[2,0,-2,-1,0,1,0,1,-1],[-1,0,-2,0,1,0,1,0,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c64 : List (List ℤ) := [[1,1,0,0,-1,-1,1,0,-1],[-1,0,0,0,0,0,1,-1,-1],[1,-1,-1,0,0,0,1,0,0,1],[1,-1,-1,0,0,1,1,-1,1,2],[1,0,0,0,0,0,0,-2,0,2],[1,0,0,0,-1,0,1,-1,-1,1],[1,0,-2,0,1,0,1,-1,-1,1],[1,0,0,0,-1,0,1,-1,1,1],[1,0,0,0,1,0,1,-1,-1,1],[1,0,0,2,1,2,-1,-2,-1,2],[1,0,-1,1,1,1,0,-1,-1,1],[1,0,0,1,1,1,0,-1,-1,1],[1,2,-1,0,0,1,1,-1,-1,1],[1,2,1,2,0,-1,-1,-1,1,1],[1,2,-1,0,0,-1,1,-1,1,1],[-2,0,0,0,1,0,1,0,-1],[-1,0,0,0,1,0,1,0,-1],[-1,0,0,-1,-1,-1,1,1],[-1,2,0,-1,-1,-1,1,2],[-1,1,-1,-1,0,-1,1,1],[-1,2,0,-1,0,-1,1,2],[-1,1,0,0,-2,-1,2,1],[1,2,-1,-1,1,1,0,1,2,-1],[1,2,-1,0,1,1,0,1,2,-1],[1,1,0,0,1,1,-1,1,1],[1,0,0,0,-1,-1,1,-1,-1],[1,1,-2,1,1,-1,1,0,0,-2],[1,1,-1,1,1,0,0,-1],[-1,1,0,0,0,-1,1,-1],[-1,0,0,0,0,0,1,1],[2,0,0,0,1,-2,-1,1],[-2,1,0,0,-1,0,1,-1,1],[-2,2,0,0,-1,0,1,-1,1],[-2,4,0,-2,-1,0,1,-1,1],[-2,2,0,-2,-1,0,1,-1,1],[1,1,0,-1,-1,0,1,-1,-1],[2,0,0,-2,-1,2,1,-1,-2],[2,0,0,-2,-1,0,1,-1,-2],[-1,0,0,-1,0,0,1,-1,-1],[-1,0,1,0,-2,0,1,1],[-2,0,1,0,-2,0,1,1],[-2,0,-1,0,0,0,1,1],[-1,1,1,-1,-1,0,1,1],[-1,0,-2,0,1,0,1],[-2,1,1,0,0,-1,1,1],[2,0,1,-2,-2,2,1,-2],[1,1,1,-1,0,0,1,-1],[1,2,1,-2,-2,0,1,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c65 : List (List ℤ) := [[1,0,1,-3,-2,3,0,-3],[-1,0,1,-1,-1,1,1,-1],[-1,0,1,-2,-1,0,1,-2],[1,0,0,1,0,1,0,0,0,-1],[1,0,-1,0,0,3,-1,1,2],[1,0,0,0,-1,1,0,0,1],[1,0,-1,0,0,1,0,0,1],[1,1,1,0,0,-1,1,-1,-2],[-1,0,0,-1,-1,1,0,0,1],[1,1,0,1,1,1,-1,0,0,-2],[-1,0,-1,-1,0,1,0,0,1],[-1,0,1,0,0,0,1,0,-2],[-1,0,1,0,0,0,1,-1,-1],[-2,0,1,0,0,0,1,2],[1,-1,0,0,0,1,0,0,1],[1,0,0,0,0,3,0,0,-3],[1,3],[1,0,0,3,0,3,0,0,-3],[1,0,0,0,0,3],[1,3,0,0,0,0,0,0,-3,3],[1,1,1,0,-2,0,1,-1,-1,1],[1,1,-2,0,1,0,1,-1,-1,1],[1,1,1,0,-2,0,1,2,-1,1],[1,1,1,0,1,0,1,-1,-1,1],[1,0,0,0,0,1,0,0,-1],[1,0,0,1,0,1,0,0,-1],[1,0,2,3,-1,3,-1,1,-3,3],[1,0,1,1,-1,1,0,0,-1,1],[1,0,0,1,0,1,0,0,-1,1],[1,0,1,1,-1,1,0,1,-1,1],[1,0,1,1,0,1,0,0,-1,1],[1,1,1,0,0,1,-1],[-1,0,1,0,-2,0,1,-1,1],[-1,0,0,0,1,0,1,-1,1],[-3,3,-1,-3,-1,0,2,-2,2],[-1,0,-2,0,1,0,1,-1,1],[-1,1,1,-1,0,0,1,-1,1],[-1,1,0,-1,-1,0,1,0,1],[-1,1,1,-1,0,0,1,0,1],[-1,1,2,0,-4,-1,2,4,1],[-3,-2,1,0,-2,2,1,2,-2],[-1,1,1,0,-1,-1,1,1,1],[-3,1,1,0,1,-1,1,-1,1],[-1,1,2,0,-3,-1,2,3,1],[-3,-2,1,0,1,2,1,-1,-2],[-1,0,1,0,-2,0,1,2],[3,0,1,-3,-2,3,1,-1,-3],[3,0,1,-3,-2,0,1,-1,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c66 : List (List ℤ) := [[1,1,1,-1,0,0,1,-1,-1],[3,3,1,-3,-2,0,1,-1,-3],[1,1,1,-1,1,0,1,-1,-1],[1,3,1,-3,-2,0,1,-1,-4],[1,0,1,0,0,0,1,-1,-1],[1,0,-1,-1,1,1,0,-1,-1],[-1,0,1,-1,-1,1,1,0,-1],[-1,0,1,-2,-2,0,1,0,-2],[-1,0,1,-2,-1,0,1,-1,-2],[1,0,1,0,0,1,-2,-1,0,1],[1,0,0,1,1,1,-2,-2,1,1],[1,0,0,2,1,1,-2,-3,2,1],[1,0,0,-1,-1,0,1,1],[1,0,1,-1,-1,1,-1,0,-1],[-1,0,0,0,0,-1,1,1],[-1,0,0,1,2,-1,-1,0,1],[1,1,0,-1,1,1,-1,1,0,1],[1,1,0,-1,1,0,-1,2,0,1],[1,0,0,-1,0,0,1,1],[1,1,1,0,-1,-1,0,1,1],[1,1,1,-1,0,-1,-1,3,1,1],[1,1,0,1,-1,0,1,-1,0,-1],[-1,0,0,0,-1,-1,1,1,1],[-1,0,0,0,-1,-1,1,1],[-1,1,1,-2,-1,1,0,-2,1],[-1,1,1,-2,-1,0,0,-2,1],[-1,1,1,-3,-2,0,1,-3,1],[-1,1,1,-4,-2,0,1,-4,1],[1,0,0,-2,-1,0,1,-2],[-1,1,1,-1,-1,0,0,-2,1],[-1,1,1,-2,-2,0,1,-3,1],[-1,1,1,-3,-2,0,1,-4,1],[-1,1,1,-2,-2,1,1,-3,1],[-1,1,1,-3,-2,1,1,-4,1],[-1,1,1,-2,-1,1,0,-3,1],[1,0,0,0,1,-1,-1,1],[1,1,0,-1,1,1,-1,0,2],[1,0,1,-2,-1,0,0,-2],[1,0,1,-1,-1,0,0,-1],[1,1,1,0,-1,-1,-1,1,0,1],[1,1,1,-1,0,0,-2,2,1,1],[-1,0,0,-1,0,-1,0,0,1],[1,1,-1,0,1,1,1,-1,0,-1],[1,1,0,-1,1,1,-1,1,1],[1,1,-1,1,0,1,2,-2,0,-1],[1,1,0,0,0,1,0,0,1],[-1,1,-1,0,0,-2,1,0,1],[1,0,0,0,0,-1,0,1,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c67 : List (List ℤ) := [[1,1,0,-2,0,0,-1,1,-2],[1,1,0,-1,0,0,-1,1,-1],[1,0,0,-1,1,0,-1,1,-1],[1,0,1,-2,1,0,-2,2,-2],[1,0,1,-1,0,0,-1,1,-1],[1,1,0,0,0,1,0,-1],[1,1,0,1,0,0,1,-1],[-1,0,0,0,-1,-1,1,0,1],[1,1,-1,0,1,0,0,0,0,-1],[1,1,-1,1,0,0,1,-1,0,-1],[1,4,1,-4,-2,0,1,-1,-4],[1,3,1,-3,-2,0,1,-1,-3],[1,1,0,-1,-1,0,1,-1,-2],[1,2,1,-3,-2,1,1,-1,-4],[1,1,1,-2,-2,1,1,-1,-3],[1,-1,0,-1,-1,0,1,0,-1],[2,-1,0,-1,-2,0,2,0,-1],[1,-4,1,-3,-2,1,1,-1,-4],[1,-3,1,-2,-2,1,1,-1,-3],[1,-2,0,-1,-1,1,1,-1,-2],[1,-3,0,-2,-2,0,1,-1,-3],[1,-5,1,-4,-3,1,1,-1,-5],[1,-4,1,-3,-3,1,1,-1,-4],[1,-3,0,-2,-2,1,1,-1,-3],[1,-2,0,-1,-1,1,0,-1,-2],[2,1,0,-1,1,0,-1,0,-1],[-2,1,0,1,0,-2,0,0,3],[1,2,1,-2,-1,0,0,0,-2],[2,1,2,-1,-1,0,0,0,-1],[-2,1,-2,1,3,-2,0,0,3],[1,-1,1,-1,-1,1,0,0,-1],[1,-4,1,-4,-2,1,1,-1,-4],[1,-3,1,-1,-2,1,1,-1,-3],[1,-2,0,-2,-1,1,1,-1,-2],[1,-5,1,-5,-3,1,1,-1,-5],[1,-4,1,-4,-3,1,1,-1,-4],[1,-3,0,-1,-2,1,1,-1,-3],[1,-2,0,-2,-1,1,0,-1,-2],[1,-1,0,-1,-1,1,0,0,-1],[1,-2,0,-2,-1,0,0,-1,-2],[1,-1,0,-1,0,0,0,-1,-1],[1,0,1,-6,-3,-1,2,-1,-5],[1,0,1,-5,-3,-1,2,-1,-5],[1,0,1,-5,-3,0,2,-1,-5],[1,0,1,-4,-2,0,1,-1,-4],[1,1,0,-2,-1,0,1,-1,-2],[1,0,0,-2,-1,-1,1,0,-1],[1,0,0,-3,-1,-1,1,0,-2]]
set_option maxHeartbeats 3000000 in
private noncomputable def c68 : List (List ℤ) := [[1,0,0,-2,-1,-1,1,0,-2],[1,0,0,-2,-1,0,1,0,-2],[1,0,0,-1,0,0,0,0,-1],[1,1,0,-3,-2,0,1,-1,-3],[1,0,1,-1,-1,0,0,0,-1],[1,1,0,-1,0,-2,0,1,2],[1,2,-1,-1,0,1,0,1,-1,1],[1,-1,0,0,0,1,0,-1],[2,-1,0,1,0,-1,0,-1,1],[1,1,0,1,0,0,1,0,-1],[1,1,1,1,-1,-1,0,0,0,1],[1,2,1,1,0,-1,0,1,-1,1],[1,1,1,0,-1,-1,-1,0,1,1],[1,2,1,-1,0,-1,-2,1,1,1],[1,1,0,0,0,1,1,0,-1],[1,-1,-1,1,0,0,1,0,-1,1],[1,1,1,-1,0,1,-1,0,2,-1],[1,1,1,0,-1,0,0,0,1],[-2,0,1,1,-1,-1,0,0,1],[1,-1,0,0,-1,0,1,0,0,1],[1,1,0,1,-1,0,1,-1,0,1],[-1,0,0,0,0,-1,0,1],[1,-1,0,0,0,0,1,0,1],[1,0,-1,0,1,0,-1],[1,-1,0,1,0,0,1,0,1],[-1,0,0,0,0,-1,0,0,1],[1,0,0,0,-1,0,1,0,1],[1,2,-1,0,1,-1,0,2,1,-1],[1,2,-1,1,1,-1,0,2,1,-1],[1,2,-1,0,1,0,0,2,1,-1],[1,2,0,0,1,0,-1,2,1],[1,1,-1,0,1,0,0,1],[1,1,0,0,1,0,0,1],[1,0,0,0,-1,0,1,-1],[1,1,-2,-2,1,0,1,-2],[1,1,-1,-2,1,0,0,-2],[1,1,-3,-4,1,0,1,-4],[-1,-1,-1,-2,1,-1,1,-1],[1,0,-2,-2,1,0,1,-2],[-1,0,-2,-3,1,-1,1,-2],[-1,0,-1,-2,1,-1,1,-1],[-1,0,-1,-1,1,-1,1,-1],[-1,0,-1,-1,1,0,1,-1],[2,2,0,0,-1,-2,1,-2,1],[1,1,1,0,-2,-4,1,-4,3],[1,1,1,0,-2,-5,1,-5,3],[1,1,1,0,-1,-2,0,-2,1],[1,1,1,0,-3,-6,1,-6,4]]
set_option maxHeartbeats 3000000 in
private noncomputable def c69 : List (List ℤ) := [[1,1,1,0,-2,-3,0,-3,2],[1,1,0,0,-1,-2,0,-2,1],[1,1,0,0,-1,-1,0,-1,1],[-1,-1,0,-1,0,-2,1,-1],[1,1,0,0,0,-1,0,-1,1],[-1,0,0,-1,0,-2,1,-1],[-1,0,0,0,0,-2,1,-1],[1,0,0,0,0,-2,1,-1],[-2,-2,0,0,-1,0,1,-1,1],[-2,-2,0,-2,-1,0,1,-1,1],[-2,-2,0,-2,-1,-2,1,-1,1],[-2,0,0,-2,-1,0,1,-1,1],[-2,0,0,-2,-1,1,1,-1,1],[-1,0,-1,-1,0,0,1,0,1],[-2,0,-2,-2,1,1,1,-1,1],[-2,0,0,0,-1,-2,1,-1,1],[1,1,0,1,1,-1,-1,0,1],[-1,0,0,0,-1,-1,1],[1,1,-2,-3,1,0,1,-3],[1,1,-2,-4,1,0,1,-4],[1,1,-2,-3,1,0,1,-4],[1,1,-3,-5,1,0,1,-5],[1,1,-2,-2,1,0,0,-3],[-1,-1,-1,-3,1,-1,1,-2],[1,0,-2,-3,1,0,1,-3],[-1,0,-2,-4,1,-1,1,-3],[1,0,-2,-2,1,0,1,-3],[1,0,-3,0,1,0,1,-1],[-1,0,0,-2,0,-1,1,-1],[-1,0,-1,-3,1,-1,1,-2],[-1,0,0,-1,0,-1,1,-1],[-1,0,-1,-2,1,-1,1,-2],[-1,0,-1,-2,1,0,1,-2],[-1,-1,0,-1,1,0,0,1],[1,0,0,0,-1,-1,0,-1],[1,0,1,0,-2,0,1,-1,-1],[1,0,0,-1,-1,0,1,1,-1],[1,1,-2,-1,1,0,1,-1,-1],[1,1,-2,-2,1,0,1,-1,-3],[3,3,-2,-3,1,0,1,-1,-3],[1,1,-3,-4,2,0,1,-1,-4],[1,1,-3,-5,2,0,1,-1,-5],[1,1,-4,-6,3,0,1,-2,-6],[1,1,-4,-5,3,0,1,-2,-6],[1,1,-1,-1,1,0,0,-1,-1],[-1,-1,1,0,-1,0,0,1,1],[-1,-1,-1,-3,0,-1,1,0,-2],[1,1,-5,-7,3,0,1,-2,-7]]
set_option maxHeartbeats 3000000 in
private noncomputable def c70 : List (List ℤ) := [[1,1,-5,-6,3,0,1,-2,-7],[1,1,-2,-3,1,0,0,-1,-3],[1,1,-2,-1,1,0,0,-1,-2],[-1,-1,2,1,-1,-1,0,1,2],[-1,-1,-1,-3,1,-1,1,-1,-2],[1,0,-3,-4,2,0,1,-1,-4],[1,0,-3,-3,2,0,1,-1,-4],[1,0,-3,-4,2,0,1,-1,-5],[-1,0,-1,-2,0,2,1,0,-2],[-1,0,0,-1,0,-1,1,0,-1],[-1,0,-1,-2,1,2,1,-1,-2],[1,1,0,-1,-1,1,1,0,-1],[-1,0,1,0,1,-1,1],[1,0,1,0,1,0,-2,-2,1],[2,1,-1,0,-1,-1,2,1,-1],[1,4,-3,0,-3,-4,5,4,-4],[1,3,-2,0,-2,-3,3,3,-3],[1,2,-1,0,-2,-2,2,2,-2],[1,0,0,1,-1,-1,0,0,-1],[-1,3,-1,-1,-1,-2,3,3,-1],[2,-1,1,0,1,-1,-2,-2,1],[2,-1,1,2,-1,-1,-2,-2,-1],[-1,0,0,-1,0,0,1,1],[-3,-1,2,2,2,-1,-1,-1,2],[1,2,-2,0,-1,-2,3,2,-2],[2,1,-1,0,1,-1,0,0,-1],[2,1,-4,0,1,-1,3,1,-1],[2,1,-2,0,1,-1,1,1,-1],[2,1,1,0,-1,-1,0,0,-1],[-1,0,1,0,1,0,-1,-1,1],[1,0,1,1,1,0,-2,-2,0,1],[1,0,1,2,1,0,-2,-2,0,1],[1,1,1,1,1,1,-2,-2,0,1],[1,0,1,1,1,0,-2,-1,0,1],[1,0,1,1,0,0,-1,-1,0,1],[1,0,0,1,1,0,-1,-1,0,1],[1,0,1,1,0,0,-1,-1,1,1],[1,0,1,1,1,0,-1,-1,0,1],[1,1,1,0,1,1,-2,-2,-1,1],[1,1,1,1,1,1,-2,-2,-1,1],[1,2,1,0,1,2,-2,-2,-1,1],[1,1,1,0,1,1,-2,-1,-1,1],[1,1,1,0,0,1,-1,-1,-1,1],[1,1,0,0,1,1,-1,-1,-1,1],[1,1,1,0,0,1,-1,-1,0,1],[1,1,1,0,1,1,-1,-1,-1,1],[-1,-1,-1,0,0,-1,1,1],[1,-4,-2,0,1,-4,1,-3]]
set_option maxHeartbeats 3000000 in
private noncomputable def c71 : List (List ℤ) := [[1,-4,-3,0,1,-4,1,-4],[1,3,-2,0,1,-3,0,-3],[1,-3,-2,0,1,-3,0,-3],[1,-2,-1,0,0,-2,0,-2],[1,1,-1,1,0,0,1,-1,-1,-2],[1,1,0,0,-1,0,1,0,-1,-1],[-1,1,-1,0,1,-1,0,1,2],[-1,1,0,0,0,-1,0,1,2],[-1,0,0,1,0,-1,0,0,1],[1,1,-2,-3,2,1,0,-1,-3],[-1,0,1,1,-1,-1,0,1,1],[1,1,-3,-4,2,1,0,-1,-4],[1,1,-2,-3,1,1,0,-1,-3],[-1,0,1,1,0,-1,0,0,1],[1,-2,-1,0,-1,-2,2,1,-1],[1,1,-1,0,-1,-1,2,1,-1],[1,-3,-2,0,-1,-3,3,2,-2],[1,-2,-2,0,-1,-2,3,2,-2],[1,1,-1,0,0,-1,1,1,-1],[1,-3,-2,0,-2,-3,4,3,-3],[1,-2,-1,0,-1,-2,2,2,-2],[1,-1,-3,0,2,-1,1,-1],[1,-1,-3,0,1,-1,2,0,-1],[1,-3,-2,0,-1,-3,3,2,-3],[1,-2,-1,0,-1,-2,2,1,-2],[1,-1,1,0,-3,-1,1,4],[1,-1,0,0,1,-1,2,0,-1],[1,-3,-2,0,-2,-3,3,2,-3],[1,-2,-2,0,-1,-2,2,1,-2],[-1,0,1,-1,1,1,-1,-1,1],[1,-1,0,0,-1,-1,1,1],[1,-1,-1,0,-1,-1,2,1,-1],[2,-1,-1,0,0,-1,1,1,-1],[1,-1,-1,0,0,-1,2,1,-1],[1,0,-1,1,-1,-1,1,1,-1],[2,1,0,0,-1,-1,1,1,-1],[1,2,-1,0,-1,-2,2,1,-2],[2,1,-2,0,0,-1,2,0,-2],[1,1,0,0,0,-1,0,-2,2],[1,1,0,0,0,1,0,0,0,-1],[1,-1,0,0,0,-1,0,1,0,1],[1,2,1,-1,-1,1,0,0,1,-1],[3,-1,0,-3,0,1,0,2,-2],[1,-2,0,0,0,-1,0,1,-1],[-3,2,0,-3,-3,1,3,2,1],[-1,1,0,0,-1,-1,1,1,2],[1,2,1,-1,-1,-1,0,0,1,1],[2,-1,0,0,0,-1,0,1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c72 : List (List ℤ) := [[1,1,1,-1,0,0,0,-1],[1,1,1,-3,-2,1,0,-3],[1,1,1,-2,-2,1,0,-2],[1,1,1,-2,-1,1,-1,-2],[1,2,-2,-2,1,0,1,-2],[-1,0,1,1,-1,-1,0,2],[-1,-1,1,0,-1,-1,0,1],[-1,0,1,1,-1,-1,0,1],[1,1,-1,-2,1,1,0,-2],[-1,0,-1,-1,0,0,1,-1],[-1,0,-2,-2,1,0,1,-2],[1,1,0,0,0,-1,0,0,2],[-1,1,0,0,0,-1,0,0,2],[1,3,-3,-3,2,0,1,-1,-3],[2,2,0,-2,1,0,-1,1,-2],[1,0,-2,-1,1,0,1,-1,-2],[-1,-1,1,1,-1,-1,0,0,2],[1,-5,1,0,-2,-5,1,3,-4],[1,-4,1,0,-2,-4,1,3,-4],[1,-2,1,0,-1,-2,0,2,-2],[1,1,1,0,-1,-1,0,1,-1],[1,1,1,1,-1,-2,0,2,-2],[1,-6,1,0,-2,-6,1,3,-5],[1,-5,1,0,-2,-5,1,3,-5],[1,5,1,0,-2,-5,1,3,-5],[1,4,1,1,-2,-5,1,3,-5],[1,-2,1,0,-1,-2,0,1,-2],[1,-1,0,0,0,-1,0,0,-1],[1,-7,1,0,-3,-7,1,4,-6],[1,-6,1,0,-3,-6,1,4,-6],[1,6,1,0,-3,-6,1,4,-6],[1,5,1,1,-3,-6,1,4,-6],[1,-2,0,0,-1,-2,0,1,-2],[-1,3,0,-1,0,-2,1,0,-1],[1,2,0,0,-1,-2,1,1,-2],[1,1,0,1,-1,-2,1,1,-2],[1,-4,0,0,-1,-4,1,2,-3],[1,-3,0,0,-1,-3,1,2,-3],[1,-2,0,0,-1,-3,1,2,-3],[1,-2,0,1,-1,-3,1,2,-3],[1,-3,0,1,-1,-3,1,2,-3],[1,-5,1,1,-2,-5,1,3,-5],[1,-6,1,1,-3,-6,1,4,-6],[-1,-2,0,-1,0,-2,1,0,-1],[1,3,0,0,-1,-3,1,2,-3],[2,1,2,0,-2,-1,0,2,-1],[1,3,1,1,-2,-4,1,3,-4],[-1,-2,0,0,0,-2,1,0,-1]]
set_option maxHeartbeats 3000000 in
private noncomputable def c73 : List (List ℤ) := [[-1,-1,0,0,0,-1,1,0,-1],[1,-2,-1,0,1,-2,0,-1],[-1,-1,-1,-1,0,-1,1],[-1,0,0,-1,1,0,0,1],[-1,-1,-1,0,0,-1,1],[1,4,-3,-4,2,0,1,-1,-4],[3,3,-5,-3,4,0,1,-1,-6],[-1,0,1,0,-1,0,0,0,1],[3,3,-1,-3,2,0,-1,1,-3],[1,0,-2,0,1,0,1,-1,-1],[-1,-1,1,1,-1,-1,0,0,1],[-3,-3,4,3,-2,-3,1,2,3],[-1,0,-1,-2,0,0,1,0,-2],[1,-7,2,0,-3,-7,1,4,-6],[1,-6,2,0,-3,-6,1,4,-6],[1,6,2,0,-3,-6,1,4,-6],[1,3,1,0,-1,-3,0,2,-3],[1,5,2,1,-3,-6,1,4,-6],[1,1,1,1,-1,-2,0,1,-2],[-1,4,1,-1,-2,-3,1,2,-2],[1,-8,2,0,-4,-8,1,5,-7],[1,-7,2,0,-4,-7,1,5,-7],[1,7,2,0,-4,-7,1,5,-7],[1,4,1,0,-2,-4,0,3,-4],[1,6,2,1,-4,-7,1,5,-7],[1,2,1,1,-2,-3,0,2,-3],[-1,0,0,-1,1,1,0,-1,2],[-1,4,1,-1,-1,-3,1,1,-2],[2,1,2,0,1,-1,2,-1,-1],[1,2,1,1,-2,-3,1,2,-3],[1,-3,1,1,-2,-3,1,2,-3],[1,-5,2,1,-3,-5,1,4,-5],[1,-1,1,1,-1,-1,0,1,-1],[1,-6,2,1,-3,-6,1,4,-6],[1,-2,1,1,-1,-2,0,1,-2],[-1,-3,1,-1,-2,-3,1,2,-2],[1,-7,2,1,-4,-7,1,5,-7],[1,-3,1,1,-2,-3,0,2,-3],[-1,-2,1,-1,-1,-2,1,1,-1],[-1,-3,1,-1,-1,-3,1,1,-2],[2,1,0,0,1,-1,0,1,-1],[-1,-3,1,0,-2,-3,1,2,-2],[-1,-2,1,0,-1,-2,1,1,-1],[-1,-3,1,0,-1,-3,1,1,-2],[-1,-1,1,0,-1,-1,1,1,-1]]

noncomputable def coefficients : List (List (List ℤ)) := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73]

noncomputable def weights (i : ℕ) : List ℤ :=
  (coefficients.getD (i / 48) []).getD (i % 48) []

noncomputable def denominators (ids : List ℕ) : List ℕ :=
  ids.map fun i => ((weights i).headD 0).toNat

noncomputable def matrixRows (ids : List ℕ) : List (List ℤ) :=
  ids.map fun i => (weights i).tail

-- A single index is a rejection vector. Otherwise the first value
-- identifies the earlier node, followed by its implication row indices.
noncomputable def branches (bs : List (List ℕ)) : List Step :=
  bs.map fun b =>
    match b with
    | [i] => .farkas (weights i)
    | j :: ids => .jump j (denominators ids) (matrixRows ids)
    | [] => .farkas []

-- Pairs are indexed in the row-major 11 by 11 grid.
noncomputable def points (ps : List ℕ) : List (ℕ × ℕ) :=
  ps.map fun p => (p / 11, p % 11)

noncomputable def collision (ps : List ℕ) (bs : List (List ℕ)) : Action :=
  .coll (points ps) (branches bs)

noncomputable def rayCase (u ids ps : List ℕ) : Action :=
  .ray u (denominators ids) (matrixRows ids) (points ps)

end ElevenData

namespace PairA

open SmallB.OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2 ElevenData

set_option maxHeartbeats 3000000 in
private noncomputable def block0 : List Node := [
  ⟨equations [29,4,14,7,1,0,3], collision [1,2,3,4,5,31,39,40,41,42,50,51,52,53,54,62,63,64,65,74,75,76,86,87,98,109] [[70],[70],[83],[35],[423],[1137],[1138],[424],[614],[56],[65],[65],[38],[35],[35],[48],[1139],[1140],[615],[38],[11],[29],[41],[11],[11],[84],[12],[196],[196],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [26,4,14,7,1,0,3], collision [1,2,3,4,5,6,7,30,31,40,41,42,51,52,53,54,63,64,65,74,75,76,86,87,98,109] [[321],[65],[70],[83],[35],[48],[168],[614],[65],[35],[48],[29],[615],[29],[41],[11],[11],[12],[196],[196],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [19,4,14,7,1,0,3], collision [1,2,3,4,5,6,16,17,28,29,30,40,41,51,52,53,63,64,65,74,75,76,86,87,98,109] [[25],[83],[48],[48],[11],[11],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [16,21,15,4,14,7,1,0,3], rayCase [1,1,1,1,1,3,2,1,1,1] [169,6,8,3,1141,1142,19,1143,20] []⟩,
  ⟨equations [21,15,4,14,7,1,0,3], collision [1,2,3,4,15,16,26,27,28,38,39,40,49,50,51,52,63,64,65,74,75,76,86,87,98,109] [[3,7,5,1,3,0,2,4,6,8],[1144],[1145],[616],[617],[117],[425],[10],[150],[150],[23]]⟩,
  ⟨equations [15,4,14,7,1,0,3], collision [1,2,3,4,5,16,27,28,38,39,49,50,51,52,53,61,63,64,65,74,75,76,86,87,98,109] [[618],[1146],[197],[169],[85],[85],[4,7,5,1,3,0,2,4,6],[619],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [4,14,7,1,0,3], .genR 4 (branches [[0,7,5,1,3,0,2,4],[1,7,5,1,3,0,2,4],[2,7,5,1,3,0,2,4],[5,7,5,1,3,0,2,4],[14],[14],[14],[12],[12],[10]])⟩,
  ⟨equations [29,11,14,7,1,0,3], collision [1,2,3,4,5,6,7,18,19,20,28,39,52,53,54,62,63,64,65,74,75,76,86,87,98,109] [[66],[426],[56],[56],[65],[65],[101],[35],[35],[83],[427],[1147],[620],[38],[11],[29],[41],[11],[11],[84],[12],[196],[196],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [26,11,14,7,1,0,3], collision [1,2,3,4,15,16,17,18,20,28,29,40,51,52,53,62,63,64,65,74,75,76,86,87,98,109] [[65],[39],[35],[35],[70],[83],[198],[168],[620],[38],[11],[29],[41],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [4,19,11,14,7,1,0,3], .genL 6 (branches [[138],[9],[15],[40],[9],[1148],[1149],[1150],[1151],[621]])⟩,
  ⟨equations [19,11,14,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,19,27,29,40,51,52,53,63,64,65,74,75,76,86,87,98,109] [[9,7,5,1,3,0,2,4,6],[197],[39],[39],[48],[48],[83],[11],[11],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [4,15,11,14,7,1,0,3], collision [1,2,3,4,5,16,17,27,28,38,39,49,50,51,61,62,63,64,73,74,75,76,86,87,98,109] [[622],[1152],[3,428,1153,1,5,0,2,4,6,8],[39],[1154],[623],[139],[1155],[10],[425],[23]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block12 : List Node := [
  ⟨equations [21,15,11,14,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,40,41,42,52,53,64,65,74,75,76,86,87,98,109] [[3,428,5,1,7,0,2,4,6,8],[616],[617],[117],[3,428,5,1,118,0,2,4,6,8],[11],[11],[425],[10],[150],[150],[23]]⟩,
  ⟨equations [15,11,14,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,40,51,52,53,63,64,65,74,75,76,86,87,98,109] [[11,7,5,1,3,0,2,4,6],[197],[39],[39],[12,7,5,1,3,0,2,4,6],[619],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [11,14,7,1,0,3], .genR 4 (branches [[7,7,5,1,3,0,2,4],[8,7,5,1,3,0,2,4],[10,7,5,1,3,0,2,4],[13,7,5,1,3,0,2,4],[14],[14],[14],[12],[12],[10]])⟩,
  ⟨equations [27,17,9,14,7,1,0,3], .genR 4 (branches [[1156],[252],[252],[1157],[10],[10],[150],[1158],[150],[1159]])⟩,
  ⟨equations [23,17,9,14,7,1,0,3], .genL 6 (branches [[624],[109],[9],[1160],[9],[9],[1161],[1162],[1163],[1164]])⟩,
  ⟨equations [15,17,9,14,7,1,0,3], .genL 6 (branches [[624],[109],[9],[625],[9],[9],[71],[1165],[1166],[1167]])⟩,
  ⟨equations [17,9,14,7,1,0,3], collision [1,2,3,4,5,15,16,27,28,38,39,40,50,51,52,53,54,64,65,74,75,76,86,87,98,109] [[13],[15,7,5,1,3,0,2,4,6],[16,7,5,1,3,0,2,4,6],[41],[17,7,5,1,3,0,2,4,6],[12],[12],[10],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [29,47,9,14,7,1,0,3], .genL 9 (branches [[1168],[626],[627],[627],[1169],[1170],[1171],[1172],[628],[71],[151],[151],[102],[1173],[1174],[151],[1175],[1176],[1177],[629],[1178],[1179],[1180],[1181],[1182],[1183],[1184],[1185]])⟩,
  ⟨equations [47,9,14,7,1,0,3], .genR 4 (branches [[19,7,5,1,3,0,2,4,6],[253],[253],[253],[12],[12],[12],[10],[10],[23]])⟩,
  ⟨equations [30,15,9,14,7,1,0,3], .genL 7 (branches [[630],[630],[1186],[103],[199],[1187],[9],[199],[199],[1188],[1189],[1190],[15],[254],[1191]])⟩,
  ⟨equations [15,9,14,7,1,0,3], .genL 6 (branches [[86],[86],[13],[25],[13],[13],[25],[1192],[1193],[21,7,5,1,3,0,2,4,6]])⟩,
  ⟨equations [9,14,7,1,0,3], collision [1,2,3,14,15,25,26,27,37,38,39,49,50,51,52,53,54,64,65,74,75,76,86,87,98,109] [[18,7,5,1,3,0,2,4],[85],[20,7,5,1,3,0,2,4],[49],[22,7,5,1,3,0,2,4],[14],[14],[12],[49],[14],[14],[12],[12]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block24 : List Node := [
  ⟨equations [47,17,13,14,7,1,0,3], .genR 4 (branches [[1194],[200],[200],[1195],[10],[10],[150],[1196],[150],[1197]])⟩,
  ⟨equations [15,17,13,14,7,1,0,3], .genL 6 (branches [[631],[109],[632],[1198],[140],[9],[625],[9],[71],[1199]])⟩,
  ⟨equations [17,13,14,7,1,0,3], collision [1,2,3,4,5,15,16,26,27,38,39,49,50,51,52,53,54,64,65,74,75,76,86,87,98,109] [[633],[13],[255],[24,7,5,1,3,0,2,4,6],[41],[25,7,5,1,3,0,2,4,6],[12],[12],[10],[41],[12],[12],[10],[10]]⟩,
  ⟨equations [15,13,14,7,1,0,3], .genL 6 (branches [[86],[86],[13],[1200],[322],[13],[25],[13],[25],[634]])⟩,
  ⟨equations [13,14,7,1,0,3], collision [1,2,3,14,15,16,25,26,27,37,38,49,50,51,52,53,54,64,65,74,75,76,86,87,98,109] [[26,7,5,1,3,0,2,4],[429],[18],[15],[15],[49],[27,7,5,1,3,0,2,4],[14],[14],[12],[49],[14],[14],[12],[12]]⟩,
  ⟨equations [14,7,1,0,3], .genL 5 (branches [[17],[17],[6,7,5,1,3,0,2],[14,7,5,1,3,0,2],[23,7,5,1,3,0,2],[28,7,5,1,3,0,2]])⟩,
  ⟨equations [29,4,8,7,1,0,3], collision [1,2,3,4,5,6,31,39,40,41,42,50,51,52,53,54,62,63,64,65,75,76,86,87,98,109] [[70],[70],[83],[35],[423],[423],[424],[424],[635],[56],[65],[38],[35],[35],[48],[636],[636],[38],[11],[29],[11],[11],[84],[12],[637],[12],[10],[10]]⟩,
  ⟨equations [26,4,8,7,1,0,3], collision [1,2,3,4,5,6,7,16,30,31,40,41,42,51,52,53,54,63,64,65,75,76,86,87,98,109] [[66],[1201],[430],[56],[70],[83],[35],[48],[168],[56],[35],[48],[29],[29],[11],[11],[12],[1202],[12],[10],[10]]⟩,
  ⟨equations [83,19,4,8,7,1,0,3], collision [1,2,3,4,5,6,7,18,25,26,27,28,29,40,41,42,52,53,63,64,65,75,76,86,87,98] [[30],[638],[12],[323],[323],[72],[1203],[1204],[1205],[170],[1206],[1207],[639],[639],[256],[14],[14],[10],[23],[23]]⟩,
  ⟨equations [19,4,8,7,1,0,3], collision [1,2,3,4,5,6,7,8,18,19,29,30,31,41,42,52,53,54,64,65,75,76,86,87,98,109] [[87],[87],[32,7,5,1,3,0,2,4,6],[70],[35],[35],[11],[12],[640],[12],[10],[10]]⟩,
  ⟨equations [33,50,15,4,8,7,1,0,3], rayCase [1,3,1,1,1,2,2,1,1,1] [1208,6,8,3,119,431,19,432,20] []⟩,
  ⟨equations [31,50,15,4,8,7,1,0,3], rayCase [1,2,1,1,1,2,2,1,1,1] [1209,6,8,3,119,431,19,432,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block36 : List Node := [
  ⟨equations [20,50,15,4,8,7,1,0,3], rayCase [1,1,1,1,1,2,2,1,1,1] [1210,6,8,3,119,431,19,432,20] []⟩,
  ⟨equations [50,15,4,8,7,1,0,3], .genL 6 (branches [[324],[1211],[9],[201],[34,7,5,1,3,0,2,4,6,8],[35,7,5,1,3,0,2,4,6,8],[36,7,5,1,3,0,2,4,6,8],[36,325,5,1,3,0,2,4,6,8],[257],[11]])⟩,
  ⟨equations [15,4,8,7,1,0,3], collision [1,2,3,4,5,16,27,28,38,39,40,49,50,51,52,53,61,63,64,65,75,76,86,87,98,109] [[618],[37,7,5,1,3,0,2,4,6],[197],[39],[39],[37,1212,5,1,3,0,2,4,6],[169],[85],[85],[37,1213,5,1,3,0,2,4,6],[12],[10],[10]]⟩,
  ⟨equations [4,8,7,1,0,3], .genR 4 (branches [[30,7,5,1,3,0,2,4],[31,7,5,1,3,0,2,4],[33,7,5,1,3,0,2,4],[38,7,5,1,3,0,2,4],[38,104,5,1,3,0,2,4],[14],[14],[12],[12],[641]])⟩,
  ⟨equations [29,11,8,7,1,0,3], collision [1,2,3,4,15,16,17,18,20,27,28,39,50,51,52,53,54,62,63,64,65,75,76,86,87,98] [[56],[56],[433],[433],[642],[197],[35],[35],[70],[70],[83],[427],[427],[38],[11],[29],[11],[11],[84],[12],[637],[12],[10],[10]]⟩,
  ⟨equations [26,11,8,7,1,0,3], collision [1,2,3,4,15,16,17,18,20,27,28,29,40,51,52,53,62,63,64,65,75,76,86,87,98,109] [[56],[1214],[65],[39],[39],[35],[35],[70],[83],[198],[168],[73],[11],[29],[12],[10],[10]]⟩,
  ⟨equations [12,19,11,8,7,1,0,3], .genL 8 (branches [[1215],[1216],[31],[15],[202],[110],[258],[259],[171],[1217],[110],[1218],[1219],[643],[1220],[1221],[1222],[1223],[1224],[1225],[1226]])⟩,
  ⟨equations [32,59,19,11,8,7,1,0,3], rayCase [1,2,1,1,2,2,2,1,1,1] [1227,6,8,1228,1229,1230,120,644,1231] []⟩,
  ⟨equations [59,19,11,8,7,1,0,3], .genL 6 (branches [[141],[141],[645],[645],[9],[1232],[72],[43,7,5,1,3,0,2,4,6,8],[203],[434]])⟩,
  ⟨equations [51,19,11,8,7,1,0,3], .genL 6 (branches [[141],[141],[71],[435],[9],[71],[72],[43,7,1233,1,3,0,2,4,6,8],[203],[434]])⟩,
  ⟨equations [19,11,8,7,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,29,30,40,41,42,52,53,63,64,65,75,76,86,87,98,109] [[42,7,5,1,3,0,2,4,6],[48],[48],[44,7,5,1,3,0,2,4,6],[45,7,5,1,3,0,2,4,6],[11],[11],[12],[10],[10]]⟩,
  ⟨equations [4,15,11,8,7,1,0,3], collision [1,2,3,4,5,16,27,28,38,39,40,49,50,51,52,53,61,63,64,65,75,76,86,87,98,109] [[39],[36,326,7,1,5,0,2,4,6,8],[623],[260],[260],[36,1234,1235,1,5,0,2,4,6,8],[139],[436],[436],[36,646,1236,1,5,0,2,4,6,8],[10],[23],[23]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block48 : List Node := [
  ⟨equations [21,15,11,8,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,30,40,41,42,52,53,64,65,75,76,86,87,98,109] [[36,646,647,1,7,0,2,4,6,8],[622],[1237],[117],[36,1238,1239,1,1240,0,2,4,6,8],[36,1241,1242,1,118,0,2,4,6,8],[10],[1243],[23]]⟩,
  ⟨equations [15,11,8,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,40,41,51,52,53,63,64,65,75,76,86,87,98,109] [[47,7,5,1,3,0,2,4,6],[197],[39],[39],[47,648,5,1,3,0,2,4,6],[48,7,5,1,3,0,2,4,6],[12],[10],[10]]⟩,
  ⟨equations [11,8,7,1,0,3], .genR 4 (branches [[40,7,5,1,3,0,2,4],[41,7,5,1,3,0,2,4],[46,7,5,1,3,0,2,4],[49,7,5,1,3,0,2,4],[49,104,5,1,3,0,2,4],[14],[14],[12],[12],[641]])⟩,
  ⟨equations [12,17,9,8,7,1,0,3], .genR 4 (branches [[1244],[1245],[26],[26],[1246],[10],[10],[649],[649],[1247]])⟩,
  ⟨equations [50,51,17,9,8,7,1,0,3], rayCase [1,1,1,1,2,2,2,1,1,1] [650,6,8,1248,152,1249,1250,261,327] []⟩,
  ⟨equations [51,17,9,8,7,1,0,3], collision [1,2,3,4,5,15,16,27,28,38,39,40,49,50,51,52,53,63,64,65,75,76,86,87,98,109] [[9],[1251],[52,7,5,1,3,0,2,4,6,8],[169],[85],[85],[66],[10],[23],[23]]⟩,
  ⟨equations [60,15,17,9,8,7,1,0,3], collision [1,2,3,4,5,6,7,15,16,17,18,27,28,29,30,40,41,42,53,63,64,65,75,76,86,87] [[16],[651],[651],[202],[1252],[1253],[1254],[1255],[1256],[142],[1257],[328],[1258],[11],[1259],[23],[1260],[24]]⟩,
  ⟨equations [15,17,9,8,7,1,0,3], .genR 3 (branches [[1261],[652],[1262],[43],[43],[1263],[1264],[54,7,5,1,3,0,2,4,6,8],[11],[110],[1265],[11],[1266],[84],[1267]])⟩,
  ⟨equations [17,9,8,7,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,28,29,40,41,42,52,53,54,64,65,75,76,86,87,98,109] [[13],[13],[51,7,5,1,3,0,2,4,6],[51,1268,5,1,3,0,2,4,6],[53,7,5,1,3,0,2,4,6],[55,7,5,1,3,0,2,4,6],[12],[10],[12],[10],[10]]⟩,
  ⟨equations [27,9,8,7,1,0,3], collision [1,2,3,4,5,6,7,8,18,25,30,40,41,42,52,53,62,63,64,65,75,76,86,87,98,109] [[36],[13],[653],[329],[1269],[329],[93],[1270],[329],[93],[93],[654],[655],[654],[655],[656],[656],[1271],[12],[10],[10]]⟩,
  ⟨equations [60,15,9,8,7,1,0,3], .genR 2 (branches [[1272],[1273],[1274],[1275],[657],[330],[437],[437],[172],[172],[54,5,1,1276,3,0,2,4,6,8],[437],[1277],[11],[331],[658],[11],[331],[84],[659],[1278]])⟩,
  ⟨equations [15,9,8,7,1,0,3], .genR 3 (branches [[1279],[1280],[111],[111],[111],[438],[438],[58,7,5,1,3,0,2,4,6],[11],[93],[12],[11],[10],[26],[660]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block60 : List Node := [
  ⟨equations [9,8,7,1,0,3], collision [1,2,3,14,15,16,25,26,27,28,38,39,40,50,51,52,53,54,64,65,75,76,86,87,98,109] [[56,7,5,1,3,0,2,4],[50],[15],[57,7,5,1,3,0,2,4],[57,1281,5,1,3,0,2,4],[59,7,5,1,3,0,2,4],[14],[12],[14],[12],[12]]⟩,
  ⟨equations [27,17,13,8,7,1,0,3], .genR 4 (branches [[1282],[1283],[173],[173],[1284],[10],[10],[661],[661],[1285]])⟩,
  ⟨equations [30,15,17,13,8,7,1,0,3], .genR 2 (branches [[1286],[662],[662],[1287],[1288],[1289],[1290],[1291],[1292],[1293],[153],[1294],[1295],[84],[663],[1296],[1297],[1298],[1299],[1300],[1301]])⟩,
  ⟨equations [15,17,13,8,7,1,0,3], .genL 6 (branches [[631],[109],[632],[1302],[140],[9],[71],[9],[71],[62,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [17,13,8,7,1,0,3], collision [1,2,3,4,5,15,16,26,27,28,38,39,40,50,51,52,53,54,64,65,75,76,86,87,98,109] [[633],[13],[255],[61,7,5,1,3,0,2,4,6],[61,1303,5,1,3,0,2,4,6],[63,7,5,1,3,0,2,4,6],[12],[10],[12],[10],[10]]⟩,
  ⟨equations [29,47,13,8,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,25,26,27,28,29,40,41,51,52,53,54,62,63,64,65,75,76] [[30],[9],[140],[9],[1304],[140],[121],[1305],[439],[1306],[1307],[1308],[1309],[1310],[1311],[1312],[29],[11],[332],[11],[11],[143],[10],[10]]⟩,
  ⟨equations [47,13,8,7,1,0,3], .genR 4 (branches [[65,7,5,1,3,0,2,4,6],[1313],[253],[253],[1314],[12],[12],[10],[10],[660]])⟩,
  ⟨equations [30,15,13,8,7,1,0,3], .genR 2 (branches [[1315],[1316],[664],[664],[333],[665],[1317],[94],[334],[335],[74],[1318],[666],[26],[331],[658],[336],[331],[262],[659],[1319]])⟩,
  ⟨equations [15,13,8,7,1,0,3], .genL 6 (branches [[86],[86],[13],[25],[322],[13],[25],[13],[25],[67,7,5,1,3,0,2,4,6]])⟩,
  ⟨equations [13,8,7,1,0,3], collision [1,2,3,14,15,16,25,26,27,37,38,39,49,50,51,52,53,54,64,65,75,76,86,87,98,109] [[64,7,5,1,3,0,2,4],[429],[18],[15],[15],[66,7,5,1,3,0,2,4],[68,7,5,1,3,0,2,4],[14],[12],[14],[12],[12]]⟩,
  ⟨equations [8,7,1,0,3], .genL 5 (branches [[17],[17],[39,7,5,1,3,0,2],[50,7,5,1,3,0,2],[60,7,5,1,3,0,2],[69,7,5,1,3,0,2]])⟩,
  ⟨equations [29,4,5,7,1,0,3], collision [1,2,3,4,5,6,7,38,39,40,41,49,50,51,52,53,54,62,63,74,75,76,86,87,98,109] [[667],[668],[667],[1320],[668],[1321],[440],[56],[635],[56],[65],[65],[38],[38],[11],[29],[263],[11],[11],[262],[12],[12],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block72 : List Node := [
  ⟨equations [26,4,5,7,1,0,3], collision [1,2,3,4,5,6,7,17,29,30,31,40,41,42,51,52,53,54,63,74,75,76,86,87,98,109] [[112],[321],[65],[70],[83],[35],[48],[168],[669],[65],[35],[48],[29],[263],[29],[263],[11],[262],[12],[12],[10]]⟩,
  ⟨equations [84,22,19,4,5,7,1,0,3], rayCase [2,1,2,2,2,1,2,1,1,1] [1322,57,58,1323,337,441,1324,1325,1326] []⟩,
  ⟨equations [22,19,4,5,7,1,0,3], collision [1,2,3,4,5,6,8,16,17,28,29,30,38,40,41,42,52,53,54,64,65,76,86,87,98,109] [[72],[1327],[174],[199],[73,7,5,1,3,0,2,4,6,8],[670],[1328],[1329],[671],[671],[672],[1330],[442],[256],[14],[122],[10],[23]]⟩,
  ⟨equations [19,4,5,7,1,0,3], collision [1,2,3,4,5,6,7,8,16,18,29,30,40,41,42,52,53,63,64,74,75,76,86,87,98,109] [[66],[40],[204],[87],[87],[87],[83],[35],[11],[73],[11],[73],[74,7,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [72,24,15,4,5,7,1,0,3], rayCase [1,1,1,1,1,1,2,1,1,1] [337,6,8,3,105,673,19,264,20] []⟩,
  ⟨equations [85,24,15,4,5,7,1,0,3], rayCase [1,1,1,1,1,1,3,1,2,1] [337,6,8,3,105,1331,19,1332,20] []⟩,
  ⟨equations [86,24,15,4,5,7,1,0,3], rayCase [1,1,1,1,1,1,4,1,3,1] [337,6,8,3,105,1333,19,443,20] []⟩,
  ⟨equations [87,24,15,4,5,7,1,0,3], collision [1,2,3,4,5,6,7,17,18,28,29,39,40,41,42,50,52,53,63,64,74,75,76,86,87,98] [[1334],[1335],[674],[15],[154],[674],[335],[1336],[1337],[1338],[1339],[1340],[1341],[1342],[1343],[1344],[1345],[1346],[24]]⟩,
  ⟨equations [24,15,4,5,7,1,0,3], .genL 7 (branches [[1347],[141],[9],[75],[199],[123],[123],[675],[76,7,5,1,3,0,2,4,6,8],[1348],[76,676,5,1,3,0,2,4,6,8],[77,7,5,1,3,0,2,4,6,8],[77,265,5,1,3,0,2,4,6,8],[78,7,5,1,3,0,2,4,6,8],[79,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [73,40,15,4,5,7,1,0,3], rayCase [1,4,1,1,1,1,2,1,1,1] [1349,6,8,3,105,119,19,444,20] []⟩,
  ⟨equations [74,40,15,4,5,7,1,0,3], rayCase [1,3,1,1,1,1,2,1,1,1] [1350,6,8,3,105,119,19,444,20] []⟩,
  ⟨equations [52,40,15,4,5,7,1,0,3], rayCase [1,2,1,1,1,1,2,1,1,1] [1351,6,8,3,105,119,19,444,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block84 : List Node := [
  ⟨equations [40,15,4,5,7,1,0,3], .genL 7 (branches [[1352],[1353],[1354],[75],[201],[81,7,5,1,3,0,2,4,6,8],[82,7,5,1,3,0,2,4,6,8],[83,7,5,1,3,0,2,4,6,8],[76,7,677,1,3,0,2,4,6,8],[83,325,5,1,3,0,2,4,6,8],[76,676,678,1,3,0,2,4,6,8],[257],[679],[11],[73]])⟩,
  ⟨equations [55,67,15,4,5,7,1,0,3], rayCase [1,2,1,1,1,1,3,1,2,1] [680,6,8,3,105,681,19,682,20] []⟩,
  ⟨equations [88,67,15,4,5,7,1,0,3], rayCase [1,3,1,1,1,1,3,1,2,1] [1355,6,8,3,105,681,19,682,20] []⟩,
  ⟨equations [67,15,4,5,7,1,0,3], collision [1,2,3,4,15,16,17,25,26,27,28,29,39,40,50,51,52,53,63,64,75,76,86,87,98,109] [[30],[77,683,1356,1,3,0,2,4,6,8],[85,7,5,1,3,0,2,4,6,8],[77,338,445,1,3,0,2,4,6,8],[86,7,5,1,3,0,2,4,6,8],[85,265,5,1,3,0,2,4,6,8],[77,684,7,1,3,0,2,4,6,8],[1357],[15],[339],[685],[23]]⟩,
  ⟨equations [15,4,5,7,1,0,3], collision [1,2,3,4,5,16,17,27,28,29,39,40,50,51,52,53,61,63,64,74,75,76,86,87,98,109] [[80,7,5,1,3,0,2,4,6],[446],[84,7,5,1,3,0,2,4,6],[87,7,5,1,3,0,2,4,6],[39],[84,447,5,1,3,0,2,4,6],[169],[85],[85],[84,1358,5,1,3,0,2,4,6],[87,686,5,1,3,0,2,4,6],[84,686,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [75,16,28,4,5,7,1,0,3], .genL 6 (branches [[1359],[1360],[16],[1361],[1362],[1363],[1364],[1365],[1366],[1367]])⟩,
  ⟨equations [61,16,28,4,5,7,1,0,3], rayCase [1,1,1,1,1,2,3,2,1,2] [1368,6,8,3,1369,1370,1371,105,1372] []⟩,
  ⟨equations [16,28,4,5,7,1,0,3], .genR 3 (branches [[334],[334],[334],[74],[76,1373,1374,448,3,0,2,4,6,8],[1375],[89,7,5,1,3,0,2,4,6,8],[76,1376,1377,265,3,0,2,4,6,8],[90,7,5,1,3,0,2,4,6,8],[76,1378,1379,266,3,0,2,4,6,8],[14],[687],[14],[687],[449]])⟩,
  ⟨equations [28,4,5,7,1,0,3], collision [1,2,3,4,15,16,26,27,38,39,40,49,50,51,52,61,62,63,64,65,74,76,86,87,98,109] [[91,7,5,1,3,0,2,4,6],[84,1380,1381,1,3,0,2,4,6],[39],[39],[84,447,1382,1,3,0,2,4,6],[169],[688],[84,1383,267,1,3,0,2,4,6],[84,1384,450,1,3,0,2,4,6],[15],[12],[10]]⟩,
  ⟨equations [4,5,7,1,0,3], .genR 4 (branches [[71,7,5,1,3,0,2,4],[72,7,5,1,3,0,2,4],[75,7,5,1,3,0,2,4],[88,7,5,1,3,0,2,4],[75,104,5,1,3,0,2,4],[92,7,5,1,3,0,2,4],[14],[12],[14],[10]])⟩,
  ⟨equations [29,11,5,7,1,0,3], collision [1,2,3,4,15,16,17,18,19,27,38,49,50,51,52,53,54,62,63,74,75,76,86,87,98,109] [[440],[440],[1385],[56],[56],[430],[642],[56],[56],[430],[321],[321],[101],[38],[11],[29],[263],[11],[11],[262],[12],[12],[10]]⟩,
  ⟨equations [4,26,11,5,7,1,0,3], .genL 6 (branches [[138],[9],[15],[112],[9],[689],[1386],[1387],[1388],[1389]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block96 : List Node := [
  ⟨equations [4,22,26,11,5,7,1,0,3], .genL 6 (branches [[1390],[1391],[15],[95],[16],[1392],[1393],[1394],[1395],[1396]])⟩,
  ⟨equations [35,22,26,11,5,7,1,0,3], rayCase [1,3,1,1,3,1,2,1,1,1] [1397,6,8,1398,690,1399,113,1400,1401] []⟩,
  ⟨equations [22,26,11,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,20,28,29,40,41,51,52,53,54,63,64,65,76,86,87,98,109] [[96,7,5,1,3,0,2,4,6,8],[268],[117],[256],[256],[175],[451],[442],[1402],[97,7,5,1,3,0,2,4,6,8],[340],[14],[449],[1403],[10],[23]]⟩,
  ⟨equations [26,11,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,20,28,29,40,51,52,53,62,63,64,74,75,76,86,87,98,109] [[95,7,5,1,3,0,2,4,6],[65],[39],[35],[35],[70],[83],[198],[168],[669],[38],[11],[29],[263],[98,7,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [4,19,11,5,7,1,0,3], .genL 6 (branches [[138],[9],[15],[112],[9],[689],[112],[691],[203],[434]])⟩,
  ⟨equations [40,35,19,11,5,7,1,0,3], rayCase [1,2,1,1,2,1,2,1,1,1] [1404,6,8,1405,1406,152,261,106,1407] []⟩,
  ⟨equations [35,19,11,5,7,1,0,3], collision [1,2,3,4,5,6,7,15,17,18,19,29,30,41,42,50,52,53,54,74,75,76,86,87,98,109] [[638],[323],[1408],[1409],[1410],[452],[175],[1411],[101,7,5,1,3,0,2,4,6,8],[1412],[15],[15],[101,1413,5,1,3,0,2,4,6,8],[1414],[49],[14],[10],[122],[23]]⟩,
  ⟨equations [22,19,11,5,7,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,27,29,30,40,41,42,52,53,54,64,65,76,86,87,98,109] [[101,1415,1416,1,3,0,2,4,6,8],[72],[1417],[117],[453],[175],[175],[101,1418,1419,1,3,0,2,4,6,8],[101,1420,692,1,3,0,2,4,6,8],[14],[122],[10],[23]]⟩,
  ⟨equations [19,11,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,19,27,29,40,41,51,52,53,63,64,74,75,76,86,87,98,109] [[100,7,5,1,3,0,2,4,6],[56],[39],[1421],[48],[48],[83],[102,7,5,1,3,0,2,4,6],[11],[73],[103,7,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [89,36,15,11,5,7,1,0,3], rayCase [2,1,2,2,1,1,2,1,1,1] [1422,57,58,1423,1424,1425,1426,1427,269] []⟩,
  ⟨equations [36,15,11,5,7,1,0,3], collision [1,2,3,4,5,15,16,27,28,38,39,41,49,50,51,52,61,63,64,74,75,76,86,87,98,109] [[11],[693],[1428],[73],[341],[1429],[1430],[105,7,5,1,3,0,2,4,6,8],[139],[436],[105,1431,5,1,3,0,2,4,6,8],[23]]⟩,
  ⟨equations [32,15,11,5,7,1,0,3], collision [1,2,3,4,5,6,15,16,17,28,29,38,39,40,41,43,50,51,52,53,54,65,76,86,87,98] [[1432],[1433],[270],[11],[433],[271],[271],[454],[454],[454],[694],[694],[695],[695],[205],[205],[1434],[10],[10],[23]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block108 : List Node := [
  ⟨equations [15,11,5,7,1,0,3], .genL 6 (branches [[114],[114],[106,7,5,1,3,0,2,4,6],[80,696,5,697,3,0,2,4,6],[13],[80,696,5,1435,3,0,2,4,6],[66],[107,7,5,1,3,0,2,4,6],[426],[1436]])⟩,
  ⟨equations [47,28,11,5,7,1,0,3], collision [1,2,3,4,5,6,7,15,17,18,19,27,29,30,41,42,52,53,54,64,65,76,86,87,98,109] [[76,206,455,342,7,0,2,4,6,8],[123],[257],[123],[675],[1437],[76,206,7,343,455,0,2,4,6,8],[117],[1438],[76,206,124,1439,1440,0,2,4,6,8],[76,206,1441,456,1442,0,2,4,6,8],[76,206,1443,7,342,0,2,4,6,8],[10],[10],[23]]⟩,
  ⟨equations [32,53,28,11,5,7,1,0,3], .genR 3 (branches [[1444],[1445],[1446],[1447],[698],[1448],[1449],[71],[272],[1450],[12],[1451],[1452],[1453],[1454]])⟩,
  ⟨equations [53,28,11,5,7,1,0,3], .genL 6 (branches [[699],[699],[105,700,7,273,3,0,2,4,6,8],[76,701,702,273,692,0,2,4,6,8],[9],[76,344,702,273,644,0,2,4,6,8],[1455],[110,7,5,1,3,0,2,4,6,8],[1456],[1457]])⟩,
  ⟨equations [28,11,5,7,1,0,3], collision [1,2,3,4,5,15,16,27,37,38,39,49,50,51,52,61,62,63,64,74,75,76,86,87,98,109] [[91,703,5,7,3,0,2,4,6],[457],[1458],[91,703,5,125,3,0,2,4,6],[109,7,5,1,3,0,2,4,6],[169],[688],[111,7,5,1,3,0,2,4,6],[111,704,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [11,5,7,1,0,3], .genR 4 (branches [[94,7,5,1,3,0,2,4],[99,7,5,1,3,0,2,4],[104,7,5,1,3,0,2,4],[108,7,5,1,3,0,2,4],[104,104,5,1,3,0,2,4],[112,7,5,1,3,0,2,4],[14],[12],[14],[10]])⟩,
  ⟨equations [19,17,12,9,5,7,1,0,3], rayCase [1,1,1,1,2,1,2,1,1,1] [44,6,8,705,1,1459,27,706,88] []⟩,
  ⟨equations [28,17,12,9,5,7,1,0,3], rayCase [1,1,1,1,2,1,3,1,2,1] [44,6,8,705,1,1460,27,1461,88] []⟩,
  ⟨equations [17,12,9,5,7,1,0,3], .genR 4 (branches [[707],[707],[114,7,5,1,3,0,2,4,6,8],[708],[114,124,5,1,3,0,2,4,6,8],[115,7,5,1,3,0,2,4,6,8],[10],[1462],[10],[709]])⟩,
  ⟨equations [52,40,12,9,5,7,1,0,3], rayCase [1,2,1,1,3,1,2,1,1,1] [1463,6,8,1464,1,119,27,1465,88] []⟩,
  ⟨equations [40,12,9,5,7,1,0,3], .genL 7 (branches [[1466],[1467],[13],[13],[201],[710],[1468],[117,7,5,1,3,0,2,4,6,8],[114,155,458,1,3,0,2,4,6,8],[330],[114,1469,176,1,3,0,2,4,6,8],[257],[711],[11],[151]])⟩,
  ⟨equations [12,9,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,25,28,29,39,40,50,51,52,62,63,64,74,75,76,86,87,98,109] [[36],[13],[13],[116,7,5,1,3,0,2,4,6],[177],[459],[274],[118,7,5,1,3,0,2,4,6],[207],[712],[118,1470,5,1,3,0,2,4,6],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block120 : List Node := [
  ⟨equations [20,9,5,7,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,28,29,39,40,41,42,43,51,53,54,65,76,86,87,98,109] [[13],[15],[15],[71],[274],[274],[345],[345],[172],[172],[12],[12],[12],[10]]⟩,
  ⟨equations [28,25,9,5,7,1,0,3], .genL 7 (branches [[275],[275],[1471],[142],[142],[1472],[9],[13],[142],[13],[13],[31],[1473],[171],[87]])⟩,
  ⟨equations [25,9,5,7,1,0,3], .genR 4 (branches [[208],[43],[43],[43],[713],[121,7,5,1,3,0,2,4,6],[12],[10],[12],[23]])⟩,
  ⟨equations [28,30,9,5,7,1,0,3], .genR 3 (branches [[1474],[1475],[156],[259],[276],[714],[714],[459],[153],[1476],[11],[10],[11],[1477],[143]])⟩,
  ⟨equations [30,9,5,7,1,0,3], .genR 4 (branches [[1478],[460],[460],[460],[1479],[123,7,5,1,3,0,2,4,6],[12],[10],[12],[23]])⟩,
  ⟨equations [9,5,7,1,0,3], .genL 6 (branches [[59],[59],[15],[119,7,5,1,3,0,2,4],[15],[15],[120,7,5,1,3,0,2,4],[119,76,5,1,3,0,2,4],[122,7,5,1,3,0,2,4],[124,7,5,1,3,0,2,4]])⟩,
  ⟨equations [40,17,12,13,5,7,1,0,3], rayCase [1,1,1,1,3,1,2,1,1,1] [44,6,8,1480,1,152,27,1481,88] []⟩,
  ⟨equations [17,12,13,5,7,1,0,3], collision [1,2,3,4,5,15,16,26,27,28,29,39,40,50,51,52,62,63,64,74,75,76,86,87,98,109] [[715],[9],[121],[1482],[126,7,5,1,3,0,2,4,6,8],[1483],[1484],[126,1485,5,1,3,0,2,4,6,8],[23]]⟩,
  ⟨equations [22,12,13,5,7,1,0,3], collision [1,2,3,4,5,6,7,15,17,18,25,26,29,40,41,52,53,62,63,64,75,76,86,87,98,109] [[30],[9],[140],[9],[13],[439],[716],[13],[346],[717],[718],[126,1486,7,1,3,0,2,4,6,8],[439],[716],[717],[718],[1487],[1488],[1489],[66],[23]]⟩,
  ⟨equations [12,13,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,25,26,28,39,40,50,51,52,62,63,64,74,75,76,86,87,98,109] [[36],[13],[322],[13],[127,7,5,1,3,0,2,4,6],[322],[255],[653],[719],[207],[712],[128,7,5,1,3,0,2,4,6],[10]]⟩,
  ⟨equations [20,13,5,7,1,0,3], collision [1,2,3,4,5,15,16,17,18,26,27,28,29,30,39,40,41,43,54,64,65,76,86,87,98,109] [[13],[13],[255],[15],[15],[15],[15],[71],[274],[274],[720],[720],[461],[12],[462],[12],[12],[10]]⟩,
  ⟨equations [25,13,5,7,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,26,27,28,29,30,39,40,50,51,64,75,76,86,87,98,109] [[13],[13],[1490],[15],[15],[15],[255],[50],[50],[50],[50],[323],[71],[207],[71],[207],[142],[142],[345],[345],[207],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block132 : List Node := [
  ⟨equations [28,30,13,5,7,1,0,3], .genR 2 (branches [[1491],[1492],[1493],[721],[721],[126],[1494],[1495],[156],[259],[722],[178],[1496],[1497],[708],[666],[347],[336],[347],[1498],[1499]])⟩,
  ⟨equations [30,13,5,7,1,0,3], .genR 4 (branches [[208],[43],[43],[43],[713],[132,7,5,1,3,0,2,4,6],[12],[10],[12],[23]])⟩,
  ⟨equations [13,5,7,1,0,3], .genL 6 (branches [[59],[59],[15],[129,7,5,1,3,0,2,4],[429],[15],[130,7,5,1,3,0,2,4],[15],[131,7,5,1,3,0,2,4],[133,7,5,1,3,0,2,4]])⟩,
  ⟨equations [5,7,1,0,3], .genL 5 (branches [[17],[17],[93,7,5,1,3,0,2],[113,7,5,1,3,0,2],[125,7,5,1,3,0,2],[134,7,5,1,3,0,2]])⟩,
  ⟨equations [7,1,0,3], .genR 5 (branches [[29,7,5,1,3,0],[70,7,5,1,3,0],[135,7,5,1,3,0],[11],[11],[14]])⟩,
  ⟨equations [29,14,4,2,1,0,3], collision [1,2,3,4,5,6,31,39,40,41,42,50,51,52,53,54,62,63,64,65,74,76,85,87,98,109] [[102],[89],[348],[60],[96],[349],[101],[209],[723],[1500],[95],[60],[96],[1501],[60],[96],[349],[38],[210],[724],[463],[38],[38],[210],[51],[127],[11],[84],[211],[14],[97],[51],[127],[14],[97],[16]]⟩,
  ⟨equations [26,14,4,2,1,0,3], collision [1,2,3,4,5,6,7,8,30,39,40,41,42,51,52,53,54,63,64,65,74,76,85,87,98,109] [[725],[98],[1502],[726],[89],[102],[726],[60],[60],[727],[29],[724],[463],[29],[51],[127],[11],[11],[14],[97],[51],[127],[14],[97],[16]]⟩,
  ⟨equations [19,14,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,17,28,29,30,40,41,42,52,53,54,64,65,74,76,85,87,98,109] [[43],[208],[98],[98],[728],[60],[1503],[463],[11],[38],[11],[11],[11],[51],[127],[14],[97],[16]]⟩,
  ⟨equations [25,16,15,14,4,2,1,0,3], rayCase [1,1,1,1,1,3,1,1,1,1] [139,6,8,0,327,128,27,1504,88] []⟩,
  ⟨equations [30,16,15,14,4,2,1,0,3], rayCase [1,1,1,1,1,4,1,1,2,1] [139,6,8,0,1505,128,27,1506,88] []⟩,
  ⟨equations [16,15,14,4,2,1,0,3], .genL 6 (branches [[464],[16],[16],[153],[201],[1507],[1508],[1509],[140,7,5,1,3,0,2,4,6,8],[141,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [33,21,15,14,4,2,1,0,3], rayCase [1,4,1,1,1,3,1,1,1,1] [1510,6,8,0,465,128,27,179,88] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block144 : List Node := [
  ⟨equations [31,21,15,14,4,2,1,0,3], rayCase [1,3,1,1,1,3,1,1,1,1] [1511,6,8,0,465,128,27,179,88] []⟩,
  ⟨equations [20,21,15,14,4,2,1,0,3], rayCase [1,2,1,1,1,3,1,1,1,1] [1512,6,8,0,465,128,27,179,88] []⟩,
  ⟨equations [21,15,14,4,2,1,0,3], .genL 6 (branches [[1513],[1514],[16],[1515],[143,7,5,1,3,0,2,4,6,8],[144,7,5,1,3,0,2,4,6,8],[145,7,5,1,3,0,2,4,6,8],[145,144,5,1,3,0,2,4,6,8],[140,7,1516,1,3,0,2,4,6,8],[1517]])⟩,
  ⟨equations [15,14,4,2,1,0,3], collision [1,2,3,4,15,16,26,27,28,38,39,40,49,51,52,53,63,64,65,74,75,76,85,87,98,109] [[142,7,5,1,3,0,2,4,6],[729],[1518],[212],[207],[146,7,5,1,3,0,2,4,6],[730],[731],[51],[127],[14],[14],[97],[146,466,5,1,3,0,2,4,6],[16]]⟩,
  ⟨equations [14,4,2,1,0,3], .genR 4 (branches [[137,7,5,1,3,0,2,4],[138,7,5,1,3,0,2,4],[139,7,5,1,3,0,2,4],[147,7,5,1,3,0,2,4],[11],[11],[11],[26],[12],[10]])⟩,
  ⟨equations [29,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,31,39,40,41,42,50,51,52,53,54,62,63,64,65,76,85,87,98,109] [[1519],[1520],[102],[89],[348],[60],[96],[349],[101],[209],[1521],[95],[95],[95],[1522],[60],[96],[349],[38],[210],[467],[350],[38],[210],[49],[11],[84],[732],[14],[49],[14],[16]]⟩,
  ⟨equations [26,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,8,17,30,39,40,41,42,51,52,53,54,63,64,65,76,85,87,98,109] [[98],[725],[98],[98],[462],[461],[89],[351],[95],[95],[60],[727],[29],[467],[29],[49],[11],[11],[14],[49],[14],[16]]⟩,
  ⟨equations [45,56,19,8,4,2,1,0,3], rayCase [2,1,2,2,2,2,1,1,1,1] [1523,57,58,129,733,734,735,736,737] []⟩,
  ⟨equations [68,56,19,8,4,2,1,0,3], rayCase [2,2,2,2,2,2,1,1,1,1] [1524,57,58,129,733,734,735,736,737] []⟩,
  ⟨equations [56,19,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,19,28,29,30,31,41,42,52,53,54,64,65,75,76,87,98,109] [[738],[738],[151,7,5,1,3,0,2,4,6,8],[152,7,5,1,3,0,2,4,6,8],[151,468,5,1,3,0,2,4,6,8],[1525],[1526],[1527],[14],[1528],[12]]⟩,
  ⟨equations [19,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,29,30,40,41,42,52,53,61,63,64,65,75,76,85,87,98,109] [[98],[101],[101],[101],[728],[469],[38],[469],[60],[469],[11],[467],[153,7,5,1,3,0,2,4,6],[85],[11],[49],[49],[14],[14],[153,704,5,1,3,0,2,4,6],[16]]⟩,
  ⟨equations [50,33,15,8,4,2,1,0,3], rayCase [1,3,1,1,1,2,1,1,1,1] [1529,6,8,0,152,128,27,1530,88] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block156 : List Node := [
  ⟨equations [33,15,8,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,28,29,30,41,49,52,53,63,64,65,75,76,85,87,98,109] [[153],[739],[739],[740],[48],[1531],[741],[1532],[155,7,5,1,3,0,2,4,6,8],[1533],[1534],[1535],[155,1536,5,1,3,0,2,4,6,8],[277],[41],[12],[12],[155,1537,5,1,3,0,2,4,6,8],[17]]⟩,
  ⟨equations [55,31,15,8,4,2,1,0,3], rayCase [1,2,1,1,1,2,1,1,1,1] [145,6,8,0,742,128,27,1538,88] []⟩,
  ⟨equations [31,15,8,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,25,28,29,30,41,52,53,63,64,65,75,76,85,87,98,109] [[30],[1539],[153],[15],[157,7,5,1,3,0,2,4,6,8],[201],[352],[1540],[743],[157,1541,5,1,3,0,2,4,6,8],[89],[157,1542,5,1,3,0,2,4,6,8],[277],[41],[12],[12],[157,1543,5,1,3,0,2,4,6,8],[17]]⟩,
  ⟨equations [11,20,15,8,4,2,1,0,3], rayCase [1,1,1,1,1,2,1,1,1,1] [145,6,8,0,342,128,27,744,88] []⟩,
  ⟨equations [55,20,15,8,4,2,1,0,3], rayCase [1,2,1,1,1,3,1,1,2,1] [145,6,8,0,342,128,27,744,88] []⟩,
  ⟨equations [20,15,8,4,2,1,0,3], collision [1,2,3,4,5,16,17,18,25,26,27,28,29,30,41,42,52,53,64,65,75,76,85,87,98,109] [[30],[159,7,5,1,3,0,2,4,6,8],[10],[160,7,5,1,3,0,2,4,6,8],[159,113,5,1,3,0,2,4,6,8],[333],[335],[15],[745],[746],[470],[159,1544,5,1,3,0,2,4,6,8],[159,747,5,1,3,0,2,4,6,8],[748],[277],[41],[12],[12],[159,1545,5,1,3,0,2,4,6,8],[17]]⟩,
  ⟨equations [16,25,15,8,4,2,1,0,3], rayCase [1,1,1,1,1,3,1,1,2,1] [85,6,8,0,1546,128,27,1547,88] []⟩,
  ⟨equations [25,15,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,18,19,26,27,29,30,41,52,53,63,64,65,75,76,85,87,98,109] [[10],[15],[749],[15],[346],[750],[751],[162,7,5,1,3,0,2,4,6,8],[750],[751],[1548],[1549],[162,45,5,1,3,0,2,4,6,8],[752],[277],[41],[12],[12],[1550],[17]]⟩,
  ⟨equations [30,15,8,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,18,19,27,30,38,41,42,52,53,63,64,65,75,76,85,87,98,109] [[153],[138],[15],[346],[753],[352],[753],[352],[1551],[743],[1552],[747],[752],[748],[1553],[277],[41],[12],[12],[1554],[17]]⟩,
  ⟨equations [15,8,4,2,1,0,3], .genL 6 (branches [[115],[9],[9],[43],[156,7,5,1,3,0,2,4,6],[158,7,5,1,3,0,2,4,6],[161,7,5,1,3,0,2,4,6],[161,130,5,1,3,0,2,4,6],[163,7,5,1,3,0,2,4,6],[164,7,5,1,3,0,2,4,6]])⟩,
  ⟨equations [8,4,2,1,0,3], .genR 4 (branches [[149,7,5,1,3,0,2,4],[150,7,5,1,3,0,2,4],[154,7,5,1,3,0,2,4],[165,7,5,1,3,0,2,4],[165,754,5,1,3,0,2,4],[11],[11],[11],[12],[10]])⟩,
  ⟨equations [76,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,1,1] [180,6,8,0,1,21,19,7,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block168 : List Node := [
  ⟨equations [90,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,2,1] [180,6,8,0,1,21,19,1555,20] []⟩,
  ⟨equations [91,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,3,1] [180,6,8,0,1,21,19,1556,20] []⟩,
  ⟨equations [92,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,4,1] [180,6,8,0,1,21,19,1557,20] []⟩,
  ⟨equations [93,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,5,1] [180,6,8,0,1,21,19,1558,20] []⟩,
  ⟨equations [94,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,6,1] [180,6,8,0,1,21,19,1559,20] []⟩,
  ⟨equations [95,24,12,5,4,2,1,0,3], rayCase [1,1,1,1,1,1,1,1,7,1] [180,6,8,0,1,21,19,1560,20] []⟩,
  ⟨equations [24,12,5,4,2,1,0,3], .genL 9 (branches [[1561],[353],[1562],[154],[181],[181],[167,7,5,1,3,0,2,4,6,8],[1563],[1564],[1565],[1566],[167,1567,5,1,3,0,2,4,6,8],[168,7,5,1,3,0,2,4,6,8],[755],[755],[167,1568,5,1,3,0,2,4,6,8],[168,354,5,1,3,0,2,4,6,8],[169,7,5,1,3,0,2,4,6,8],[167,1569,5,1,3,0,2,4,6,8],[168,355,5,1,3,0,2,4,6,8],[169,266,5,1,3,0,2,4,6,8],[170,7,5,1,3,0,2,4,6,8],[169,471,5,1,3,0,2,4,6,8],[170,756,5,1,3,0,2,4,6,8],[171,7,5,1,3,0,2,4,6,8],[171,130,5,1,3,0,2,4,6,8],[172,7,5,1,3,0,2,4,6,8],[173,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [96,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,1,1] [131,6,8,0,1,21,19,1570,20] []⟩,
  ⟨equations [97,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,2,1] [131,6,8,0,1,21,19,1571,20] []⟩,
  ⟨equations [98,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,3,1] [131,6,8,0,1,21,19,1572,20] []⟩,
  ⟨equations [99,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,4,1] [131,6,8,0,1,21,19,757,20] []⟩,
  ⟨equations [100,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,5,1] [131,6,8,0,1,21,19,1573,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block180 : List Node := [
  ⟨equations [101,43,12,5,4,2,1,0,3], rayCase [1,2,1,1,1,1,1,1,6,1] [131,6,8,0,1,21,19,1574,20] []⟩,
  ⟨equations [43,12,5,4,2,1,0,3], .genR 1 (branches [[1575],[1576],[50],[123],[758],[175,7,5,1,3,0,2,4,6,8],[1577],[1578],[1579],[1580],[175,354,5,1,3,0,2,4,6,8],[176,7,5,1,3,0,2,4,6,8],[451],[1581],[175,355,5,1,3,0,2,4,6,8],[176,266,5,1,3,0,2,4,6,8],[177,7,5,1,3,0,2,4,6,8],[1582],[176,471,5,1,3,0,2,4,6,8],[177,756,5,1,3,0,2,4,6,8],[178,7,5,1,3,0,2,4,6,8],[759],[178,130,5,1,3,0,2,4,6,8],[179,7,5,1,3,0,2,4,6,8],[1583],[180,7,5,1,3,0,2,4,6,8],[1584],[1585]])⟩,
  ⟨equations [48,49,12,5,4,2,1,0,3], rayCase [1,3,1,1,1,1,1,1,1,1] [278,6,8,0,1,21,19,61,20] []⟩,
  ⟨equations [54,49,12,5,4,2,1,0,3], rayCase [1,3,1,1,1,1,1,1,2,1] [278,6,8,0,1,21,19,152,20] []⟩,
  ⟨equations [62,49,12,5,4,2,1,0,3], rayCase [1,3,1,1,1,1,1,1,3,1] [278,6,8,0,1,21,19,1586,20] []⟩,
  ⟨equations [69,49,12,5,4,2,1,0,3], rayCase [1,3,1,1,1,1,1,1,4,1] [278,6,8,0,1,21,19,1587,20] []⟩,
  ⟨equations [102,49,12,5,4,2,1,0,3], rayCase [1,3,1,1,1,1,1,1,5,1] [278,6,8,0,1,21,19,1588,20] []⟩,
  ⟨equations [49,12,5,4,2,1,0,3], collision [1,2,3,4,5,6,17,18,19,28,29,30,31,41,42,52,53,54,63,65,74,76,85,87,98,109] [[213],[11],[262],[182,7,5,1,3,0,2,4,6,8],[183,7,5,1,3,0,2,4,6,8],[184,7,5,1,3,0,2,4,6,8],[185,7,5,1,3,0,2,4,6,8],[186,7,5,1,3,0,2,4,6,8],[182,760,5,1,3,0,2,4,6,8],[183,356,5,1,3,0,2,4,6,8],[184,761,5,1,3,0,2,4,6,8],[185,1589,5,1,3,0,2,4,6,8],[182,356,5,1,3,0,2,4,6,8],[183,1590,5,1,3,0,2,4,6,8],[184,1591,5,1,3,0,2,4,6,8],[75],[182,1592,5,1,3,0,2,4,6,8],[183,1593,5,1,3,0,2,4,6,8],[9],[182,1594,5,1,3,0,2,4,6,8],[17]]⟩,
  ⟨equations [103,48,12,5,4,2,1,0,3], rayCase [1,7,1,1,1,1,1,1,1,1] [1595,6,8,0,1,21,19,120,20] []⟩,
  ⟨equations [104,48,12,5,4,2,1,0,3], rayCase [1,6,1,1,1,1,1,1,1,1] [1596,6,8,0,1,21,19,120,20] []⟩,
  ⟨equations [105,48,12,5,4,2,1,0,3], rayCase [1,5,1,1,1,1,1,1,1,1] [1597,6,8,0,1,21,19,120,20] []⟩,
  ⟨equations [106,48,12,5,4,2,1,0,3], rayCase [1,4,1,1,1,1,1,1,1,1] [1598,6,8,0,1,21,19,120,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block192 : List Node := [
  ⟨equations [48,12,5,4,2,1,0,3], .genR 1 (branches [[188,7,5,1,3,0,2,4,6,8],[189,7,5,1,3,0,2,4,6,8],[190,7,5,1,3,0,2,4,6,8],[191,7,5,1,3,0,2,4,6,8],[182,5,472,1,3,0,2,4,6,8],[175,7,472,1,3,0,2,4,6,8],[167,120,1599,1,3,0,2,4,6,8],[190,144,5,1,3,0,2,4,6,8],[191,357,5,1,3,0,2,4,6,8],[182,5,762,1,3,0,2,4,6,8],[175,354,1600,1,3,0,2,4,6,8],[167,120,762,1,3,0,2,4,6,8],[451],[182,5,1601,1,3,0,2,4,6,8],[175,355,763,1,3,0,2,4,6,8],[167,120,763,1,3,0,2,4,6,8],[1602],[256],[167,120,1603,1,3,0,2,4,6,8],[1604],[679],[203],[1605],[1606],[1607],[764],[1608],[1609]])⟩,
  ⟨equations [107,54,12,5,4,2,1,0,3], rayCase [1,6,1,1,1,1,1,1,2,1] [1610,6,8,0,1,21,19,119,20] []⟩,
  ⟨equations [108,54,12,5,4,2,1,0,3], rayCase [1,5,1,1,1,1,1,1,2,1] [1611,6,8,0,1,21,19,119,20] []⟩,
  ⟨equations [109,54,12,5,4,2,1,0,3], rayCase [1,4,1,1,1,1,1,1,2,1] [1612,6,8,0,1,21,19,119,20] []⟩,
  ⟨equations [54,12,5,4,2,1,0,3], .genL 9 (branches [[1613],[1614],[1615],[1616],[1617],[181],[201],[193,7,5,1,3,0,2,4,6,8],[194,7,5,1,3,0,2,4,6,8],[195,7,5,1,3,0,2,4,6,8],[183,5,765,1,3,0,2,4,6,8],[176,1618,1619,1,3,0,2,4,6,8],[168,7,765,1,3,0,2,4,6,8],[195,144,5,1,3,0,2,4,6,8],[183,5,678,1,3,0,2,4,6,8],[176,1620,766,1,3,0,2,4,6,8],[168,354,766,1,3,0,2,4,6,8],[257],[176,1621,1622,1,3,0,2,4,6,8],[168,355,1623,1,3,0,2,4,6,8],[767],[11],[1624],[767],[38],[89],[1625],[1626]])⟩,
  ⟨equations [110,62,12,5,4,2,1,0,3], rayCase [1,4,1,1,1,1,1,1,3,1] [1627,6,8,0,1,21,19,768,20] []⟩,
  ⟨equations [111,62,12,5,4,2,1,0,3], rayCase [1,5,1,1,1,1,1,1,3,1] [1628,6,8,0,1,21,19,768,20] []⟩,
  ⟨equations [62,12,5,4,2,1,0,3], collision [1,2,3,4,5,6,17,18,19,25,26,27,28,29,30,31,41,42,52,53,54,65,76,87,98,109] [[30],[169,473,1629,1,3,0,2,4,6,8],[10],[177,1630,769,1,3,0,2,4,6,8],[169,1631,28,1,3,0,2,4,6,8],[14],[184,5,1632,1,3,0,2,4,6,8],[177,683,770,1,3,0,2,4,6,8],[169,684,7,1,3,0,2,4,6,8],[197,7,5,1,3,0,2,4,6,8],[184,5,771,1,3,0,2,4,6,8],[177,1633,7,1,3,0,2,4,6,8],[169,1634,155,1,3,0,2,4,6,8],[198,7,5,1,3,0,2,4,6,8],[197,266,5,1,3,0,2,4,6,8],[184,5,7,1,3,0,2,4,6,8],[177,1635,130,1,3,0,2,4,6,8],[169,1636,130,1,3,0,2,4,6,8],[333],[15],[749]]⟩,
  ⟨equations [112,69,12,5,4,2,1,0,3], rayCase [1,4,1,1,1,1,1,1,4,1] [1637,6,8,0,1,21,19,1638,20] []⟩,
  ⟨equations [69,12,5,4,2,1,0,3], collision [1,2,3,4,5,6,17,18,19,26,27,28,29,30,31,41,42,52,53,63,64,65,76,87,98,109] [[10],[170,473,28,1,3,0,2,4,6,8],[14],[178,1639,770,1,3,0,2,4,6,8],[170,1640,7,1,3,0,2,4,6,8],[185,5,771,1,3,0,2,4,6,8],[178,1641,7,1,3,0,2,4,6,8],[170,1642,155,1,3,0,2,4,6,8],[200,7,5,1,3,0,2,4,6,8],[185,5,7,1,3,0,2,4,6,8],[178,1643,130,1,3,0,2,4,6,8],[170,1644,130,1,3,0,2,4,6,8],[1645],[1646],[15],[474],[459],[1647]]⟩,
  ⟨equations [12,5,4,2,1,0,3], collision [1,2,3,4,5,6,17,18,19,27,28,29,30,31,41,42,52,53,54,63,65,74,76,87,98,109] [[11],[174,7,5,1,3,0,2,4,6],[181,7,5,1,3,0,2,4,6],[174,104,5,1,3,0,2,4,6],[187,7,5,1,3,0,2,4,6],[181,90,5,1,3,0,2,4,6],[174,90,5,1,3,0,2,4,6],[192,7,5,1,3,0,2,4,6],[196,7,5,1,3,0,2,4,6],[199,7,5,1,3,0,2,4,6],[201,7,5,1,3,0,2,4,6],[192,157,5,1,3,0,2,4,6],[196,772,5,1,3,0,2,4,6],[199,1648,5,1,3,0,2,4,6],[192,772,5,1,3,0,2,4,6],[196,1649,5,1,3,0,2,4,6],[25],[192,1650,5,1,3,0,2,4,6],[13]]⟩,
  ⟨equations [29,33,5,4,2,1,0,3], .genL 7 (branches [[475],[13],[258],[26],[110],[13],[1651],[1652],[773],[1653],[476],[279],[774],[477],[478]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block204 : List Node := [
  ⟨equations [26,33,5,4,2,1,0,3], .genL 7 (branches [[475],[13],[258],[214],[254],[13],[182],[214],[773],[775],[1654],[279],[1655],[477],[478]])⟩,
  ⟨equations [46,19,33,5,4,2,1,0,3], rayCase [2,3,2,2,2,1,1,1,1,1] [1656,57,58,129,155,479,1657,1658,1659] []⟩,
  ⟨equations [19,33,5,4,2,1,0,3], .genL 7 (branches [[475],[13],[258],[205,7,5,1,3,0,2,4,6,8],[254],[13],[182],[87],[254],[182],[480],[279],[1660],[477],[478]])⟩,
  ⟨equations [113,28,33,5,4,2,1,0,3], .genL 7 (branches [[1661],[1662],[776],[481],[1663],[9],[1664],[1665],[777],[1666],[1667],[1668],[1669],[1670],[1671]])⟩,
  ⟨equations [75,28,33,5,4,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,19,28,29,30,31,32,40,42,43,53,54,64,65,76,87,98,109] [[1672],[777],[1673],[1674],[778],[1675],[779],[1676],[1677],[1678],[1679],[1680],[1681],[1682],[1683]]⟩,
  ⟨equations [61,28,33,5,4,2,1,0,3], rayCase [1,3,1,1,1,2,2,2,1,2] [1684,6,8,0,343,482,280,281,483] []⟩,
  ⟨equations [28,33,5,4,2,1,0,3], .genR 3 (branches [[215],[215],[156],[216],[175,484,1685,448,3,0,2,4,6,8],[207,7,5,1,3,0,2,4,6,8],[208,7,5,1,3,0,2,4,6,8],[175,484,1686,118,3,0,2,4,6,8],[209,7,5,1,3,0,2,4,6,8],[175,484,1687,1688,3,0,2,4,6,8],[11],[282],[11],[780],[1689]])⟩,
  ⟨equations [42,33,5,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,27,28,29,39,40,41,42,52,53,54,63,64,65,76,87,98,109] [[176,1690,769,7,3,0,2,4,6,8],[485],[49],[176,1691,7,1692,3,0,2,4,6,8],[158],[279],[176,1693,1694,1695,3,0,2,4,6,8],[486],[176,1696,673,781,3,0,2,4,6,8],[85],[142],[176,1697,1698,782,3,0,2,4,6,8]]⟩,
  ⟨equations [33,5,4,2,1,0,3], .genR 4 (branches [[203,7,5,1,3,0,2,4,6],[204,7,5,1,3,0,2,4,6],[206,7,5,1,3,0,2,4,6],[181,1699,1700,1,3,0,2,4,6],[206,90,5,1,3,0,2,4,6],[210,7,5,1,3,0,2,4,6],[14],[211,7,5,1,3,0,2,4,6],[10],[1701]])⟩,
  ⟨equations [22,46,31,5,4,2,1,0,3], rayCase [2,1,2,2,2,1,1,1,1,1] [783,57,58,129,217,218,219,784,220] []⟩,
  ⟨equations [39,46,31,5,4,2,1,0,3], rayCase [2,1,2,2,2,1,1,1,2,1] [783,57,58,129,217,218,219,1702,220] []⟩,
  ⟨equations [46,31,5,4,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,25,29,30,40,41,51,52,62,63,64,74,75,85,86,87,98,109] [[30],[458],[13],[11],[785],[159],[785],[1703],[1704],[1705],[1706],[1707],[786],[213,7,5,1,3,0,2,4,6,8],[214,7,5,1,3,0,2,4,6,8],[213,479,5,1,3,0,2,4,6,8]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block216 : List Node := [
  ⟨equations [28,63,31,5,4,2,1,0,3], rayCase [1,2,1,1,1,2,2,2,1,2] [1708,6,8,0,1709,1710,1711,782,1712] []⟩,
  ⟨equations [42,63,31,5,4,2,1,0,3], collision [1,2,3,4,5,6,7,8,16,17,18,19,30,31,40,41,42,52,53,54,64,65,76,87,98,109] [[1713],[472],[1714],[1715],[1716],[1717],[787],[778],[1718],[1719],[788],[1720],[1721],[1722]]⟩,
  ⟨equations [63,31,5,4,2,1,0,3], .genR 4 (branches [[1723],[1724],[487],[487],[652],[216,7,5,1,3,0,2,4,6,8],[12],[217,7,5,1,3,0,2,4,6,8],[1725],[1726]])⟩,
  ⟨equations [114,31,5,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,17,25,28,29,38,39,40,43,50,51,54,62,64,65,76,87,98,109] [[30],[1727],[1728],[13],[1729],[1730],[1731],[1732],[170],[15],[1733],[11],[1734],[159],[49],[1735],[1736],[1737],[450],[1738],[1739],[1740],[1741],[487],[1742],[1743]]⟩,
  ⟨equations [31,5,4,2,1,0,3], .genL 7 (branches [[1744],[75],[75],[215,7,5,1,3,0,2,4,6],[174,488,104,1,3,0,2,4,6],[15],[15],[174,488,789,1,3,0,2,4,6],[112],[174,488,1745,1,3,0,2,4,6],[218,7,5,1,3,0,2,4,6],[790],[219,7,5,1,3,0,2,4,6],[791],[1746]])⟩,
  ⟨equations [61,28,20,5,4,2,1,0,3], rayCase [1,1,1,1,1,2,2,2,1,2] [265,6,8,0,343,482,280,281,483] []⟩,
  ⟨equations [28,20,5,4,2,1,0,3], .genR 3 (branches [[215],[215],[156],[216],[74],[489],[62],[62],[221,7,5,1,3,0,2,4,6,8],[221],[11],[282],[11],[1747],[792]])⟩,
  ⟨equations [61,42,20,5,4,2,1,0,3], rayCase [1,1,1,1,1,2,2,2,3,2] [265,6,8,0,343,482,280,1748,483] []⟩,
  ⟨equations [42,20,5,4,2,1,0,3], .genR 3 (branches [[793],[793],[215],[74],[74],[489],[489],[62],[223,7,5,1,3,0,2,4,6,8],[221],[171],[282],[11],[11],[792]])⟩,
  ⟨equations [20,5,4,2,1,0,3], .genR 4 (branches [[1749],[25],[25],[25],[794],[222,7,5,1,3,0,2,4,6],[14],[224,7,5,1,3,0,2,4,6],[10],[122]])⟩,
  ⟨equations [25,5,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,27,28,39,40,41,43,50,51,52,61,62,63,64,65,76,87,98,109] [[15],[15],[50],[39],[795],[1750],[42],[1751],[490],[1752],[796],[111],[1753],[634],[797],[797],[99],[1754],[53]]⟩,
  ⟨equations [30,5,4,2,1,0,3], collision [1,2,3,4,5,6,17,26,27,28,29,30,32,38,39,40,50,51,61,62,64,65,76,87,98,109] [[12],[222],[33],[15],[222],[33],[37],[37],[491],[183],[40],[99],[492],[493],[46],[798],[31],[53],[53],[799],[800],[801],[1755],[802],[1756],[25],[25],[184],[99],[283]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block228 : List Node := [
  ⟨equations [5,4,2,1,0,3], .genL 6 (branches [[223],[13],[13],[202,7,5,1,3,0,2,4],[212,7,5,1,3,0,2,4],[220,7,5,1,3,0,2,4],[225,7,5,1,3,0,2,4],[225,90,5,1,3,0,2,4],[226,7,5,1,3,0,2,4],[227,7,5,1,3,0,2,4]])⟩,
  ⟨equations [45,34,12,10,4,2,1,0,3], rayCase [2,1,2,2,2,2,1,1,2,1] [1757,57,58,129,494,1758,1759,441,1760] []⟩,
  ⟨equations [34,12,10,4,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,28,29,30,40,41,42,43,51,53,54,64,65,75,76,87,98,109] [[26],[26],[229,7,5,1,3,0,2,4,6,8],[358],[1761],[284],[224],[62],[1762],[1763],[1764],[213],[1765],[1766]]⟩,
  ⟨equations [73,38,12,10,4,2,1,0,3], rayCase [1,4,1,1,1,1,2,2,1,2] [1767,6,8,0,1,359,360,21,269] []⟩,
  ⟨equations [74,38,12,10,4,2,1,0,3], rayCase [1,3,1,1,1,1,2,2,1,2] [1768,6,8,0,1,359,360,21,269] []⟩,
  ⟨equations [52,38,12,10,4,2,1,0,3], rayCase [1,2,1,1,1,1,2,2,1,2] [1769,6,8,0,1,359,360,21,269] []⟩,
  ⟨equations [72,38,12,10,4,2,1,0,3], rayCase [1,1,1,1,1,1,2,2,1,2] [1770,6,8,0,1,359,360,21,269] []⟩,
  ⟨equations [38,12,10,4,2,1,0,3], .genL 7 (branches [[1771],[275],[1772],[13],[31],[231,7,5,1,3,0,2,4,6,8],[232,7,5,1,3,0,2,4,6,8],[233,7,5,1,3,0,2,4,6,8],[234,7,5,1,3,0,2,4,6,8],[233,144,5,1,3,0,2,4,6,8],[234,357,5,1,3,0,2,4,6,8],[803],[1773],[182],[480]])⟩,
  ⟨equations [12,10,4,2,1,0,3], .genR 4 (branches [[132],[132],[25],[192,804,5,697,3,0,2,4,6],[230,7,5,1,3,0,2,4,6],[192,804,5,789,3,0,2,4,6],[235,7,5,1,3,0,2,4,6],[14],[1774],[1775]])⟩,
  ⟨equations [29,33,10,4,2,1,0,3], .genL 7 (branches [[805],[13],[16],[214],[110],[13],[1776],[214],[1777],[775],[476],[1778],[774],[1779],[1780]])⟩,
  ⟨equations [26,33,10,4,2,1,0,3], .genL 7 (branches [[806],[13],[16],[26],[26],[13],[173],[26],[1781],[807],[1782],[1783],[1784],[1785],[1786]])⟩,
  ⟨equations [19,33,10,4,2,1,0,3], collision [1,2,3,4,5,6,8,16,17,18,27,28,29,39,40,50,51,61,62,73,74,75,76,87,98,109] [[26],[485],[205],[205,281,5,1,1787,0,2,4,6,8],[110],[1788],[1789],[110],[643],[1790],[1791],[1792],[1793],[1794],[1795],[49],[495],[495],[358],[808],[225],[358],[808],[809],[284],[73],[73]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block240 : List Node := [
  ⟨equations [50,15,33,10,4,2,1,0,3], rayCase [1,3,1,1,1,2,1,1,2,1] [1796,6,8,0,152,361,362,1797,179] []⟩,
  ⟨equations [15,33,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,28,29,30,41,42,49,52,53,63,64,65,75,76,87,98,109] [[175,226,227,7,363,0,2,4,6,8],[810],[810],[740],[48],[175,226,227,1798,1799,0,2,4,6,8],[741],[1800],[240,7,5,1,3,0,2,4,6,8],[175,226,227,443,1801,0,2,4,6,8],[1802],[364],[811],[175,226,227,812,813,0,2,4,6,8],[240,1803,5,1,3,0,2,4,6,8],[175,226,227,496,814,0,2,4,6,8],[175,226,227,363,7,0,2,4,6,8]]⟩,
  ⟨equations [34,33,10,4,2,1,0,3], .genL 7 (branches [[1804],[13],[16],[205,7,815,1,816,0,2,4,6,8],[26],[13],[173],[1805],[26],[817],[818],[819],[1806],[497],[498]])⟩,
  ⟨equations [38,33,10,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,17,27,28,29,30,39,40,41,42,43,53,54,64,65,76,87,98,109] [[233,700,5,7,3,0,2,4,6,8],[485],[202],[202],[233,7,5,820,3,0,2,4,6,8],[87],[480],[49],[499],[821],[821],[216],[233,344,5,118,3,0,2,4,6,8],[15]]⟩,
  ⟨equations [33,10,4,2,1,0,3], .genR 4 (branches [[237,7,5,1,3,0,2,4,6],[238,7,5,1,3,0,2,4,6],[239,7,5,1,3,0,2,4,6],[241,7,5,1,3,0,2,4,6],[242,7,5,1,3,0,2,4,6],[241,104,5,1,3,0,2,4,6],[243,7,5,1,3,0,2,4,6],[14],[10],[23]])⟩,
  ⟨equations [29,31,10,4,2,1,0,3], .genL 7 (branches [[805],[1807],[13],[214],[110],[13],[13],[70],[1808],[1809],[1810],[1811],[476],[1812],[1813]])⟩,
  ⟨equations [26,31,10,4,2,1,0,3], .genL 7 (branches [[806],[822],[13],[26],[26],[13],[13],[26],[66],[807],[1814],[1815],[1816],[1817],[1818]])⟩,
  ⟨equations [19,31,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,25,28,29,30,39,40,50,51,61,62,73,74,75,76,87,98,109] [[30],[160],[26],[13],[500],[159],[159],[213,285,281,1,823,0,2,4,6,8],[56],[495],[365],[358],[284],[809],[213,285,281,1,1819,0,2,4,6,8],[1820],[1821],[824],[1822],[825],[1823],[284],[73],[73]]⟩,
  ⟨equations [55,15,31,10,4,2,1,0,3], rayCase [1,2,1,1,1,2,1,1,2,1] [145,6,8,0,501,361,362,502,179] []⟩,
  ⟨equations [15,31,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,19,25,28,29,30,41,42,52,53,63,64,65,75,76,87,98,109] [[30],[167,502,185,501,1824,0,2,4,6,8],[167,479,185,7,363,0,2,4,6,8],[13],[248,7,5,1,3,0,2,4,6,8],[159],[352],[167,1825,185,826,823,0,2,4,6,8],[1826],[248,827,5,1,3,0,2,4,6,8],[167,1827,185,1828,1829,0,2,4,6,8],[167,113,185,812,813,0,2,4,6,8],[248,1830,5,1,3,0,2,4,6,8],[167,1831,185,496,814,0,2,4,6,8],[167,1832,185,363,7,0,2,4,6,8]]⟩,
  ⟨equations [34,31,10,4,2,1,0,3], .genL 7 (branches [[828],[503],[13],[213,285,7,1,816,0,2,4,6,8],[26],[1833],[13],[66],[26],[200],[1834],[819],[818],[497],[498]])⟩,
  ⟨equations [60,38,31,10,4,2,1,0,3], collision [1,2,3,4,5,6,7,9,16,17,18,19,25,29,30,31,38,41,42,43,52,53,54,64,65,76] [[1835],[176],[481],[9],[1836],[698],[181],[829],[1837],[1838],[1839],[1840],[481],[1841],[330],[1842],[1843],[1844],[1845],[830],[1846],[41],[829],[224],[1847],[330],[1848],[1849],[1850],[1851],[779],[1852],[350],[15],[1853],[11],[13]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block252 : List Node := [
  ⟨equations [38,31,10,4,2,1,0,3], .genR 3 (branches [[156],[156],[156],[1854],[62],[831],[178],[251,7,5,1,3,0,2,4,6,8],[234,504,5,118,3,0,2,4,6,8],[178],[234,504,5,1855,3,0,2,4,6,8],[11],[282],[11],[143]])⟩,
  ⟨equations [31,10,4,2,1,0,3], .genR 4 (branches [[245,7,5,1,3,0,2,4,6],[246,7,5,1,3,0,2,4,6],[247,7,5,1,3,0,2,4,6],[249,7,5,1,3,0,2,4,6],[250,7,5,1,3,0,2,4,6],[249,104,5,1,3,0,2,4,6],[252,7,5,1,3,0,2,4,6],[14],[10],[23]])⟩,
  ⟨equations [17,15,20,10,4,2,1,0,3], rayCase [1,1,1,1,1,2,1,1,2,1] [366,6,8,0,501,361,362,502,179] []⟩,
  ⟨equations [55,15,20,10,4,2,1,0,3], rayCase [1,2,1,1,1,3,1,1,3,1] [145,6,8,0,1856,361,362,1857,179] []⟩,
  ⟨equations [15,20,10,4,2,1,0,3], collision [1,2,3,4,15,16,17,18,25,26,27,28,29,30,31,41,42,52,53,64,65,75,76,87,98,109] [[30],[254,7,5,1,3,0,2,4,6,8],[255,7,5,1,3,0,2,4,6,8],[254,367,5,1,3,0,2,4,6,8],[126],[722],[13],[745],[746],[470],[254,1858,5,1,3,0,2,4,6,8],[672],[254,1859,5,1,3,0,2,4,6,8],[117],[211]]⟩,
  ⟨equations [34,20,10,4,2,1,0,3], .genL 7 (branches [[828],[503],[16],[13],[26],[1860],[832],[13],[26],[833],[200],[200],[817],[497],[498]])⟩,
  ⟨equations [38,20,10,4,2,1,0,3], .genR 3 (branches [[156],[94],[94],[74],[216],[831],[178],[62],[62],[178],[171],[11],[282],[11],[143]])⟩,
  ⟨equations [20,10,4,2,1,0,3], .genR 4 (branches [[132],[132],[25],[256,7,5,1,3,0,2,4,6],[257,7,5,1,3,0,2,4,6],[256,104,5,1,3,0,2,4,6],[258,7,5,1,3,0,2,4,6],[14],[10],[23]])⟩,
  ⟨equations [23,16,25,10,4,2,1,0,3], rayCase [1,1,1,1,1,3,1,1,3,1] [139,6,8,0,1861,113,228,1862,368] []⟩,
  ⟨equations [16,25,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,27,28,39,40,42,50,51,52,53,54,62,63,64,65,76,87,98,109] [[1863],[13],[177],[260,7,5,1,3,0,2,4,6,8],[834],[834],[1864],[453],[1865],[260,1866,5,1,3,0,2,4,6,8],[77],[369],[1867],[107],[260,1868,5,1,3,0,2,4,6,8]]⟩,
  ⟨equations [77,25,10,4,2,1,0,3], collision [1,2,3,4,5,6,7,16,18,19,26,27,29,30,41,42,52,53,63,64,65,75,76,87,98,109] [[10],[13],[276],[13],[335],[835],[474],[260,836,7,1,3,0,2,4,6,8],[835],[474],[1869],[1870],[260,836,837,1,3,0,2,4,6,8],[117],[1871],[370],[1872]]⟩,
  ⟨equations [5,25,10,4,2,1,0,3], .genR 4 (branches [[1873],[1874],[1875],[40],[1876],[204],[11],[12],[23],[371]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block264 : List Node := [
  ⟨equations [25,10,4,2,1,0,3], collision [1,2,3,4,15,16,17,26,27,28,38,39,42,50,51,53,61,62,63,64,65,75,76,87,98,109] [[261,7,5,1,3,0,2,4,6],[286],[50],[15],[15],[42],[42],[490],[490],[795],[262,7,5,1,3,0,2,4,6],[53],[53],[99],[263,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [5,16,30,10,4,2,1,0,3], .genR 4 (branches [[1877],[1878],[1879],[1880],[1881],[1882],[11],[10],[1883],[1884]])⟩,
  ⟨equations [16,30,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,27,28,31,38,39,42,50,53,61,62,63,64,65,75,76,87,98,109] [[1885],[505],[13],[505],[159],[1886],[1887],[1888],[1889],[174],[174],[372],[1890],[77],[77],[369],[506],[506],[1891],[265,7,5,1,3,0,2,4,6,8]]⟩,
  ⟨equations [30,10,4,2,1,0,3], collision [1,2,3,4,5,6,16,17,26,27,28,31,38,39,42,50,53,61,62,63,64,65,76,87,98,109] [[12],[33],[222],[33],[15],[266,7,5,1,3,0,2,4,6],[222],[33],[37],[37],[373],[46],[31],[53],[53],[99],[229],[53],[53],[99],[287],[287],[283]]⟩,
  ⟨equations [10,4,2,1,0,3], .genL 6 (branches [[223],[13],[13],[236,7,5,1,3,0,2,4],[244,7,5,1,3,0,2,4],[253,7,5,1,3,0,2,4],[259,7,5,1,3,0,2,4],[259,90,5,1,3,0,2,4],[264,7,5,1,3,0,2,4],[267,7,5,1,3,0,2,4]])⟩,
  ⟨equations [4,2,1,0,3], .genR 5 (branches [[148,7,5,1,3,0,2],[166,7,5,1,3,0,2],[228,7,5,1,3,0,2],[268,7,5,1,3,0,2],[14],[12]])⟩,
  ⟨equations [29,14,11,2,1,0,3], collision [1,2,3,4,15,16,17,18,19,20,28,39,50,51,52,53,54,62,63,64,65,74,76,87,98,109] [[95],[95],[351],[60],[60],[102],[89],[1892],[60],[60],[102],[89],[348],[101],[209],[1893],[38],[38],[210],[51],[11],[84],[211],[14],[51],[14]]⟩,
  ⟨equations [4,26,14,11,2,1,0,3], .genL 7 (branches [[1894],[507],[15],[25],[87],[16],[508],[1895],[1896],[1897],[1898],[1899],[1900],[1901],[1902]])⟩,
  ⟨equations [26,14,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,19,28,39,50,51,52,53,62,63,64,65,74,75,76,87,98,109] [[271,7,5,1,3,0,2,4,6],[96],[96],[89],[96],[96],[89],[102],[1903],[11],[11],[29],[51],[51],[14],[14]]⟩,
  ⟨equations [4,19,14,11,2,1,0,3], .genL 6 (branches [[138],[16],[15],[25],[16],[508],[1904],[1905],[1906],[621]])⟩,
  ⟨equations [4,18,19,14,11,2,1,0,3], .genL 6 (branches [[1907],[1908],[15],[71],[17],[1909],[1910],[1911],[1912],[1913]])⟩,
  ⟨equations [23,18,19,14,11,2,1,0,3], rayCase [1,2,1,1,2,3,1,1,1,1] [1914,6,8,1915,838,113,228,338,368] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block276 : List Node := [
  ⟨equations [18,19,14,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,39,40,50,51,52,62,63,64,65,74,75,76,87,98,109] [[274,7,5,1,3,0,2,4,6,8],[1916],[1917],[509],[509],[1918],[275,7,5,1,3,0,2,4,6,8],[340],[374],[12],[839]]⟩,
  ⟨equations [19,14,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,40,41,52,62,63,64,65,74,75,76,85,87,98,109] [[273,7,5,1,3,0,2,4,6],[212],[1919],[96],[29],[29],[51],[127],[14],[14],[97],[276,7,5,1,3,0,2,4,6],[16]]⟩,
  ⟨equations [115,21,15,14,11,2,1,0,3], rayCase [2,1,2,2,1,3,1,1,1,1] [1920,57,58,840,1921,1922,1923,1924,1925] []⟩,
  ⟨equations [21,15,14,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,27,28,29,39,40,41,42,51,52,53,64,65,74,75,76,87,98,109] [[140,1926,230,1,3,7,2,4,6,8],[1927],[140,1928,230,1,3,841,2,4,6,8],[140,1929,230,1,3,842,2,4,6,8],[278,7,5,1,3,0,2,4,6,8],[140,1930,230,1,3,118,2,4,6,8],[11],[11],[374],[12],[1931]]⟩,
  ⟨equations [15,14,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,27,28,39,40,50,51,52,53,63,64,65,74,75,76,85,87,98,109] [[142,288,5,1,7,0,2,4,6],[212],[142,288,5,1,327,0,2,4,6],[279,7,5,1,3,0,2,4,6],[730],[731],[51],[127],[14],[14],[97],[279,466,5,1,3,0,2,4,6],[16]]⟩,
  ⟨equations [14,11,2,1,0,3], .genR 4 (branches [[270,7,5,1,3,0,2,4],[272,7,5,1,3,0,2,4],[277,7,5,1,3,0,2,4],[280,7,5,1,3,0,2,4],[11],[11],[11],[26],[12],[10]])⟩,
  ⟨equations [29,8,11,2,1,0,3], collision [1,2,3,4,15,16,17,18,20,27,28,39,50,51,52,53,54,62,63,64,65,75,76,87,98,109] [[1932],[95],[95],[95],[351],[212],[60],[60],[102],[89],[348],[101],[209],[350],[38],[210],[11],[84],[732],[14],[14]]⟩,
  ⟨equations [4,26,8,11,2,1,0,3], .genL 6 (branches [[138],[16],[15],[66],[16],[173],[66],[1933],[1934],[1935]])⟩,
  ⟨equations [57,18,26,8,11,2,1,0,3], rayCase [1,3,1,1,3,2,1,1,1,1] [1936,6,8,1937,784,7,289,473,267] []⟩,
  ⟨equations [18,26,8,11,2,1,0,3], collision [1,2,3,4,5,6,7,17,18,19,28,29,40,41,42,52,53,54,63,64,65,75,76,87,98,109] [[284,7,5,1,3,0,2,4,6,8],[1938],[1939],[509],[843],[843],[284,118,5,1,3,0,2,4,6,8],[340],[340],[14],[844],[844],[12]]⟩,
  ⟨equations [26,8,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,19,27,28,39,50,51,52,53,62,63,64,65,75,76,85,87,98,109] [[283,7,5,1,3,0,2,4,6],[95],[212],[96],[96],[89],[351],[1940],[350],[11],[29],[49],[49],[14],[14],[285,7,5,1,3,0,2,4,6],[16]]⟩,
  ⟨equations [36,19,8,11,2,1,0,3], .genL 7 (branches [[138],[15],[15],[87],[93],[16],[182],[87],[845],[182],[1941],[846],[1942],[510],[1943]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block288 : List Node := [
  ⟨equations [12,19,8,11,2,1,0,3], .genL 7 (branches [[1944],[507],[15],[15],[93],[16],[216],[182],[93],[1945],[1946],[846],[803],[510],[1947]])⟩,
  ⟨equations [57,32,19,8,11,2,1,0,3], rayCase [1,2,1,1,2,2,1,1,1,1] [1948,6,8,1949,1950,7,289,1951,267] []⟩,
  ⟨equations [32,19,8,11,2,1,0,3], .genL 7 (branches [[1952],[507],[1953],[435],[289,7,5,1,3,0,2,4,6,8],[16],[15],[289,1954,5,1,3,0,2,4,6,8],[845],[15],[87],[93],[87],[510],[1955]])⟩,
  ⟨equations [19,8,11,2,1,0,3], .genL 6 (branches [[511],[511],[287,7,5,1,3,0,2,4,6],[288,7,5,1,3,0,2,4,6],[9],[288,325,5,1,3,0,2,4,6],[462],[290,7,5,1,3,0,2,4,6],[461],[1956]])⟩,
  ⟨equations [30,4,15,8,11,2,1,0,3], rayCase [1,1,1,1,1,4,1,1,3,1] [1957,6,8,5,1958,504,1959,1960,290] []⟩,
  ⟨equations [4,15,8,11,2,1,0,3], .genL 6 (branches [[138],[16],[15],[25],[16],[508],[159,0,7,1,3,5,2,4,6,8],[159,0,231,1,3,5,2,4,6,8],[162,230,7,1,3,5,2,4,6,8],[292,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [36,21,15,8,11,2,1,0,3], collision [1,2,3,4,5,6,7,8,17,18,19,30,31,40,41,42,43,52,53,54,65,75,76,87,98,109] [[102],[1961],[60],[1962],[1963],[629],[1964],[1965],[1966],[1967],[254],[1968],[1969],[12],[10]]⟩,
  ⟨equations [12,21,15,8,11,2,1,0,3], rayCase [2,1,2,2,1,2,1,1,1,1] [1970,57,58,500,291,1971,1972,1973,1974] []⟩,
  ⟨equations [25,21,15,8,11,2,1,0,3], .genL 7 (branches [[1975],[847],[1976],[1977],[1978],[848],[1979],[1980],[849],[328],[15],[110],[1981],[1982],[1983]])⟩,
  ⟨equations [30,21,15,8,11,2,1,0,3], .genL 7 (branches [[1984],[847],[1985],[1986],[1987],[848],[1988],[1989],[849],[1990],[1991],[1992],[15],[110],[102]])⟩,
  ⟨equations [21,15,8,11,2,1,0,3], .genL 6 (branches [[850],[850],[294,7,5,1,3,0,2,4,6,8],[295,7,5,1,3,0,2,4,6,8],[16],[295,367,5,1,3,0,2,4,6,8],[159,0,7,1,3,706,2,4,6,8],[159,0,1993,1,3,1994,2,4,6,8],[296,7,5,1,3,0,2,4,6,8],[297,7,5,1,3,0,2,4,6,8]])⟩,
  ⟨equations [15,8,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,27,28,29,39,40,41,51,52,53,63,64,65,75,76,85,87,98,109] [[293,7,5,1,3,0,2,4,6],[212],[293,1995,5,1,3,0,2,4,6],[293,648,5,1,3,0,2,4,6],[298,7,5,1,3,0,2,4,6],[1996],[49],[14],[14],[298,466,5,1,3,0,2,4,6],[16]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block300 : List Node := [
  ⟨equations [8,11,2,1,0,3], .genR 4 (branches [[282,7,5,1,3,0,2,4],[286,7,5,1,3,0,2,4],[291,7,5,1,3,0,2,4],[299,7,5,1,3,0,2,4],[299,754,5,1,3,0,2,4],[11],[11],[11],[12],[10]])⟩,
  ⟨equations [116,46,36,5,11,2,1,0,3], rayCase [2,1,2,2,1,1,1,1,1,1] [375,57,58,131,217,218,219,1997,220] []⟩,
  ⟨equations [60,46,36,5,11,2,1,0,3], rayCase [2,1,2,2,1,1,1,1,2,1] [375,57,58,131,217,218,219,1998,220] []⟩,
  ⟨equations [117,46,36,5,11,2,1,0,3], rayCase [2,1,2,2,1,1,1,1,3,1] [375,57,58,131,217,218,219,1999,220] []⟩,
  ⟨equations [118,46,36,5,11,2,1,0,3], rayCase [2,1,2,2,1,1,1,1,4,1] [375,57,58,131,217,218,219,2000,220] []⟩,
  ⟨equations [46,36,5,11,2,1,0,3], .genR 3 (branches [[2001],[259],[2002],[301,7,5,1,3,0,2,4,6,8],[72],[2003],[301,2004,5,1,3,0,2,4,6,8],[302,7,5,1,3,0,2,4,6,8],[2005],[302,130,5,1,3,0,2,4,6,8],[303,7,5,1,3,0,2,4,6,8],[2006],[304,7,5,1,3,0,2,4,6,8],[2007],[2008]])⟩,
  ⟨equations [52,36,5,11,2,1,0,3], collision [1,2,3,4,5,6,16,17,18,27,28,29,30,39,40,41,50,51,52,62,63,74,85,86,87,98] [[14],[11],[2009],[15],[450],[693],[2010],[452],[65],[2011],[442],[851],[2012],[2013],[158],[788],[2014],[175],[2015]]⟩,
  ⟨equations [36,5,11,2,1,0,3], .genL 7 (branches [[33],[15],[15],[305,7,5,1,3,0,2,4,6],[112],[75],[305,325,5,1,3,0,2,4,6],[306,7,5,1,3,0,2,4,6],[376],[2016],[2017],[376],[2018],[790],[2019]])⟩,
  ⟨equations [76,29,12,5,11,2,1,0,3], rayCase [1,4,1,1,4,1,1,1,1,1] [2020,6,8,2021,1,21,19,7,20] []⟩,
  ⟨equations [29,12,5,11,2,1,0,3], .genL 9 (branches [[270],[270],[2022],[154],[181],[181],[308,7,5,1,3,0,2,4,6,8],[205],[852],[26],[377],[2023],[2024],[2025],[378],[365],[2026],[2027],[379],[512],[2028],[2029],[853],[513],[2030],[2031],[2032],[2033]])⟩,
  ⟨equations [49,26,12,5,11,2,1,0,3], rayCase [1,3,1,1,3,1,1,1,1,1] [854,6,8,855,1,21,19,514,20] []⟩,
  ⟨equations [26,12,5,11,2,1,0,3], collision [1,2,3,4,5,6,7,15,18,19,27,28,29,30,41,42,52,53,54,63,65,74,76,87,98,109] [[176],[13],[14],[13],[214],[170],[2034],[515],[310,7,5,1,3,0,2,4,6,8],[515],[2035],[310,856,5,1,3,0,2,4,6,8],[857],[858],[332],[859],[11],[213],[9]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block312 : List Node := [
  ⟨equations [43,19,12,5,11,2,1,0,3], rayCase [1,2,1,1,2,1,1,1,1,1] [516,6,8,517,1,21,19,514,20] []⟩,
  ⟨equations [49,19,12,5,11,2,1,0,3], rayCase [1,3,1,1,3,1,1,1,2,1] [854,6,8,855,1,21,19,2036,20] []⟩,
  ⟨equations [19,12,5,11,2,1,0,3], collision [1,2,3,4,5,6,15,17,18,19,27,28,29,30,41,42,52,53,54,64,65,74,76,87,98,109] [[176],[13],[14],[284],[312,7,5,1,3,0,2,4,6,8],[515],[313,7,5,1,3,0,2,4,6,8],[312,130,5,1,3,0,2,4,6,8],[824],[312,856,5,1,3,0,2,4,6,8],[860],[73],[11],[11],[312,861,5,1,3,0,2,4,6,8],[9]]⟩,
  ⟨equations [43,28,12,5,11,2,1,0,3], rayCase [1,2,1,1,2,1,1,1,2,1] [516,6,8,517,1,21,19,2037,20] []⟩,
  ⟨equations [28,12,5,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,30,31,41,42,52,53,54,64,65,76,85,87,98,109] [[167,2038,292,1,3,7,2,4,6,8],[167,2039,7,1,3,292,2,4,6,8],[315,7,5,1,3,0,2,4,6,8],[167,514,155,1,3,862,2,4,6,8],[167,61,2040,1,3,326,2,4,6,8],[315,863,5,1,3,0,2,4,6,8],[513],[167,113,2041,1,3,2042,2,4,6,8],[864],[29],[167,456,865,1,3,866,2,4,6,8],[11],[315,2043,5,1,3,0,2,4,6,8],[167,344,2044,1,3,2045,2,4,6,8],[17]]⟩,
  ⟨equations [43,42,12,5,11,2,1,0,3], rayCase [1,2,1,1,2,1,1,1,3,1] [516,6,8,517,1,21,19,2046,20] []⟩,
  ⟨equations [42,12,5,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,27,28,29,30,31,41,42,52,53,54,61,64,65,76,87,98,109] [[168,133,292,1,3,7,2,4,6,8],[168,133,7,1,3,292,2,4,6,8],[317,7,5,1,3,0,2,4,6,8],[168,133,155,1,3,862,2,4,6,8],[158],[158],[2047],[42],[168,133,863,1,3,867,2,4,6,8],[518],[168,133,2048,1,3,2049,2,4,6,8],[260],[341],[317,2050,5,1,3,0,2,4,6,8],[868],[869],[168,133,865,1,3,866,2,4,6,8]]⟩,
  ⟨equations [12,5,11,2,1,0,3], .genR 4 (branches [[309,7,5,1,3,0,2,4,6],[311,7,5,1,3,0,2,4,6],[314,7,5,1,3,0,2,4,6],[174,2051,5,1,456,0,2,4,6],[314,90,5,1,3,0,2,4,6],[316,7,5,1,3,0,2,4,6],[14],[318,7,5,1,3,0,2,4,6],[10],[122]])⟩,
  ⟨equations [28,20,5,11,2,1,0,3], collision [1,2,3,4,5,15,16,27,37,38,39,40,41,49,50,51,52,53,54,64,65,76,85,87,98,109] [[221,105,5,1,3,7,2,4,6,8],[336],[232],[221,105,5,1,3,61,2,4,6,8],[380],[380],[117],[870],[224],[224],[29],[75],[11],[225],[871],[17]]⟩,
  ⟨equations [42,20,5,11,2,1,0,3], collision [1,2,3,4,5,15,16,37,38,39,40,41,42,49,50,51,52,53,54,63,64,65,76,87,98,109] [[223,105,5,1,3,7,2,4,6,8],[336],[232],[380],[380],[117],[870],[872],[224],[500],[872],[224],[2052],[260],[85],[142],[75]]⟩,
  ⟨equations [20,5,11,2,1,0,3], .genR 4 (branches [[2053],[25],[25],[25],[794],[320,7,5,1,3,0,2,4,6],[14],[321,7,5,1,3,0,2,4,6],[10],[122]])⟩,
  ⟨equations [4,32,5,11,2,1,0,3], .genR 4 (branches [[2054],[2055],[519],[519],[2056],[221,520,7,381,3,5,2,4,6,8],[12],[223,520,7,381,3,5,2,4,6,8],[873],[2057]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block324 : List Node := [
  ⟨equations [51,32,5,11,2,1,0,3], collision [1,2,3,4,5,6,7,15,16,17,18,29,30,40,41,52,53,63,64,74,75,85,86,87,98,109] [[221,2058,2059,874,3,7,2,4,6,8],[13],[141],[2060],[2061],[875],[876],[221,2062,2063,2064,3,742,2,4,6,8],[2065],[2066],[211],[2067],[871]]⟩,
  ⟨equations [32,5,11,2,1,0,3], collision [1,2,3,4,5,6,7,8,15,16,17,18,19,30,40,41,42,43,52,53,54,65,76,87,98,109] [[323,7,5,1,3,0,2,4,6],[15],[114],[2068],[2069],[2070],[2071],[2072],[2073],[2074],[87],[323,826,5,1,3,0,2,4,6],[53],[324,7,5,1,3,0,2,4,6],[25],[25]]⟩,
  ⟨equations [25,5,11,2,1,0,3], collision [1,2,3,4,6,15,16,17,18,28,29,37,39,40,41,43,51,52,62,63,64,65,76,87,98,109] [[172],[15],[15],[382],[15],[184],[877],[40],[271],[877],[40],[42],[53],[796],[111],[25],[25],[25],[287]]⟩,
  ⟨equations [30,5,11,2,1,0,3], collision [1,2,3,4,6,7,15,16,17,18,19,28,29,30,32,37,38,39,40,43,51,65,76,87,98,109] [[286],[33],[15],[15],[329],[2075],[293],[293],[383],[15],[40],[382],[123],[37],[293],[383],[37],[183],[116],[116],[878],[521],[46],[46],[31],[123],[37],[383],[491],[183],[878],[492],[493],[46],[31],[2076],[799],[800],[801],[802],[2077]]⟩,
  ⟨equations [5,11,2,1,0,3], .genL 6 (branches [[13],[13],[307,7,5,1,3,0,2,4],[319,7,5,1,3,0,2,4],[13],[319,45,5,1,3,0,2,4],[322,7,5,1,3,0,2,4],[325,7,5,1,3,0,2,4],[326,7,5,1,3,0,2,4],[327,7,5,1,3,0,2,4]])⟩,
  ⟨equations [34,24,36,10,11,2,1,0,3], .genL 7 (branches [[2078],[2079],[9],[98],[2080],[2081],[2082],[2083],[2084],[2085],[2086],[2087],[2088],[2089],[2090]])⟩,
  ⟨equations [38,24,36,10,11,2,1,0,3], rayCase [2,1,2,2,1,1,2,2,1,2] [2091,57,58,2092,2093,2094,2095,2096,2097] []⟩,
  ⟨equations [24,36,10,11,2,1,0,3], .genR 4 (branches [[879],[879],[2098],[301,701,344,1,2099,0,2,4,6,8],[329,7,5,1,3,0,2,4,6,8],[301,2100,2101,1,2102,0,2,4,6,8],[330,7,5,1,3,0,2,4,6,8],[12],[780],[54]])⟩,
  ⟨equations [77,36,10,11,2,1,0,3], collision [1,2,3,4,5,6,7,8,17,18,19,20,30,31,41,42,50,52,53,63,64,75,76,87,98,109] [[711],[2103],[301,384,290,1,710,0,2,4,6,8],[2104],[2105],[2106],[880],[301,384,290,1,2107,0,2,4,6,8],[2108],[2109],[158],[2110],[880],[452],[2111],[158],[268],[301,384,290,1,840,0,2,4,6,8],[2112],[158],[268],[301,384,290,1,455,0,2,4,6,8]]⟩,
  ⟨equations [52,78,36,10,11,2,1,0,3], .genR 4 (branches [[2113],[2114],[202],[2115],[470],[205],[272],[10],[2116],[2117]])⟩,
  ⟨equations [78,36,10,11,2,1,0,3], .genL 7 (branches [[505],[13],[13],[301,2118,7,1,273,0,2,4,6,8],[2119],[2120],[301,815,367,1,273,0,2,4,6,8],[333,7,5,1,3,0,2,4,6,8],[881],[2121],[2122],[881],[2123],[2124],[2125]])⟩,
  ⟨equations [36,10,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,27,28,38,39,49,50,51,61,62,63,64,65,73,75,76,87,98,109] [[11],[331,7,5,1,3,0,2,4,6],[2126],[73],[332],[73],[73],[332,7,5,1,3,0,2,4,6],[334,7,5,1,3,0,2,4,6],[139],[346],[334,2127,5,1,3,0,2,4,6]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block336 : List Node := [
  ⟨equations [29,12,10,11,2,1,0,3], .genR 3 (branches [[62],[94],[94],[74],[308,21,5,1,882,0,2,4,6,8],[11],[11],[143],[709],[2128],[2129],[2130],[12],[2131],[2132]])⟩,
  ⟨equations [26,12,10,11,2,1,0,3], .genL 7 (branches [[2133],[822],[13],[13],[310,385,5,1,90,0,2,4,6,8],[16],[294],[26],[377],[310,385,5,1,522,0,2,4,6,8],[378],[365],[379],[512],[2134]])⟩,
  ⟨equations [19,12,10,11,2,1,0,3], .genL 7 (branches [[270],[270],[13],[13],[312,385,5,1,90,0,2,4,6,8],[16],[294],[26],[377],[312,385,5,1,522,0,2,4,6,8],[378],[365],[379],[512],[853]])⟩,
  ⟨equations [79,15,12,10,11,2,1,0,3], rayCase [2,1,2,2,1,2,1,1,2,1] [2135,57,58,2136,494,468,289,441,186] []⟩,
  ⟨equations [119,15,12,10,11,2,1,0,3], rayCase [1,2,1,1,2,1,2,2,1,2] [2137,6,8,2138,1,2139,443,21,2140] []⟩,
  ⟨equations [120,15,12,10,11,2,1,0,3], .genR 2 (branches [[2141],[2142],[523],[523],[2143],[883],[2144],[2145],[2146],[2147],[883],[2148],[2149],[2150],[663],[202],[2151],[2152],[2153],[2154],[2155]])⟩,
  ⟨equations [15,12,10,11,2,1,0,3], .genL 8 (branches [[2156],[884],[884],[154],[339,7,5,1,3,0,2,4,6,8],[167,21,2157,1,45,2158,2,4,6,8],[776],[852],[2159],[167,21,2160,1,2161,827,2,4,6,8],[110],[339,2162,5,1,3,0,2,4,6,8],[167,21,2163,1,2164,2165,2,4,6,8],[340,7,5,1,3,0,2,4,6,8],[2166],[340,882,5,1,3,0,2,4,6,8],[341,7,5,1,3,0,2,4,6,8],[2167],[2168],[825],[2169]])⟩,
  ⟨equations [34,12,10,11,2,1,0,3], .genL 7 (branches [[2170],[503],[832],[13],[312,2171,2172,1,90,0,2,4,6,8],[16],[294],[173],[26],[312,2173,2174,1,522,0,2,4,6,8],[173],[378],[200],[379],[2175]])⟩,
  ⟨equations [38,12,10,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,19,27,28,29,30,31,50,51,52,53,54,64,65,76,87,98,109] [[234,133,5,1,3,7,2,4,6,8],[234,133,5,1,3,292,2,4,6,8],[486],[486],[2176],[364],[364],[364],[2177],[2178],[234,133,5,1,3,867,2,4,6,8],[2179],[234,133,5,1,3,2180,2,4,6,8],[518],[2181],[268],[15]]⟩,
  ⟨equations [12,10,11,2,1,0,3], .genR 4 (branches [[336,7,5,1,3,0,2,4,6],[337,7,5,1,3,0,2,4,6],[338,7,5,1,3,0,2,4,6],[342,7,5,1,3,0,2,4,6],[343,7,5,1,3,0,2,4,6],[342,104,5,1,3,0,2,4,6],[344,7,5,1,3,0,2,4,6],[14],[10],[23]])⟩,
  ⟨equations [15,20,10,11,2,1,0,3], .genR 3 (branches [[524],[2182],[885],[204],[254,886,5,1,3,118,2,4,6,8],[103],[103],[75],[11],[254,887,5,1,3,888,2,4,6,8],[93],[11],[12],[97],[187]])⟩,
  ⟨equations [80,34,20,10,11,2,1,0,3], rayCase [1,2,1,1,2,3,1,1,3,1] [2183,6,8,889,2184,525,386,2185,113] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block348 : List Node := [
  ⟨equations [34,20,10,11,2,1,0,3], .genR 3 (branches [[2186],[2187],[40],[2188],[347,7,5,1,3,0,2,4,6,8],[103],[62],[75],[213],[11],[11],[890],[12],[97],[187]])⟩,
  ⟨equations [38,20,10,11,2,1,0,3], .genR 3 (branches [[2189],[94],[94],[74],[40],[103],[103],[75],[62],[891],[171],[11],[12],[11],[143]])⟩,
  ⟨equations [20,10,11,2,1,0,3], .genR 4 (branches [[132],[132],[25],[346,7,5,1,3,0,2,4,6],[348,7,5,1,3,0,2,4,6],[346,104,5,1,3,0,2,4,6],[349,7,5,1,3,0,2,4,6],[14],[10],[23]])⟩,
  ⟨equations [34,4,32,10,11,2,1,0,3], .genL 7 (branches [[2190],[2191],[2192],[2193],[112],[2194],[2195],[2196],[2197],[9],[98],[2198],[2199],[2200],[2201]])⟩,
  ⟨equations [38,4,32,10,11,2,1,0,3], .genR 3 (branches [[2202],[2203],[2204],[2205],[2206],[2207],[892],[134],[142],[892],[2208],[11],[2209],[2210],[2211]])⟩,
  ⟨equations [4,32,10,11,2,1,0,3], .genR 4 (branches [[893],[893],[519],[254,139,7,381,3,5,2,4,6,8],[351,7,5,1,3,0,2,4,6,8],[254,139,155,381,3,5,2,4,6,8],[352,7,5,1,3,0,2,4,6,8],[12],[873],[2212]])⟩,
  ⟨equations [21,57,32,10,11,2,1,0,3], rayCase [1,2,1,1,2,2,1,1,2,1] [2213,6,8,2214,894,5,895,896,2215] []⟩,
  ⟨equations [57,32,10,11,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,19,29,30,41,42,52,53,63,64,65,73,75,76,87,98,109] [[254,85,2216,874,3,7,2,4,6,8],[13],[141],[254,2217,690,2218,3,2219,2,4,6,8],[897],[897],[2220],[370],[254,2221,2222,496,3,2223,2,4,6,8],[89],[786],[354,7,5,1,3,0,2,4,6,8],[254,2224,233,2225,3,2226,2,4,6,8],[2227],[898],[628],[2228]]⟩,
  ⟨equations [15,32,10,11,2,1,0,3], .genR 3 (branches [[899],[103],[103],[75],[254,886,5,2229,3,118,2,4,6,8],[387],[387],[204],[11],[254,887,5,2230,3,888,2,4,6,8],[93],[2231],[12],[2232],[2233]])⟩,
  ⟨equations [38,32,10,11,2,1,0,3], .genR 3 (branches [[899],[103],[103],[75],[62],[900],[900],[2234],[40],[387],[204],[11],[12],[11],[143]])⟩,
  ⟨equations [4,5,32,10,11,2,1,0,3], rayCase [1,1,1,1,1,2,2,2,2,2] [367,6,8,7,894,2235,2236,896,2237] []⟩,
  ⟨equations [5,32,10,11,2,1,0,3], collision [1,2,3,4,5,6,7,8,15,16,17,18,29,30,31,40,41,42,43,53,54,65,76,87,98,109] [[358,7,5,1,3,0,2,4,6,8],[13],[141],[2238],[2239],[2240],[2241],[2242],[2243],[2244],[358,2245,5,1,3,0,2,4,6,8],[70],[446],[2246],[370],[40]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block360 : List Node := [
  ⟨equations [32,10,11,2,1,0,3], collision [1,2,3,4,5,6,7,15,16,17,18,29,40,41,42,51,52,53,54,64,65,75,76,87,98,109] [[353,7,5,1,3,0,2,4,6],[15],[114],[15],[114],[355,7,5,1,3,0,2,4,6],[355,2247,5,1,3,0,2,4,6],[53],[99],[356,7,5,1,3,0,2,4,6],[357,7,5,1,3,0,2,4,6],[359,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [5,25,10,11,2,1,0,3], .genR 4 (branches [[901],[901],[2248],[2249],[2250],[2251],[11],[12],[23],[371]])⟩,
  ⟨equations [25,10,11,2,1,0,3], collision [1,2,3,4,5,15,16,17,27,28,37,38,39,42,50,53,61,62,63,64,65,75,76,87,98,109] [[261,288,5,1,7,0,2,4,6],[902],[382],[50],[15],[15],[261,288,5,1,125,0,2,4,6],[271],[15],[42],[53],[53],[99],[287],[287],[283],[361,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [30,10,11,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,28,29,31,37,38,40,42,43,51,52,54,63,65,76,87,98,109] [[266,288,5,1,7,0,2,4,6],[902],[286],[33],[15],[15],[382],[123],[37],[123],[37],[123],[37],[2252],[373],[46],[31],[40],[99],[229],[184],[283],[2253],[719],[2254],[2255]]⟩,
  ⟨equations [10,11,2,1,0,3], .genL 6 (branches [[13],[13],[335,7,5,1,3,0,2,4],[345,7,5,1,3,0,2,4],[13],[345,45,5,1,3,0,2,4],[350,7,5,1,3,0,2,4],[360,7,5,1,3,0,2,4],[362,7,5,1,3,0,2,4],[363,7,5,1,3,0,2,4]])⟩,
  ⟨equations [11,2,1,0,3], .genR 5 (branches [[281,7,5,1,3,0,2],[300,7,5,1,3,0,2],[328,7,5,1,3,0,2],[364,7,5,1,3,0,2],[14],[12]])⟩,
  ⟨equations [29,14,9,2,1,0,3], collision [1,2,3,4,5,8,9,15,16,27,28,29,30,31,32,43,54,62,63,64,65,74,76,87,98,109] [[9],[2256],[43],[43],[151],[98],[2257],[75],[43],[43],[151],[98],[2258],[101],[209],[723],[101],[101],[209],[903],[198],[2259],[2260],[457],[11],[84],[211],[14],[11],[84],[211],[14],[51],[14]]⟩,
  ⟨equations [26,14,9,2,1,0,3], collision [1,2,3,4,5,6,7,8,15,16,28,29,30,31,32,43,54,63,64,65,74,75,76,87,98,109] [[9],[9],[43],[9],[43],[98],[258],[208],[98],[151],[168],[903],[198],[198],[457],[2261],[11],[11],[14],[904],[11],[11],[14],[904],[51],[14],[14]]⟩,
  ⟨equations [25,17,19,14,9,2,1,0,3], rayCase [1,1,1,1,2,3,1,1,1,1] [44,6,8,234,526,2262,2263,2264,2265] []⟩,
  ⟨equations [17,19,14,9,2,1,0,3], .genL 6 (branches [[2266],[109],[16],[153],[16],[16],[153],[2267],[368,7,5,1,3,0,2,4,6,8],[2268]])⟩,
  ⟨equations [19,14,9,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,25,27,38,39,50,51,52,62,63,64,65,74,75,76,87,98,109] [[36],[9],[9],[369,7,5,1,3,0,2,4,6],[121],[121],[43],[729],[121],[208],[2269],[89],[96],[29],[51],[14],[14]]⟩,
  ⟨equations [30,15,14,9,2,1,0,3], .genR 3 (branches [[905],[905],[339],[294],[294],[71],[71],[2270],[14],[12],[839],[14],[2271],[2272],[2273]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block372 : List Node := [
  ⟨equations [15,14,9,2,1,0,3], .genL 6 (branches [[86],[86],[9],[43],[9],[9],[43],[2274],[2275],[371,7,5,1,3,0,2,4,6]])⟩,
  ⟨equations [14,9,2,1,0,3], .genR 4 (branches [[366,7,5,1,3,0,2,4],[367,7,5,1,3,0,2,4],[370,7,5,1,3,0,2,4],[372,7,5,1,3,0,2,4],[11],[11],[11],[26],[12],[10]])⟩,
  ⟨equations [79,52,12,8,9,2,1,0,3], rayCase [2,1,2,2,3,2,1,1,1,1] [2276,57,58,2277,494,468,289,527,186] []⟩,
  ⟨equations [52,12,8,9,2,1,0,3], .genL 8 (branches [[2278],[435],[154],[154],[374,7,5,1,3,0,2,4,6,8],[670],[2279],[15],[15],[102],[2280],[2281],[2282],[102],[2283],[2284],[906],[907],[2285],[907],[2286]])⟩,
  ⟨equations [12,8,9,2,1,0,3], .genL 7 (branches [[33],[15],[15],[15],[112],[339],[9],[375,7,5,1,3,0,2,4,6],[112],[328],[2287],[112],[691],[2288],[528]])⟩,
  ⟨equations [57,17,20,8,9,2,1,0,3], rayCase [1,1,1,1,2,2,1,1,1,1] [44,6,8,234,295,7,289,2289,267] []⟩,
  ⟨equations [17,20,8,9,2,1,0,3], .genL 7 (branches [[2290],[141],[908],[13],[377,7,5,1,3,0,2,4,6,8],[2291],[13],[13],[170],[833],[377,357,5,1,3,0,2,4,6,8],[170],[2292],[2293],[2294]])⟩,
  ⟨equations [23,20,8,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,19,25,29,30,41,42,52,53,54,64,65,75,76,87,98,109] [[30],[16],[16],[13],[13],[13],[377,261,7,1,3,0,2,4,6,8],[388],[159],[2295],[2296],[377,261,837,1,3,0,2,4,6,8],[377,261,2297,1,3,0,2,4,6,8],[72],[12],[12]]⟩,
  ⟨equations [18,20,8,9,2,1,0,3], .genR 3 (branches [[2298],[2299],[74],[74],[377,525,2300,1,3,0,2,4,6,8],[2301],[377,2302,2303,1,3,0,2,4,6,8],[72],[72],[2304],[12],[2305],[2306],[122],[2307]])⟩,
  ⟨equations [20,8,9,2,1,0,3], collision [1,2,3,4,15,25,26,27,37,38,39,40,49,50,51,52,62,63,64,74,75,85,86,87,98,109] [[36],[378,7,5,1,3,0,2,4,6],[898],[78],[78],[379,7,5,1,3,0,2,4,6],[296],[14],[49],[380,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [121,15,25,8,9,2,1,0,3], rayCase [1,1,1,1,2,3,2,2,1,2] [2308,6,8,526,2309,2310,529,520,152] []⟩,
  ⟨equations [15,25,8,9,2,1,0,3], .genR 2 (branches [[524],[524],[885],[387],[665],[2311],[2312],[94],[74],[74],[382,7,5,1,3,0,2,4,6,8],[221],[221],[72],[347],[906],[2313],[347],[2314],[97],[2315]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block384 : List Node := [
  ⟨equations [25,8,9,2,1,0,3], .genR 4 (branches [[132],[25],[25],[383,7,5,1,3,0,2,4,6],[383,90,5,1,3,0,2,4,6],[14],[14],[14],[10],[23]])⟩,
  ⟨equations [30,8,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,20,27,28,31,38,39,42,50,51,53,54,65,75,76,87,98,109] [[9],[9],[33],[33],[15],[33],[37],[389],[116],[46],[46],[31],[31],[37],[373],[46],[31],[31],[229],[229],[14],[14]]⟩,
  ⟨equations [8,9,2,1,0,3], .genL 6 (branches [[59],[59],[13],[376,7,5,1,3,0,2,4],[13],[13],[381,7,5,1,3,0,2,4],[376,90,5,1,3,0,2,4],[384,7,5,1,3,0,2,4],[385,7,5,1,3,0,2,4]])⟩,
  ⟨equations [29,12,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,17,18,19,25,28,29,30,41,52,53,54,62,63,65,74,76,87,98,109] [[30],[16],[16],[13],[126],[909],[126],[297],[225],[353],[225],[225],[2316],[175],[175],[29],[29],[2317],[2318],[11],[143],[2319],[9]]⟩,
  ⟨equations [68,26,12,5,9,2,1,0,3], rayCase [1,2,1,1,3,1,1,1,1,1] [527,6,8,910,1,21,19,2320,20] []⟩,
  ⟨equations [26,12,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,17,18,19,25,28,29,30,41,42,52,53,54,63,65,74,76,87,98,109] [[30],[16],[16],[13],[126],[909],[126],[297],[2321],[353],[388,7,5,1,3,0,2,4,6,8],[225],[388,861,5,1,3,0,2,4,6,8],[857],[858],[332],[859],[11],[213],[9]]⟩,
  ⟨equations [17,19,12,5,9,2,1,0,3], rayCase [1,1,1,1,2,1,1,1,1,1] [366,6,8,145,1,21,19,2322,20] []⟩,
  ⟨equations [68,19,12,5,9,2,1,0,3], rayCase [1,2,1,1,3,1,1,1,2,1] [527,6,8,910,1,21,19,2323,20] []⟩,
  ⟨equations [19,12,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,17,18,19,25,28,29,30,41,42,52,53,54,64,65,74,76,87,98,109] [[30],[16],[16],[13],[126],[390,7,5,1,3,0,2,4,6,8],[126],[297],[390,530,5,1,3,0,2,4,6,8],[353],[391,7,5,1,3,0,2,4,6,8],[390,266,5,1,3,0,2,4,6,8],[390,208,5,1,3,0,2,4,6,8],[860],[73],[11],[11],[390,2324,5,1,3,0,2,4,6,8],[9]]⟩,
  ⟨equations [17,28,12,5,9,2,1,0,3], rayCase [1,1,1,1,2,1,1,1,2,1] [366,6,8,145,1,21,19,2325,20] []⟩,
  ⟨equations [28,12,5,9,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,25,28,29,30,31,41,42,52,53,54,64,65,76,85,87,98,109] [[30],[16],[16],[393,7,5,1,3,0,2,4,6,8],[388],[126],[297],[393,530,5,1,3,0,2,4,6,8],[2326],[393,2327,5,1,3,0,2,4,6,8],[513],[811],[864],[29],[72],[11],[393,2328,5,1,3,0,2,4,6,8],[2329],[17]]⟩,
  ⟨equations [17,42,12,5,9,2,1,0,3], rayCase [1,1,1,1,2,1,1,1,3,1] [366,6,8,145,1,21,19,2330,20] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block396 : List Node := [
  ⟨equations [42,12,5,9,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,25,28,29,30,31,41,42,52,53,54,61,64,65,76,87,98,109] [[30],[16],[16],[395,7,5,1,3,0,2,4,6,8],[388],[126],[297],[395,530,5,1,3,0,2,4,6,8],[2331],[268],[851],[42],[2332],[518],[2333],[260],[341],[395,471,5,1,3,0,2,4,6,8],[868],[869],[72]]⟩,
  ⟨equations [12,5,9,2,1,0,3], .genR 4 (branches [[387,7,5,1,3,0,2,4,6],[389,7,5,1,3,0,2,4,6],[392,7,5,1,3,0,2,4,6],[66],[392,90,5,1,3,0,2,4,6],[394,7,5,1,3,0,2,4,6],[14],[396,7,5,1,3,0,2,4,6],[10],[122]])⟩,
  ⟨equations [48,17,20,5,9,2,1,0,3], rayCase [1,1,1,1,2,2,2,2,1,2] [44,6,8,234,295,531,911,61,912] []⟩,
  ⟨equations [54,17,20,5,9,2,1,0,3], rayCase [1,1,1,1,2,2,2,2,2,2] [44,6,8,234,295,531,911,152,912] []⟩,
  ⟨equations [17,20,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,19,28,29,30,31,41,42,43,52,53,54,65,76,87,98,109] [[16],[908],[13],[199],[2334],[181],[398,7,5,1,3,0,2,4,6,8],[399,7,5,1,3,0,2,4,6,8],[398,760,5,1,3,0,2,4,6,8],[176],[176]]⟩,
  ⟨equations [20,5,9,2,1,0,3], collision [1,2,3,4,5,15,16,25,27,28,38,39,40,41,43,49,50,51,52,53,54,65,76,87,98,109] [[36],[9],[9],[400,7,5,1,3,0,2,4,6],[121],[913],[400,511,5,1,3,0,2,4,6],[78],[78],[39],[499],[42],[42],[914],[2335],[111],[111],[111]]⟩,
  ⟨equations [25,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,27,28,29,30,39,40,41,51,53,54,64,65,76,87,98,109] [[9],[9],[15],[15],[50],[50],[184],[40],[40],[53],[31],[42],[42],[25]]⟩,
  ⟨equations [30,5,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,19,27,28,29,38,39,40,50,51,62,64,65,76,87,98,109] [[9],[9],[33],[33],[15],[33],[37],[33],[293],[37],[183],[40],[915],[116],[116],[521],[46],[46],[31],[31],[296],[37],[491],[183],[40],[184]]⟩,
  ⟨equations [5,9,2,1,0,3], .genL 6 (branches [[59],[59],[13],[397,7,5,1,3,0,2,4],[13],[13],[401,7,5,1,3,0,2,4],[397,90,5,1,3,0,2,4],[402,7,5,1,3,0,2,4],[403,7,5,1,3,0,2,4]])⟩,
  ⟨equations [29,17,12,10,9,2,1,0,3], .genL 7 (branches [[2336],[2337],[2338],[9],[2339],[2340],[916],[2341],[2342],[917],[2343],[2344],[2345],[2346],[2347]])⟩,
  ⟨equations [26,17,12,10,9,2,1,0,3], .genL 7 (branches [[2348],[2349],[2350],[9],[2351],[2352],[916],[84],[2353],[917],[2354],[2355],[2356],[2357],[2358]])⟩,
  ⟨equations [15,17,12,10,9,2,1,0,3], rayCase [1,1,1,1,2,1,2,2,1,2] [44,6,8,234,1,2359,2360,21,2361] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block408 : List Node := [
  ⟨equations [38,17,12,10,9,2,1,0,3], collision [1,2,3,4,5,6,7,15,17,18,19,28,29,30,31,32,40,42,43,53,54,65,76,87,98,109] [[17],[9],[2362],[328],[918],[758],[2363],[2364],[2365],[2366],[2367],[523],[259],[2368],[2369]]⟩,
  ⟨equations [17,12,10,9,2,1,0,3], .genR 4 (branches [[405,7,5,1,3,0,2,4,6,8],[406,7,5,1,3,0,2,4,6,8],[390,5,7,1,2370,0,2,4,6,8],[407,7,5,1,3,0,2,4,6,8],[390,5,2371,1,2372,0,2,4,6,8],[407,155,5,1,3,0,2,4,6,8],[408,7,5,1,3,0,2,4,6,8],[12],[764],[2373]])⟩,
  ⟨equations [29,37,12,10,9,2,1,0,3], rayCase [1,3,1,1,4,1,1,1,1,1] [2374,6,8,2375,1,120,2376,21,2377] []⟩,
  ⟨equations [37,12,10,9,2,1,0,3], .genR 4 (branches [[410,7,5,1,3,0,2,4,6,8],[388,830,7,1,532,0,2,4,6,8],[390,2378,7,1,532,0,2,4,6,8],[2379],[390,2380,2381,1,532,0,2,4,6,8],[2382],[2383],[12],[23],[2384]])⟩,
  ⟨equations [12,10,9,2,1,0,3], collision [1,2,3,4,5,15,16,17,25,27,28,29,39,40,41,51,52,53,63,64,65,75,76,87,98,109] [[36],[9],[9],[409,7,5,1,3,0,2,4,6],[121],[339],[409,231,5,1,3,0,2,4,6],[411,7,5,1,3,0,2,4,6],[411,919,5,1,3,0,2,4,6],[298],[411,390,5,1,3,0,2,4,6]]⟩,
  ⟨equations [15,20,10,9,2,1,0,3], .genR 3 (branches [[2385],[94],[94],[74],[216],[221],[2386],[171],[11],[178],[93],[11],[12],[122],[2387]])⟩,
  ⟨equations [80,34,20,10,9,2,1,0,3], rayCase [1,1,1,1,2,2,1,1,2,1] [2388,6,8,889,2389,525,386,2390,113] []⟩,
  ⟨equations [34,20,10,9,2,1,0,3], .genR 3 (branches [[2391],[94],[62],[74],[414,7,5,1,3,0,2,4,6,8],[62],[62],[414,2392,5,1,3,0,2,4,6,8],[213],[11],[11],[890],[12],[122],[2393]])⟩,
  ⟨equations [38,20,10,9,2,1,0,3], .genR 3 (branches [[2394],[94],[94],[74],[62],[2395],[178],[62],[62],[221],[171],[11],[12],[11],[143]])⟩,
  ⟨equations [20,10,9,2,1,0,3], .genR 4 (branches [[132],[132],[25],[413,7,5,1,3,0,2,4,6],[415,7,5,1,3,0,2,4,6],[413,104,5,1,3,0,2,4,6],[416,7,5,1,3,0,2,4,6],[14],[640],[2396]])⟩,
  ⟨equations [45,17,25,10,9,2,1,0,3], rayCase [1,1,1,1,2,3,1,1,3,1] [44,6,8,234,2397,118,533,2398,781] []⟩,
  ⟨equations [17,25,10,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,27,28,29,31,40,41,42,43,52,53,54,65,76,87,98,109] [[16],[534],[534],[13],[177],[177],[418,7,5,1,3,0,2,4,6,8],[876],[370],[372],[369],[107],[418,920,5,1,3,0,2,4,6,8]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block420 : List Node := [
  ⟨equations [5,25,10,9,2,1,0,3], .genR 4 (branches [[103],[103],[75],[40],[891],[204],[11],[12],[23],[371]])⟩,
  ⟨equations [25,10,9,2,1,0,3], collision [1,2,3,4,5,15,16,17,25,27,28,31,38,39,50,51,52,53,63,64,65,75,76,87,98,109] [[36],[9],[9],[419,7,5,1,3,0,2,4,6],[121],[121],[50],[15],[15],[535],[31],[42],[42],[39],[298],[99],[420,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [30,10,9,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,20,27,28,38,39,42,50,51,52,53,63,64,75,76,87,98,109] [[9],[9],[33],[33],[15],[33],[37],[389],[116],[46],[46],[31],[31],[40],[298],[37],[229],[229],[184],[99],[283]]⟩,
  ⟨equations [10,9,2,1,0,3], .genL 6 (branches [[59],[59],[13],[412,7,5,1,3,0,2,4],[13],[13],[417,7,5,1,3,0,2,4],[412,90,5,1,3,0,2,4],[421,7,5,1,3,0,2,4],[422,7,5,1,3,0,2,4]])⟩,
  ⟨equations [9,2,1,0,3], .genR 5 (branches [[373,7,5,1,3,0,2],[386,7,5,1,3,0,2],[404,7,5,1,3,0,2],[423,7,5,1,3,0,2],[14],[12]])⟩,
  ⟨equations [47,17,14,13,2,1,0,3], .genR 4 (branches [[2399],[528],[528],[2400],[12],[12],[2401],[536],[2402],[2403]])⟩,
  ⟨equations [15,17,14,13,2,1,0,3], .genL 6 (branches [[2404],[109],[921],[2405],[464],[16],[2406],[16],[205],[2407]])⟩,
  ⟨equations [27,18,17,14,13,2,1,0,3], .genR 4 (branches [[2408],[2409],[2410],[2411],[10],[2412],[2413],[2414],[2415],[2416]])⟩,
  ⟨equations [23,18,17,14,13,2,1,0,3], rayCase [1,1,1,1,3,3,1,1,1,1] [650,6,8,2417,838,113,228,338,368] []⟩,
  ⟨equations [15,18,17,14,13,2,1,0,3], .genL 6 (branches [[2418],[2419],[2420],[2421],[2422],[2423],[2424],[17],[2425],[2426]])⟩,
  ⟨equations [18,17,14,13,2,1,0,3], collision [1,2,3,4,5,15,16,26,27,28,38,39,40,50,51,52,53,54,64,65,74,75,76,87,98,109] [[921],[16],[235],[427,7,5,1,3,0,2,4,6,8],[428,7,5,1,3,0,2,4,6,8],[374],[429,7,5,1,3,0,2,4,6,8],[12],[922],[374],[12],[922]]⟩,
  ⟨equations [17,14,13,2,1,0,3], collision [1,2,3,4,5,15,16,26,27,38,39,49,50,51,52,53,54,64,65,74,75,76,85,87,98,109] [[2427],[9],[67],[425,7,5,1,3,0,2,4,6],[51],[127],[426,7,5,1,3,0,2,4,6],[14],[14],[97],[51],[127],[14],[14],[97],[430,7,5,1,3,0,2,4,6],[16]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block432 : List Node := [
  ⟨equations [15,14,13,2,1,0,3], .genL 6 (branches [[86],[86],[9],[2428],[115],[9],[43],[9],[43],[2429]])⟩,
  ⟨equations [47,18,14,13,2,1,0,3], .genR 4 (branches [[2430],[2431],[2432],[2433],[12],[12],[2434],[536],[23],[2435]])⟩,
  ⟨equations [15,18,14,13,2,1,0,3], .genL 6 (branches [[923],[923],[2436],[2437],[464],[16],[924],[16],[924],[2438]])⟩,
  ⟨equations [18,14,13,2,1,0,3], collision [1,2,3,14,15,16,25,26,27,37,38,39,49,50,51,52,53,54,64,65,74,75,76,87,98,109] [[430,5,7,1,3,0,2,4,6],[115],[67],[9],[9],[433,7,5,1,3,0,2,4,6],[51],[434,7,5,1,3,0,2,4,6],[14],[925],[51],[14],[925]]⟩,
  ⟨equations [14,13,2,1,0,3], collision [1,2,3,14,15,16,25,26,27,37,38,49,50,51,52,53,54,64,65,74,75,76,85,87,98,109] [[431,7,5,1,3,0,2,4],[223],[2439],[13],[13],[38],[926],[432,7,5,1,3,0,2,4],[11],[11],[26],[38],[926],[11],[11],[26],[435,7,5,1,3,0,2,4],[9]]⟩,
  ⟨equations [29,12,8,13,2,1,0,3], .genL 7 (branches [[2440],[2441],[13],[13],[170],[2442],[276],[2443],[170],[16],[26],[26],[26],[377],[2444]])⟩,
  ⟨equations [12,8,13,2,1,0,3], .genR 4 (branches [[437,7,5,1,3,0,2,4,6],[2445],[66],[66],[2446],[14],[14],[14],[10],[23]])⟩,
  ⟨equations [48,17,20,8,13,2,1,0,3], rayCase [1,1,1,1,3,2,1,1,1,1] [44,6,8,188,295,2447,2448,61,2449] []⟩,
  ⟨equations [17,20,8,13,2,1,0,3], collision [1,2,3,4,5,6,7,8,15,16,19,26,30,31,41,43,52,54,63,64,65,75,76,87,98,109] [[299],[16],[299],[13],[13],[299],[13],[13],[2450],[154],[154],[235],[2451],[439,7,5,1,3,0,2,4,6,8],[927],[927],[176],[203],[203],[2452],[72],[72],[12],[12]]⟩,
  ⟨equations [20,8,13,2,1,0,3], collision [1,2,3,4,15,16,25,26,27,37,38,39,49,50,51,52,53,62,63,64,65,75,76,87,98,109] [[36],[440,7,5,1,3,0,2,4,6],[115],[67],[9],[9],[78],[296],[296],[66],[14]]⟩,
  ⟨equations [25,8,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,26,27,28,31,38,39,42,50,51,53,54,64,65,75,76,87,98,109] [[9],[9],[67],[50],[50],[15],[15],[535],[31],[42],[42],[42],[42],[66],[14],[14]]⟩,
  ⟨equations [30,8,13,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,20,26,27,28,31,38,39,42,50,51,53,54,65,76,87,98,109] [[9],[9],[114],[114],[9],[33],[15],[67],[67],[33],[37],[928],[389],[116],[46],[46],[31],[31],[37],[373],[46],[31],[31],[53],[53]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block444 : List Node := [
  ⟨equations [8,13,2,1,0,3], .genL 6 (branches [[59],[59],[13],[438,7,5,1,3,0,2,4],[223],[13],[441,7,5,1,3,0,2,4],[13],[442,7,5,1,3,0,2,4],[443,7,5,1,3,0,2,4]])⟩,
  ⟨equations [26,17,12,5,13,2,1,0,3], rayCase [1,1,1,1,3,1,1,1,1,1] [44,6,8,188,1,21,19,2453,20] []⟩,
  ⟨equations [19,17,12,5,13,2,1,0,3], rayCase [1,1,1,1,3,1,1,1,2,1] [44,6,8,188,1,21,19,2454,20] []⟩,
  ⟨equations [28,17,12,5,13,2,1,0,3], rayCase [1,1,1,1,3,1,1,1,3,1] [44,6,8,188,1,21,19,2455,20] []⟩,
  ⟨equations [42,17,12,5,13,2,1,0,3], rayCase [1,1,1,1,3,1,1,1,4,1] [44,6,8,188,1,21,19,757,20] []⟩,
  ⟨equations [17,12,5,13,2,1,0,3], .genR 4 (branches [[2456],[445,7,5,1,3,0,2,4,6,8],[446,7,5,1,3,0,2,4,6,8],[2457],[446,130,5,1,3,0,2,4,6,8],[447,7,5,1,3,0,2,4,6,8],[12],[448,7,5,1,3,0,2,4,6,8],[759],[2458]])⟩,
  ⟨equations [29,18,12,5,13,2,1,0,3], rayCase [1,2,1,1,4,1,1,1,1,1] [2459,6,8,2460,1,21,19,206,20] []⟩,
  ⟨equations [18,12,5,13,2,1,0,3], .genR 4 (branches [[450,7,5,1,3,0,2,4,6,8],[445,7,2461,1,3,0,2,4,6,8],[2462],[72],[2463],[2464],[12],[151],[23],[929]])⟩,
  ⟨equations [12,5,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,19,25,26,29,30,41,52,61,62,63,74,75,85,86,87,98,109] [[36],[9],[115],[9],[449,7,5,1,3,0,2,4,6],[115],[67],[222],[286],[383],[2465],[2466],[2467],[2468],[449,453,5,1,3,0,2,4,6],[930],[2469],[65],[2470],[48],[930],[48],[2471],[296],[451,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [20,5,13,2,1,0,3], collision [1,2,3,4,5,15,16,26,27,29,38,39,40,41,43,49,51,52,53,54,64,65,76,87,98,109] [[9],[9],[67],[913],[446],[2472],[78],[78],[499],[42],[914],[111],[111],[111],[426],[66]]⟩,
  ⟨equations [25,5,13,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,26,27,28,29,30,39,40,41,51,53,54,65,76,87,98,109] [[9],[9],[2473],[15],[15],[15],[67],[50],[50],[931],[50],[184],[40],[40],[2474],[31],[42],[42]]⟩,
  ⟨equations [30,5,13,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,18,19,26,27,28,29,30,38,39,40,50,51,65,76,87,98,109] [[9],[9],[114],[114],[9],[33],[15],[67],[67],[33],[37],[931],[33],[293],[37],[183],[40],[2475],[915],[116],[116],[521],[46],[46],[31],[31],[37],[2476],[183],[40],[492],[493],[46],[798],[31],[99]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block456 : List Node := [
  ⟨equations [5,13,2,1,0,3], .genL 6 (branches [[59],[59],[13],[452,7,5,1,3,0,2,4],[223],[13],[453,7,5,1,3,0,2,4],[13],[454,7,5,1,3,0,2,4],[455,7,5,1,3,0,2,4]])⟩,
  ⟨equations [122,17,12,10,13,2,1,0,3], rayCase [1,1,1,1,3,1,2,2,1,2] [44,6,8,188,1,526,932,21,2477] []⟩,
  ⟨equations [17,12,10,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,18,26,28,29,39,40,41,51,52,53,63,64,65,75,76,87,98,109] [[933],[16],[235],[276],[276],[445,2478,5,1,820,0,2,4,6,8],[457,7,5,1,3,0,2,4,6,8],[445,2479,5,1,841,0,2,4,6,8],[445,2480,5,1,842,0,2,4,6,8],[2481],[445,2482,5,1,7,0,2,4,6,8]]⟩,
  ⟨equations [12,10,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,25,26,27,28,39,40,50,51,52,53,63,64,65,75,76,87,98,109] [[36],[9],[115],[9],[458,7,5,1,3,0,2,4,6],[115],[67],[222],[286],[458,231,5,1,3,0,2,4,6],[451,685,5,327,3,0,2,4,6],[298],[451,271,5,7,3,0,2,4,6]]⟩,
  ⟨equations [23,17,20,10,13,2,1,0,3], rayCase [1,1,1,1,3,2,1,1,2,1] [44,6,8,188,295,113,228,531,368] []⟩,
  ⟨equations [5,17,20,10,13,2,1,0,3], .genR 4 (branches [[2483],[2484],[215],[93],[2485],[934],[11],[10],[2486],[2487]])⟩,
  ⟨equations [17,20,10,13,2,1,0,3], collision [1,2,3,4,5,15,16,26,27,28,38,39,40,42,50,51,52,53,63,64,65,75,76,87,98,109] [[299],[16],[235],[2488],[460,7,5,1,3,0,2,4,6,8],[174],[174],[372],[279],[158],[461,7,5,1,3,0,2,4,6,8]]⟩,
  ⟨equations [5,20,10,13,2,1,0,3], .genR 4 (branches [[2489],[2490],[2491],[112],[2492],[2493],[11],[12],[23],[371]])⟩,
  ⟨equations [20,10,13,2,1,0,3], collision [1,2,3,4,15,16,25,26,27,37,38,39,42,49,50,51,52,53,63,64,65,75,76,87,98,109] [[36],[462,7,5,1,3,0,2,4,6],[115],[67],[9],[9],[78],[438],[42],[42],[39],[791],[298],[463,7,5,1,3,0,2,4,6]]⟩,
  ⟨equations [5,17,25,10,13,2,1,0,3], .genR 3 (branches [[2494],[2495],[2496],[2497],[2498],[2499],[2500],[2501],[93],[2502],[934],[2503],[2504],[2505],[2506]])⟩,
  ⟨equations [17,25,10,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,26,27,28,31,38,39,42,50,51,52,53,64,65,75,76,87,98,109] [[933],[16],[235],[2507],[177],[13],[458],[2508],[236],[174],[174],[372],[77],[77],[369],[465,7,5,1,3,0,2,4,6,8]]⟩,
  ⟨equations [25,10,13,2,1,0,3], collision [1,2,3,4,5,15,16,17,25,26,27,28,29,31,38,40,41,42,52,53,54,65,76,87,98,109] [[36],[9],[115],[9],[466,7,5,1,3,0,2,4,6],[115],[67],[33],[50],[50],[15],[15],[15],[535],[31],[40],[39],[39]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block468 : List Node := [
  ⟨equations [30,10,13,2,1,0,3], collision [1,2,3,4,5,6,15,16,17,20,26,27,28,29,38,40,42,43,51,52,54,65,76,87,98,109] [[9],[9],[114],[114],[9],[33],[15],[67],[67],[33],[37],[928],[389],[116],[116],[46],[46],[31],[40],[37],[37],[53],[99],[132],[25]]⟩,
  ⟨equations [10,13,2,1,0,3], .genL 6 (branches [[59],[59],[13],[459,7,5,1,3,0,2,4],[223],[13],[464,7,5,1,3,0,2,4],[13],[467,7,5,1,3,0,2,4],[468,7,5,1,3,0,2,4]])⟩,
  ⟨equations [13,2,1,0,3], .genR 5 (branches [[436,7,5,1,3,0,2],[444,7,5,1,3,0,2],[456,7,5,1,3,0,2],[469,7,5,1,3,0,2],[14],[12]])⟩,
  ⟨equations [2,1,0,3], .genL 5 (branches [[16],[16],[269,7,5,1,3,0],[365,7,5,1,3,0],[424,7,5,1,3,0],[470,7,5,1,3,0]])⟩,
  ⟨equations [1,0,3], .genR 6 (branches [[136,7,5,1,3],[471,7,5,1,3],[11]])⟩,
  ⟨equations [0,3], .genR 7 (branches [[472,7,5,1]])⟩,
  ⟨equations [3], .genL 3 (branches [[473,7,5]])⟩
]

private noncomputable def nodes : List Node :=
  block0 ++ block12 ++ block24 ++ block36 ++ block48 ++ block60 ++ block72 ++ block84 ++ block96 ++ block108 ++ block120 ++ block132 ++ block144 ++ block156 ++ block168 ++ block180 ++ block192 ++ block204 ++ block216 ++ block228 ++ block240 ++ block252 ++ block264 ++ block276 ++ block288 ++ block300 ++ block312 ++ block324 ++ block336 ++ block348 ++ block360 ++ block372 ++ block384 ++ block396 ++ block408 ++ block420 ++ block432 ++ block444 ++ block456 ++ block468

set_option maxRecDepth 10000 in
private lemma nodesLen : nodes.length = 475 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked0 : checkRange 10 17 26 true [] nodes 0 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked18 : checkRange 10 17 26 true [] nodes 18 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked36 : checkRange 10 17 26 true [] nodes 36 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked54 : checkRange 10 17 26 true [] nodes 54 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked72 : checkRange 10 17 26 true [] nodes 72 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked90 : checkRange 10 17 26 true [] nodes 90 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked108 : checkRange 10 17 26 true [] nodes 108 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked126 : checkRange 10 17 26 true [] nodes 126 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked144 : checkRange 10 17 26 true [] nodes 144 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked162 : checkRange 10 17 26 true [] nodes 162 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked180 : checkRange 10 17 26 true [] nodes 180 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked198 : checkRange 10 17 26 true [] nodes 198 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked216 : checkRange 10 17 26 true [] nodes 216 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked234 : checkRange 10 17 26 true [] nodes 234 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked252 : checkRange 10 17 26 true [] nodes 252 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked270 : checkRange 10 17 26 true [] nodes 270 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked288 : checkRange 10 17 26 true [] nodes 288 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked306 : checkRange 10 17 26 true [] nodes 306 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked324 : checkRange 10 17 26 true [] nodes 324 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked342 : checkRange 10 17 26 true [] nodes 342 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked360 : checkRange 10 17 26 true [] nodes 360 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked378 : checkRange 10 17 26 true [] nodes 378 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked396 : checkRange 10 17 26 true [] nodes 396 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked414 : checkRange 10 17 26 true [] nodes 414 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked432 : checkRange 10 17 26 true [] nodes 432 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked450 : checkRange 10 17 26 true [] nodes 450 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked468 : checkRange 10 17 26 true [] nodes 468 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma allChecked : ∀ i < nodes.length, checkNode 10 17 26 true [] nodes i = true := by
  intro i hi
  rw [nodesLen] at hi
  by_cases h0 : i < 18
  · exact checkRange_sound 10 17 26 true [] nodes 0 18 checked0 i (by omega) h0
  by_cases h18 : i < 36
  · exact checkRange_sound 10 17 26 true [] nodes 18 18 checked18 i (by omega) h18
  by_cases h36 : i < 54
  · exact checkRange_sound 10 17 26 true [] nodes 36 18 checked36 i (by omega) h36
  by_cases h54 : i < 72
  · exact checkRange_sound 10 17 26 true [] nodes 54 18 checked54 i (by omega) h54
  by_cases h72 : i < 90
  · exact checkRange_sound 10 17 26 true [] nodes 72 18 checked72 i (by omega) h72
  by_cases h90 : i < 108
  · exact checkRange_sound 10 17 26 true [] nodes 90 18 checked90 i (by omega) h90
  by_cases h108 : i < 126
  · exact checkRange_sound 10 17 26 true [] nodes 108 18 checked108 i (by omega) h108
  by_cases h126 : i < 144
  · exact checkRange_sound 10 17 26 true [] nodes 126 18 checked126 i (by omega) h126
  by_cases h144 : i < 162
  · exact checkRange_sound 10 17 26 true [] nodes 144 18 checked144 i (by omega) h144
  by_cases h162 : i < 180
  · exact checkRange_sound 10 17 26 true [] nodes 162 18 checked162 i (by omega) h162
  by_cases h180 : i < 198
  · exact checkRange_sound 10 17 26 true [] nodes 180 18 checked180 i (by omega) h180
  by_cases h198 : i < 216
  · exact checkRange_sound 10 17 26 true [] nodes 198 18 checked198 i (by omega) h198
  by_cases h216 : i < 234
  · exact checkRange_sound 10 17 26 true [] nodes 216 18 checked216 i (by omega) h216
  by_cases h234 : i < 252
  · exact checkRange_sound 10 17 26 true [] nodes 234 18 checked234 i (by omega) h234
  by_cases h252 : i < 270
  · exact checkRange_sound 10 17 26 true [] nodes 252 18 checked252 i (by omega) h252
  by_cases h270 : i < 288
  · exact checkRange_sound 10 17 26 true [] nodes 270 18 checked270 i (by omega) h270
  by_cases h288 : i < 306
  · exact checkRange_sound 10 17 26 true [] nodes 288 18 checked288 i (by omega) h288
  by_cases h306 : i < 324
  · exact checkRange_sound 10 17 26 true [] nodes 306 18 checked306 i (by omega) h306
  by_cases h324 : i < 342
  · exact checkRange_sound 10 17 26 true [] nodes 324 18 checked324 i (by omega) h324
  by_cases h342 : i < 360
  · exact checkRange_sound 10 17 26 true [] nodes 342 18 checked342 i (by omega) h342
  by_cases h360 : i < 378
  · exact checkRange_sound 10 17 26 true [] nodes 360 18 checked360 i (by omega) h360
  by_cases h378 : i < 396
  · exact checkRange_sound 10 17 26 true [] nodes 378 18 checked378 i (by omega) h378
  by_cases h396 : i < 414
  · exact checkRange_sound 10 17 26 true [] nodes 396 18 checked396 i (by omega) h396
  by_cases h414 : i < 432
  · exact checkRange_sound 10 17 26 true [] nodes 414 18 checked414 i (by omega) h414
  by_cases h432 : i < 450
  · exact checkRange_sound 10 17 26 true [] nodes 432 18 checked432 i (by omega) h432
  by_cases h450 : i < 468
  · exact checkRange_sound 10 17 26 true [] nodes 450 18 checked450 i (by omega) h450
  exact checkRange_sound 10 17 26 true [] nodes 468 7 checked468 i (by omega) hi

set_option maxRecDepth 10000 in
theorem solvedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1.H3 := by
  intro a hs hz hg hl hgl hgr hr
  by_contra hlt
  have hb : (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card < 26 :=
    Nat.lt_of_not_ge hlt
  have hre : (nodes[474]?.map Node.eqs) = some [quadRow 10 0 4 1 3] := by decide +kernel
  obtain ⟨nd, hget, heqs⟩ : ∃ nd, nodes[474]? = some nd ∧ nd.eqs = [quadRow 10 0 4 1 3] := by
    cases h : nodes[474]? with
    | none => simp [h] at hre
    | some nd => exact ⟨nd, rfl, by simpa [h] using hre⟩
  have hv : Valid 10 17 26 true a :=
    ⟨hs,hz,hg,by simpa [Fin.last] using hl,hb,fun _ => ⟨hgl,fun i hi => by
      simpa [Fin.last] using hgr i hi⟩⟩
  have hres := checkDAG_sound nodes allChecked 474 (by rw [nodesLen]; omega) nd hget a hv (by
    rw [heqs]
    intro r h
    obtain rfl := List.mem_singleton.mp h
    rw [dot_quadRow a hz 0 4 1 3 (by decide) (by decide) (by decide) (by decide)]
    change (a 0 : ℤ) + a 4 - a 1 - a 3 = 0
    omega)
  exact absurd hres.1 (by decide)

end PairA
namespace PairB

open SmallB.OMA.P_arxiv_2608_04760_R2_H2_R1_H2_R1_H2 ElevenData

set_option maxHeartbeats 3000000 in
private noncomputable def block0 : List Node := [
  ⟨equations [0,1,6,7,4,5,16,41,23], rayCase [1,1,1,2,1,1,2,1,1,1] [55,7,27,0,157,537,106,2509,189] []⟩,
  ⟨equations [0,1,6,7,4,5,16,41,70], rayCase [1,1,1,2,1,1,3,1,2,1] [55,7,27,0,157,2510,106,300,189] []⟩,
  ⟨equations [0,1,6,7,4,5,16,41], collision [1,2,3,14,15,4,16,27,38,39,40,41,49,50,51,53,52,64,63,74,75,76,86,87,98,109] [[47],[161],[2511],[0,5,1,3,0,2,4,6,8,7],[2512],[2513],[391],[0,5,1,3,0,2,4,6,8,2514],[1,5,1,3,0,2,4,6,8,7],[0,5,1,3,0,2,4,6,8,2515],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,16,37], collision [3,14,15,17,4,16,28,30,27,38,39,40,43,49,50,52,51,62,63,74,75,76,86,87,98,109] [[2516],[935],[2517],[9],[935],[2518],[392],[109],[393],[936],[2519],[937],[2520],[394],[2521],[161],[2522],[2523],[2524],[2525],[2526],[2527],[2528],[2529],[938],[190],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,16,40,44], rayCase [1,1,1,2,1,2,3,2,1,2] [55,7,27,0,2530,2531,939,395,2532] []⟩,
  ⟨equations [0,1,6,7,4,5,16,40], collision [1,2,3,14,15,18,4,16,27,38,39,29,51,20,53,54,40,42,64,43,65,76,86,87,98,109] [[2533],[2534],[162],[9],[109],[109],[2535],[2536],[2537],[2538],[393],[2539],[1,5,1,3,0,2,4,6,106,2540],[2541],[2542],[2543],[4,5,1,3,0,2,4,6,8,2544],[940],[938],[2545],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,16,23], collision [1,2,13,14,15,25,26,29,27,38,39,40,51,52,53,54,61,62,64,63,75,76,86,87,98,109] [[2546],[301],[100],[108],[30],[396],[941],[0,5,1,3,0,2,4,6,397,8],[2547],[538],[0,5,1,3,0,2,4,6,539,8],[2548],[942],[0,5,1,3,0,2,4,6,106,8],[2549],[24],[2550],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,16,22,45], rayCase [2,2,2,4,2,1,2,1,1,1] [540,291,541,129,2551,2552,2553,2554,2555] [1,2,13,14,25,15,6,26,17,37,28,38,39,30,40,49,50,43,61,52,62,73,74,75,85,86]⟩,
  ⟨equations [0,1,6,7,4,5,16,22,51], rayCase [1,1,1,2,1,2,4,2,2,2] [55,7,27,0,943,2556,2557,537,2558] [1,2,13,14,25,15,26,37,38,28,49,7,50,61,40,30,51,62,52,73,53,74,54,75,85,86]⟩,
  ⟨equations [0,1,6,7,4,5,16,22], collision [1,2,6,3,14,5,17,18,4,16,28,29,30,40,41,52,53,54,42,64,65,76,86,87,98,109] [[17],[0,5,1,3,0,2,4,6,231,2559],[17],[7,5,1,3,0,2,4,6,8,7],[9],[0,5,1,3,0,2,4,6,2560,2561],[0,5,1,3,0,2,4,6,106,2562],[24],[8,5,1,3,0,2,4,6,8,7],[24],[232]]⟩,
  ⟨equations [0,1,6,7,4,5,16], collision [1,2,3,14,15,17,4,16,28,29,27,39,40,50,51,52,62,64,63,74,75,76,86,87,98,109] [[2,5,1,3,0,2,4,6,76],[47],[3,5,1,3,0,2,4,6,7],[5,5,1,3,0,2,4,6,7],[6,5,1,3,0,2,4,6,7],[2,5,1,3,0,2,4,6,397],[9,5,1,3,0,2,4,6,7],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,27,44,71], rayCase [1,2,1,3,1,1,2,1,1,1] [2563,7,2564,0,125,2565,302,2566,186] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block12 : List Node := [
  ⟨equations [0,1,6,7,4,5,27,44], collision [1,2,3,14,15,16,4,26,29,27,28,39,40,41,50,51,61,52,63,64,75,76,86,87,98,109] [[0,5,1,3,0,2,4,7,61,2567],[9],[303],[2568],[944],[0,5,1,3,0,2,4,2569,2570,7],[945],[11,5,1,3,0,2,4,6,8,7],[68],[0,5,1,3,0,2,4,2571,2572,2573],[303],[2574],[2575]]⟩,
  ⟨equations [0,1,6,7,4,5,27,70], collision [1,2,3,14,15,16,4,26,29,31,27,28,39,40,41,51,52,64,63,53,75,76,86,87,98,109] [[1,5,1,3,0,2,4,7,61,8],[9],[2576],[2577],[2578],[304],[1,5,1,3,0,2,4,2579,2580,8],[946],[2581],[68],[304],[2582]]⟩,
  ⟨equations [0,1,6,7,4,5,27], collision [1,2,3,14,15,16,4,26,29,27,28,39,40,41,51,53,52,64,63,74,75,76,86,87,98,109] [[2,5,1,3,0,2,4,7,61],[9],[542],[68],[12,5,1,3,0,2,4,6,45],[13,5,1,3,0,2,4,6,7],[12,5,1,3,0,2,4,6,543],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,23,53], collision [1,2,3,14,15,19,4,26,31,27,28,18,29,30,42,41,52,64,63,74,75,76,86,87,98,109] [[2583],[2584],[162],[0,5,1,3,0,2,4,947,398,6],[9],[0,5,1,3,0,2,4,948,2585,6],[2586],[2587],[2588],[544],[544],[79],[80],[949],[2589],[0,5,1,3,0,2,4,2590,948,6],[545]]⟩,
  ⟨equations [0,1,6,7,4,5,23,44], collision [1,2,3,14,15,4,26,27,38,39,41,49,50,51,52,61,62,64,63,74,75,76,86,87,98,109] [[9],[2591],[546],[86],[80],[0,5,1,3,0,2,4,950,547,6],[2592],[79],[2593],[0,5,1,3,0,2,4,2594,547,6],[0,5,1,3,0,2,4,2595,547,6],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,23], collision [1,2,3,14,15,16,4,29,27,38,39,41,40,51,52,53,54,62,64,63,65,76,86,87,98,109] [[9],[32],[32],[80],[80],[15,5,1,3,0,2,4,6,7],[91],[16,5,1,3,0,2,4,6,45],[91],[15,5,1,3,0,2,4,6,324],[146],[24],[24],[10]]⟩,
  ⟨equations [0,1,6,7,4,5,22,23], collision [1,2,3,14,15,16,4,27,38,39,41,49,40,51,52,53,54,62,63,64,65,76,86,87,98,109] [[9],[2596],[392],[2597],[951],[109],[0,5,1,3,0,2,4,2598,2599,8],[134],[0,5,1,3,0,2,4,2600,539,8],[134],[237],[0,5,1,3,0,2,4,2601,2602,8],[24],[24],[952]]⟩,
  ⟨equations [0,1,6,7,4,5,22,34], collision [2,6,3,14,15,16,4,28,30,27,38,39,40,41,42,52,51,53,63,64,75,76,86,87,98,109] [[953],[954],[955],[956],[957],[9],[958],[2603],[2604],[2605],[2606],[2607],[959],[2608],[2609],[2610],[238]]⟩,
  ⟨equations [0,1,6,7,4,5,22], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,54,63,64,65,76,86,87,98,109] [[9,5,1,3,0,2,4,7,6],[9],[12,5,1,3,0,2,4,7,543],[18,5,1,3,0,2,4,6,7],[12,5,1,3,0,2,4,147,45],[19,5,1,3,0,2,4,6,45],[12,5,1,3,0,2,4,548,357],[163],[163],[163]]⟩,
  ⟨equations [0,1,6,7,4,5], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,62,64,63,74,75,76,86,87,98,109] [[10,5,1,3,0,2,4,7],[9],[14,5,1,3,0,2,4,7],[17,5,1,3,0,2,4,7],[14,5,1,3,0,2,4,398],[20,5,1,3,0,2,4,7],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,16,41], collision [3,14,15,19,4,16,30,17,18,29,41,43,40,42,52,51,53,54,64,65,75,76,86,87,98,109] [[2611],[2612],[2613],[2614],[2615],[2616],[2617],[2618],[2619],[960],[2620],[2621],[2622],[960],[549],[2623],[2624],[2625],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,16,35], collision [14,15,17,18,4,16,28,29,30,27,38,39,40,41,52,54,62,63,64,65,75,76,86,87,98,109] [[961],[236],[875],[2626],[160],[160],[239],[2627],[2628],[962],[2629],[399],[301],[108],[30],[396],[2630],[963],[550],[2631],[2632],[24],[10],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block24 : List Node := [
  ⟨equations [0,1,6,7,4,8,16,21,34], rayCase [1,1,1,2,1,2,2,1,1,1] [55,7,27,0,2633,2634,2635,964,395] []⟩,
  ⟨equations [0,1,6,7,4,8,16,21], collision [1,2,3,14,15,4,16,28,29,27,38,39,40,41,42,52,54,53,64,65,75,76,86,87,98,109] [[47],[551],[965],[965],[966],[24,5,1,3,0,2,4,6,8,45],[400],[2636],[400],[232],[232]]⟩,
  ⟨equations [0,1,6,7,4,8,16], collision [1,2,3,14,15,17,4,16,28,29,27,39,40,41,51,52,53,63,64,65,75,76,86,87,98,109] [[22,5,1,3,0,2,4,6,76],[47],[22,5,1,3,0,2,4,6,240],[23,5,1,3,0,2,4,6,7],[25,5,1,3,0,2,4,6,7],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,27], collision [2,8,3,14,5,6,7,18,4,30,29,40,41,42,52,51,53,63,64,65,75,76,86,87,98,109] [[2637],[967],[967],[2638],[2639],[2640],[17],[2641],[9],[241],[2642],[68],[552],[68],[2643],[968],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,23,34], collision [1,2,3,14,15,4,26,28,29,27,17,39,40,51,53,41,52,63,64,65,75,76,86,87,98,109] [[2644],[2645],[305],[305],[24,5,1,3,0,2,4,2646,7,8],[80],[24],[2647],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,23], collision [1,2,3,14,15,4,26,28,29,27,17,41,39,40,51,54,62,63,64,65,75,76,86,87,98,109] [[9],[32],[305],[306],[80],[80],[91],[146],[28,5,1,3,0,2,4,6,45],[24],[242],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,4,8,21,34], collision [1,2,3,14,15,4,26,28,29,27,38,39,40,50,51,61,62,63,64,74,75,76,86,87,98,109] [[9],[2648],[135],[2649],[2650],[2651],[24,5,1,3,0,2,4,2652,6,8],[2653],[307],[2654],[163]]⟩,
  ⟨equations [0,1,6,7,4,8,21], collision [1,2,3,14,15,4,26,28,29,27,38,39,40,41,42,52,54,53,64,65,75,76,86,87,98,109] [[9],[148],[135],[135],[136],[30,5,1,3,0,2,4,6,45],[137],[163],[137],[10],[163]]⟩,
  ⟨equations [0,1,6,7,4,8], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,63,64,65,75,76,86,87,98,109] [[26,5,1,3,0,2,4,7],[9],[27,5,1,3,0,2,4,7],[29,5,1,3,0,2,4,7],[31,5,1,3,0,2,4,7],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,4,14,27], collision [5,6,17,18,4,29,31,30,40,41,42,43,51,53,52,54,63,64,65,74,75,76,86,87,98,109] [[241],[241],[969],[2655],[2656],[2657],[241],[969],[970],[68],[971],[553],[972],[552],[2658],[971],[553],[553],[554],[972],[555],[308],[554],[973],[973],[22],[554],[555],[54],[22],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,4,14,23], collision [2,3,14,15,17,4,26,29,27,38,39,41,49,40,51,62,63,64,65,74,75,76,86,87,98,109] [[2659],[974],[975],[2660],[9],[32],[32],[2661],[976],[546],[80],[80],[895],[22],[22],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,4,14,21], collision [1,2,3,14,15,4,26,28,29,27,38,39,40,41,42,52,53,64,65,74,75,76,86,87,98,109] [[9],[164],[243],[63],[136],[36],[22],[54],[22],[22],[149],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block36 : List Node := [
  ⟨equations [0,1,6,7,4,14], collision [1,2,3,14,15,4,26,28,27,38,39,40,50,51,52,53,63,64,65,74,75,76,86,87,98,109] [[9],[33,5,1,3,0,2,4,7],[34,5,1,3,0,2,4,7],[35,5,1,3,0,2,4,7],[22],[54],[22],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,4], .genR 5 (branches [[36,5,1,3,0,2,7],[32,5,1,3,0,2,7],[21,5,1,3,0,2,7],[10],[10],[10]])⟩,
  ⟨equations [0,1,6,7,9,5,24,22,64], rayCase [1,1,1,2,2,1,2,1,1,1] [2662,7,2663,2664,2665,2666,2667,2668,2669] []⟩,
  ⟨equations [0,1,6,7,9,5,24,22], collision [1,2,3,14,15,18,4,5,17,28,29,16,40,41,51,52,53,62,63,64,75,76,86,87,98,109] [[309],[47],[47],[64],[191],[191],[310],[38,5,1,3,0,2,4,6,8,7],[2670],[232]]⟩,
  ⟨equations [0,1,6,7,9,5,24], collision [1,2,3,14,15,18,4,5,17,28,29,16,40,41,51,52,62,64,63,74,75,76,86,87,98,109] [[542],[47],[9],[64],[191],[191],[310],[39,5,1,3,0,2,4,6,7],[10]]⟩,
  ⟨equations [0,1,6,7,9,5,23,22], collision [1,2,3,14,15,4,26,27,32,16,38,39,41,49,50,52,51,53,54,64,65,76,86,87,98,109] [[9],[2671],[2672],[556],[2673],[2674],[2675],[38,5,1,3,0,2,4,2676,8,2677],[2678],[2679],[2680],[17],[2681],[2682],[2683],[2684],[2685],[2686],[401],[952]]⟩,
  ⟨equations [0,1,6,7,9,5,23], collision [1,2,3,14,15,4,26,27,29,16,38,39,41,40,52,51,53,64,63,74,75,76,86,87,98,109] [[9],[32],[32],[17],[80],[977],[2687],[41,5,1,3,0,2,4,6,7],[10]]⟩,
  ⟨equations [0,1,6,7,9,5,53], collision [2,3,14,15,18,4,5,27,28,29,30,32,16,17,40,42,39,41,43,54,65,76,86,87,98,109] [[2688],[2689],[63],[9],[9],[17],[63],[34],[2690],[2691],[244],[978],[244],[557],[979],[929],[24],[2692],[10]]⟩,
  ⟨equations [0,1,6,7,9,5,22,37], collision [3,14,15,4,26,27,28,30,16,38,29,40,41,42,51,52,53,62,63,64,75,76,86,87,98,109] [[9],[980],[392],[981],[2693],[982],[17],[2694],[2695],[2696],[558],[2697],[2698],[2699],[2700],[190],[2701],[238]]⟩,
  ⟨equations [0,1,6,7,9,5,22,35], collision [3,14,15,4,5,27,28,29,30,31,32,16,17,39,18,41,40,42,53,64,75,76,86,87,98,109] [[9],[9],[17],[2702],[2703],[100],[2704],[506],[2705],[2706],[2707],[2708],[559],[983],[2709],[557],[2710],[984],[2711],[2712],[402],[238]]⟩,
  ⟨equations [0,1,6,7,9,5,22], collision [1,2,3,14,15,17,4,5,27,28,29,16,39,40,41,51,52,53,63,64,75,76,86,87,98,109] [[39,5,1,3,0,2,4,7,6],[9],[9],[17],[44,5,1,3,0,2,4,6,7],[45,5,1,3,0,2,4,6,7],[45,5,1,3,0,2,4,6,985],[163]]⟩,
  ⟨equations [0,1,6,7,9,5], collision [1,2,3,14,15,17,4,5,27,28,16,39,40,50,51,52,62,64,63,74,75,76,86,87,98,109] [[40,5,1,3,0,2,4,7],[9],[9],[17],[42,5,1,3,0,2,4,7],[43,5,1,3,0,2,4,7],[46,5,1,3,0,2,4,7],[10]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block48 : List Node := [
  ⟨equations [0,1,6,7,9,8,37], collision [3,14,15,17,18,4,5,30,16,29,40,41,42,51,52,53,62,63,64,65,75,76,86,87,98,109] [[9],[9],[17],[80],[403],[2713],[403],[403],[403],[252],[2714],[252],[245],[245],[2715],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,9,8,35], collision [14,15,17,18,4,5,27,28,29,30,32,16,38,39,40,42,41,53,64,65,75,76,86,87,98,109] [[404],[77],[165],[165],[69],[69],[9],[9],[17],[77],[69],[69],[32],[69],[32],[166],[166],[166],[107],[107],[986],[246],[246],[246],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,9,8,21], collision [3,14,15,17,18,4,5,27,28,29,31,16,38,39,40,41,42,53,64,65,75,76,86,87,98,109] [[560],[148],[561],[561],[987],[135],[9],[9],[17],[148],[135],[135],[247],[405],[390],[34],[988],[10],[989]]⟩,
  ⟨equations [0,1,6,7,9,8], collision [1,2,3,14,15,4,26,27,28,29,16,39,40,41,51,52,53,63,64,65,75,76,86,87,98,109] [[9],[48,5,1,3,0,2,4,7],[17],[49,5,1,3,0,2,4,7],[50,5,1,3,0,2,4,7],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,9,14,35], collision [17,18,4,5,27,28,29,30,32,16,38,39,40,42,49,41,53,64,65,74,75,76,86,87,98,109] [[990],[77],[311],[2716],[165],[991],[69],[2717],[992],[311],[991],[69],[311],[2718],[69],[32],[2719],[166],[166],[166],[107],[2720],[107],[986],[246],[993],[246],[246],[546],[2721],[994],[995],[86],[54],[2722],[401],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,9,14,21], collision [14,15,17,18,4,5,27,28,29,31,16,38,39,40,41,42,53,64,65,74,75,76,86,87,98,109] [[996],[243],[996],[561],[247],[135],[9],[47],[17],[243],[243],[135],[997],[63],[34],[34],[248],[36],[562],[22],[22],[22],[149],[989]]⟩,
  ⟨equations [0,1,6,7,9,14], collision [1,2,3,14,15,4,26,27,28,16,39,40,41,51,52,53,63,64,65,74,75,76,86,87,98,109] [[9],[17],[52,5,1,3,0,2,4,7],[53,5,1,3,0,2,4,7],[22],[54],[22],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,9], .genR 5 (branches [[54,5,1,3,0,2,7],[51,5,1,3,0,2,7],[47,5,1,3,0,2,7],[10],[10],[10]])⟩,
  ⟨equations [0,1,6,7,13,5,23], collision [2,3,14,15,16,4,26,27,29,5,38,39,41,40,51,53,61,62,63,74,75,76,86,87,98,109] [[18],[9],[32],[32],[192],[52],[18],[18],[80],[2723],[80],[167],[2724],[563],[998],[2725],[2726],[10]]⟩,
  ⟨equations [0,1,6,7,13,5,53], collision [16,17,18,19,21,4,26,27,29,5,6,39,40,41,42,43,28,30,53,54,65,76,86,87,98,109] [[28],[564],[164],[999],[1000],[63],[406],[2727],[1001],[34],[565],[34],[1002],[312],[2728],[566],[978],[1003],[244],[244],[2729],[566],[1004],[2730],[63],[18],[313],[18],[313],[1005],[557],[565],[34],[2731],[2732],[10]]⟩,
  ⟨equations [0,1,6,7,13,5,22,37], collision [15,16,4,26,27,28,30,5,38,39,40,41,42,51,52,53,61,62,63,64,75,76,86,87,98,109] [[28],[980],[392],[2733],[981],[951],[1006],[982],[18],[18],[2734],[2735],[1006],[2736],[558],[394],[936],[2737],[2738],[193],[2739],[2740],[567],[2741],[2742],[238]]⟩,
  ⟨equations [0,1,6,7,13,5,22,35], collision [16,4,26,27,28,29,31,5,17,40,39,50,51,52,53,54,61,62,63,64,75,76,86,87,98,109] [[18],[402],[568],[2743],[2744],[569],[1007],[1007],[2745],[2746],[2747],[2748],[18],[18],[984],[2749],[2750],[2751],[2752],[570],[1008],[1008],[2753],[2754],[2755],[2756],[571],[572],[572],[238]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block60 : List Node := [
  ⟨equations [0,1,6,7,13,5,22,44], collision [19,20,21,4,26,27,5,6,39,40,41,42,43,28,50,30,29,52,53,54,65,76,86,87,98,109] [[2757],[2758],[1009],[2759],[2760],[2761],[1010],[2762],[2763],[2764],[2765],[573],[2766],[2767],[2768],[2769],[959],[2770],[2771],[2772],[2773],[2774],[2775],[2776],[2777],[2778],[2779],[2780],[545],[2781],[18],[2782],[1011],[2783],[2784],[2785],[2786],[2787],[2788],[2789],[2790],[1009],[2791],[574],[2792],[2793],[2794],[2795],[2796]]⟩,
  ⟨equations [0,1,6,7,13,5,22], collision [1,2,3,14,15,16,4,26,27,28,29,5,39,40,41,51,52,53,63,64,75,76,86,87,98,109] [[18],[9],[58,5,1,3,0,2,4,6,7],[52],[18],[18],[59,5,1,3,0,2,4,6,7],[60,5,1,3,0,2,4,6,45],[163]]⟩,
  ⟨equations [0,1,6,7,13,5], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,50,51,52,62,64,63,74,75,76,86,87,98,109] [[28],[9],[52],[18],[18],[56,5,1,3,0,2,4,7],[57,5,1,3,0,2,4,7],[61,5,1,3,0,2,4,7],[10]]⟩,
  ⟨equations [0,1,6,7,13,8,35], collision [16,17,18,4,26,27,28,29,30,32,5,38,39,40,42,41,53,54,64,65,75,76,86,87,98,109] [[28],[18],[404],[77],[165],[165],[165],[69],[69],[77],[69],[69],[32],[69],[32],[2797],[2798],[2799],[107],[107],[272],[2800],[272],[272],[18],[2801],[572],[10],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,13,8,21], collision [15,16,17,18,20,4,26,27,28,29,5,38,39,40,41,42,52,53,64,65,75,76,86,87,98,109] [[28],[918],[407],[148],[1012],[575],[575],[987],[135],[312],[1013],[1014],[2802],[247],[405],[390],[34],[136],[2803],[2804],[1015],[18],[18],[1016],[2805],[10],[1017]]⟩,
  ⟨equations [0,1,6,7,13,8], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,41,51,52,53,63,64,65,75,76,86,87,98,109] [[28],[9],[52],[18],[18],[63,5,1,3,0,2,4,7],[64,5,1,3,0,2,4,7],[24],[10],[10]]⟩,
  ⟨equations [0,1,6,7,13,14,21], collision [16,17,18,20,4,26,27,28,29,5,38,39,40,41,42,52,53,64,65,74,75,76,86,87,98,109] [[18],[18],[1018],[243],[312],[1018],[575],[247],[135],[1019],[2806],[406],[2807],[997],[63],[34],[34],[136],[81],[243],[2808],[1015],[18],[1020],[2809],[562],[22],[22],[22],[149],[1017]]⟩,
  ⟨equations [0,1,6,7,13,14], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,51,52,53,63,64,65,74,75,76,86,87,98,109] [[28],[9],[52],[18],[18],[66,5,1,3,0,2,4,7],[22],[54],[22],[22],[149],[10]]⟩,
  ⟨equations [0,1,6,7,13], .genR 5 (branches [[67,5,1,3,0,2,7],[65,5,1,3,0,2,7],[62,5,1,3,0,2,7],[10],[10],[10]])⟩,
  ⟨equations [0,1,6,7], .genL 5 (branches [[9],[9],[37,5,1,3,0,7],[9],[55,5,1,3,0,7],[68,5,1,3,0,7]])⟩,
  ⟨equations [0,1,6,2,4,5,16,41,123], rayCase [1,1,1,2,1,1,1,1,1,1] [55,7,27,0,157,249,106,2810,189] []⟩,
  ⟨equations [0,1,6,2,4,5,16,41,124], rayCase [1,1,1,2,1,1,1,1,2,1] [55,7,27,0,157,249,106,2811,189] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block72 : List Node := [
  ⟨equations [0,1,6,2,4,5,16,41,125], rayCase [1,1,1,2,1,1,1,1,3,1] [55,7,27,0,157,249,106,2812,189] []⟩,
  ⟨equations [0,1,6,2,4,5,16,41,126], rayCase [1,1,1,2,1,1,1,1,4,1] [55,7,27,0,157,249,106,2813,189] []⟩,
  ⟨equations [0,1,6,2,4,5,16,41,127], rayCase [1,1,1,2,1,1,1,1,5,1] [55,7,27,0,157,249,106,2814,189] []⟩,
  ⟨equations [0,1,6,2,4,5,16,41], collision [1,2,3,14,15,4,16,17,18,29,42,43,40,41,53,51,52,54,63,74,65,85,76,87,98,109] [[47],[70,5,1,3,0,2,4,6,8,2815],[71,5,1,3,0,2,4,6,8,2816],[72,5,1,3,0,2,4,6,8,45],[73,5,1,3,0,2,4,6,8,7],[74,5,1,3,0,2,4,6,8,7],[2817],[2818],[70,5,1,3,0,2,4,6,8,2819],[71,5,1,3,0,2,4,6,8,324],[72,5,1,3,0,2,4,6,8,324],[73,5,1,3,0,2,4,6,8,28],[391],[70,5,1,3,0,2,4,6,8,1021],[71,5,1,3,0,2,4,6,8,2820],[72,5,1,3,0,2,4,6,8,1021],[2821],[70,5,1,3,0,2,4,6,8,1022],[71,5,1,3,0,2,4,6,8,1022],[59],[70,5,1,3,0,2,4,6,8,2822],[16]]⟩,
  ⟨equations [0,1,6,2,4,5,16,40], collision [3,14,5,17,18,19,21,4,16,27,6,7,42,28,29,30,53,54,40,41,43,65,76,87,98,109] [[17],[2823],[2824],[1023],[2825],[2826],[2827],[2828],[2829],[1024],[2830],[2831],[2832],[1025],[2833],[1026],[9],[2834],[2835],[2836],[2837],[576],[2838],[2839],[576],[1027],[2840]]⟩,
  ⟨equations [0,1,6,2,4,5,16,23,44], rayCase [1,1,1,2,1,2,2,2,1,2] [55,7,27,0,2841,2842,2843,395,2844] []⟩,
  ⟨equations [0,1,6,2,4,5,16,23], collision [1,2,3,14,15,4,16,28,29,27,17,39,40,41,52,53,54,30,62,64,63,65,76,87,98,109] [[239],[301],[314],[1028],[538],[538],[77,5,1,3,0,2,4,6,8,45],[942],[2845],[2846],[2847],[1027],[2848]]⟩,
  ⟨equations [0,1,6,2,4,5,16,22,32], rayCase [1,1,1,2,1,2,2,2,2,2] [55,7,27,0,386,1029,533,529,228] []⟩,
  ⟨equations [0,1,6,2,4,5,16,22,34], rayCase [2,2,2,4,2,1,1,1,1,1] [540,291,541,129,2849,2850,2851,2852,2853] [1,2,13,14,25,15,6,26,17,37,28,38,39,40,41,49,50,51,61,62,73,74,85,86,97,98]⟩,
  ⟨equations [0,1,6,2,4,5,16,22], collision [1,2,6,3,14,5,17,4,16,28,29,27,39,40,41,51,52,53,54,63,64,65,76,87,98,109] [[47],[70,5,1,3,0,2,4,6,231,1030],[79,5,1,3,0,2,4,6,8,76],[17],[70,5,1,3,0,2,4,6,76,1031],[47],[70,5,1,3,0,2,4,6,240,1032],[79,5,1,3,0,2,4,6,8,1033],[70,5,1,3,0,2,4,6,2854,2855],[80,5,1,3,0,2,4,6,8,45],[70,5,1,3,0,2,4,6,106,2856]]⟩,
  ⟨equations [0,1,6,2,4,5,16,39,32], rayCase [1,1,1,2,1,2,2,2,4,2] [55,7,27,0,386,1029,533,2857,228] [1,2,13,14,25,15,26,37,38,28,49,29,50,61,51,62,52,73,42,74,53,85,54,75,86,97]⟩,
  ⟨equations [0,1,6,2,4,5,16,39,40], rayCase [1,1,1,2,1,3,3,3,6,3] [55,7,27,0,2858,2859,2860,2861,2862] [1,2,13,14,25,15,26,37,38,17,49,39,18,50,61,19,51,62,52,73,20,31,74,21,53,85]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block84 : List Node := [
  ⟨equations [0,1,6,2,4,5,16,39], collision [1,2,6,3,14,5,17,4,16,28,29,27,39,40,50,51,52,62,63,74,75,64,76,87,98,109] [[17],[71,5,1,3,0,2,4,6,231,1030],[82,5,1,3,0,2,4,6,8,76],[17],[71,5,1,3,0,2,4,6,76,1031],[9],[71,5,1,3,0,2,4,6,240,1032],[83,5,1,3,0,2,4,6,8,7],[82,5,1,3,0,2,4,6,8,2863],[71,5,1,3,0,2,4,6,397,2864],[109]]⟩,
  ⟨equations [0,1,6,2,4,5,16], collision [1,2,3,14,15,17,4,16,28,29,27,39,40,50,51,52,62,64,63,74,75,85,86,87,98,109] [[75,5,1,3,0,2,4,6,76],[47],[75,5,1,3,0,2,4,6,240],[76,5,1,3,0,2,4,6,7],[78,5,1,3,0,2,4,6,7],[75,5,1,3,0,2,4,6,397],[81,5,1,3,0,2,4,6,7],[84,5,1,3,0,2,4,6,7],[81,5,1,3,0,2,4,6,124]]⟩,
  ⟨equations [0,1,6,2,4,5,27,58,44], rayCase [1,2,1,3,1,1,1,1,1,1] [577,7,578,0,125,233,302,395,186] []⟩,
  ⟨equations [0,1,6,2,4,5,27,58,70], rayCase [1,2,1,3,1,1,1,1,2,1] [577,7,578,0,125,233,302,2865,186] []⟩,
  ⟨equations [0,1,6,2,4,5,27,58,128], rayCase [1,2,1,3,1,1,1,1,3,1] [577,7,578,0,125,233,302,2866,186] []⟩,
  ⟨equations [0,1,6,2,4,5,27,58], collision [1,2,3,14,15,16,4,17,27,28,39,40,41,50,53,51,52,64,63,74,75,85,86,87,98,109] [[9],[2867],[2868],[2869],[68],[86,5,1,3,0,2,4,6,8,45],[87,5,1,3,0,2,4,6,8,7],[88,5,1,3,0,2,4,6,8,7],[86,5,1,3,0,2,4,6,8,543],[87,5,1,3,0,2,4,6,8,1034],[86,5,1,3,0,2,4,6,8,2870]]⟩,
  ⟨equations [0,1,6,2,4,5,27,22,129], rayCase [1,3,1,4,1,1,1,1,1,1] [2871,7,2872,0,125,233,302,1035,186] []⟩,
  ⟨equations [0,1,6,2,4,5,27,22], collision [1,2,3,14,15,16,17,4,26,27,28,39,40,41,42,49,50,51,52,53,54,65,76,87,98,109] [[70,5,1,3,0,2,4,7,61,1036],[86,5,1,3,0,2,4,6,1037,579],[70,5,1,3,0,2,4,147,76,1038],[81],[9],[81],[81],[70,5,1,3,0,2,4,1039,1040,2873],[194],[86,5,1,3,0,2,4,6,7,579],[70,5,1,3,0,2,4,580,581,1041],[68],[90,5,1,3,0,2,4,6,8,7],[86,5,1,3,0,2,4,6,947,579],[70,5,1,3,0,2,4,2874,2875,1034],[2876]]⟩,
  ⟨equations [0,1,6,2,4,5,27,39], collision [1,2,3,14,15,16,17,4,26,31,27,28,29,30,41,50,51,52,63,53,65,64,76,87,98,109] [[71,5,1,3,0,2,4,7,61,1036],[87,5,1,3,0,2,4,6,1037,1042],[71,5,1,3,0,2,4,147,76,1038],[9],[309],[87,5,1,3,0,2,4,6,2877,1042],[71,5,1,3,0,2,4,2878,2879,920],[2880],[2881],[315],[2882],[241],[71,5,1,3,0,2,4,580,581,1041],[68],[2883]]⟩,
  ⟨equations [0,1,6,2,4,5,27], collision [1,2,3,14,15,16,4,26,27,38,39,40,41,49,50,51,52,64,63,74,75,85,86,87,98,109] [[75,5,1,3,0,2,4,7,61],[9],[81],[75,5,1,3,0,2,4,1039,1040],[194],[89,5,1,3,0,2,4,6,7],[75,5,1,3,0,2,4,580,581],[68],[91,5,1,3,0,2,4,6,7],[92,5,1,3,0,2,4,6,7],[91,5,1,3,0,2,4,6,124]]⟩,
  ⟨equations [0,1,6,2,4,5,23,44], collision [1,2,13,14,15,25,26,28,29,27,38,39,40,51,52,61,62,64,63,74,75,85,86,97,98,109] [[2884],[250],[2885],[32],[167],[36],[79],[79],[91],[1043],[2886],[582]]⟩,
  ⟨equations [0,1,6,2,4,5,23], collision [1,2,3,14,15,4,26,28,29,27,17,39,40,51,52,53,54,61,62,64,63,65,76,87,98,109] [[9],[32],[167],[305],[306],[36],[79],[79],[91],[79],[91],[94,5,1,3,0,2,4,6,45],[583],[91],[146],[146]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block96 : List Node := [
  ⟨equations [0,1,6,2,4,5,22,23], collision [1,2,3,14,15,4,26,28,29,27,17,39,40,51,52,53,54,61,62,63,64,65,76,87,98,109] [[9],[100],[108],[1044],[408],[30],[316],[316],[134],[2887],[1045],[314],[584],[1045],[314],[237]]⟩,
  ⟨equations [0,1,6,2,4,5,22,71], collision [1,2,3,14,15,16,4,30,27,38,39,49,50,51,52,53,54,61,62,63,64,65,76,87,98,109] [[9],[236],[100],[70,5,1,3,0,2,4,2888,2889,1046],[30],[393],[108],[108],[2890],[70,5,1,3,0,2,4,2891,2892,300],[316],[70,5,1,3,0,2,4,2893,539,2894],[544],[314],[70,5,1,3,0,2,4,2895,2896,113],[2897],[314],[2898],[70,5,1,3,0,2,4,2899,2900,529]]⟩,
  ⟨equations [0,1,6,2,4,5,22,34,58], rayCase [2,1,2,3,2,1,1,1,1,1] [2901,291,2902,129,2903,2904,2905,2906,2907] []⟩,
  ⟨equations [0,1,6,2,4,5,22,34], collision [1,2,6,3,14,5,16,4,28,27,38,39,40,41,49,50,51,52,53,54,64,65,76,87,98,109] [[953],[955],[956],[957],[2908],[17],[9],[958],[2909],[582],[2910],[1043],[98,5,1,3,0,2,4,6,8,7],[2911],[2912],[2913]]⟩,
  ⟨equations [0,1,6,2,4,5,22], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,41,50,51,52,53,54,63,64,65,76,87,98,109] [[81,5,1,3,0,2,4,7,6],[9],[91,5,1,3,0,2,4,7,6],[96,5,1,3,0,2,4,6,7],[97,5,1,3,0,2,4,6,7],[96,5,1,3,0,2,4,6,445],[91,5,1,3,0,2,4,147,6],[99,5,1,3,0,2,4,6,45],[91,5,1,3,0,2,4,548,6]]⟩,
  ⟨equations [0,1,6,2,4,5,39,23], collision [3,14,15,4,26,28,29,27,17,42,39,40,41,52,53,54,61,62,63,74,65,64,76,87,98,109] [[9],[100],[108],[1044],[408],[304],[2914],[2915],[1047],[1048],[30],[1049],[393],[1050],[134],[1051],[584],[162],[162],[1051],[584],[2916],[2917],[237],[2918],[140]]⟩,
  ⟨equations [0,1,6,2,4,5,39,64], collision [3,14,15,16,4,28,29,27,38,39,40,41,49,50,51,52,61,62,63,74,75,64,76,87,98,109] [[9],[1052],[2919],[2920],[2921],[2922],[2923],[2924],[2925],[545],[2926],[2927],[2928],[2929],[409],[2930],[2931],[1053],[195],[30],[307]]⟩,
  ⟨equations [0,1,6,2,4,5,39,44], collision [1,2,6,3,14,15,16,4,28,27,38,39,40,49,50,51,52,62,63,74,75,85,86,97,98,109] [[2932],[954],[2933],[2934],[2935],[2936],[9],[1052],[2937],[2938],[582],[2939],[1028],[2940]]⟩,
  ⟨equations [0,1,6,2,4,5,39], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,62,63,74,75,64,76,87,98,109] [[84,5,1,3,0,2,4,7,6],[9],[92,5,1,3,0,2,4,7,6],[101,5,1,3,0,2,4,6,7],[92,5,1,3,0,2,4,398,6],[102,5,1,3,0,2,4,6,7],[103,5,1,3,0,2,4,6,45],[92,5,1,3,0,2,4,2941,6],[307]]⟩,
  ⟨equations [0,1,6,2,4,5], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,62,64,63,74,75,85,86,87,98,109] [[85,5,1,3,0,2,4,7],[9],[93,5,1,3,0,2,4,7],[95,5,1,3,0,2,4,7],[93,5,1,3,0,2,4,398],[100,5,1,3,0,2,4,7],[104,5,1,3,0,2,4,7],[100,5,1,3,0,2,4,124]]⟩,
  ⟨equations [0,1,6,2,4,10,16,31,63], rayCase [1,1,1,2,1,1,2,2,1,2] [55,7,27,0,2942,1054,1055,2943,1056] []⟩,
  ⟨equations [0,1,6,2,4,10,16,31], collision [1,2,7,3,14,5,18,4,6,29,17,28,40,41,42,30,52,54,53,64,75,65,76,87,98,109] [[2944],[70,5,1,3,0,2,2945,6,44,2946],[106,5,1,3,0,2,4,6,8,2947],[47],[70,5,1,3,0,2,2948,6,44,2949],[239],[2950],[410],[70,5,1,3,0,2,2951,6,44,2952],[70,5,1,3,0,2,2953,6,44,2954],[106,5,1,3,0,2,4,6,8,2955],[70,5,1,3,0,2,7,6,44,2956]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block108 : List Node := [
  ⟨equations [0,1,6,2,4,10,16,45,81], rayCase [1,1,1,2,1,2,1,1,2,1] [55,7,27,0,280,1057,2957,2958,2959] []⟩,
  ⟨equations [0,1,6,2,4,10,16,45], collision [1,2,3,14,15,17,4,16,28,27,38,39,40,43,41,51,52,63,53,64,75,65,76,87,98,109] [[70,5,1,3,0,2,145,6,76,2960],[108,5,1,3,0,2,4,6,8,7],[9],[70,5,1,3,0,2,2961,6,61,2962],[2963],[70,5,1,3,0,2,2964,6,1058,2965],[108,5,1,3,0,2,4,6,8,1058],[585],[2966],[2967],[937],[70,5,1,3,0,2,2968,6,2969,2970],[70,5,1,3,0,2,7,6,2971,2972]]⟩,
  ⟨equations [0,1,6,2,4,10,16,130], collision [1,2,3,14,5,18,19,21,4,16,27,38,7,29,30,53,54,40,41,42,43,65,76,87,98,109] [[17],[2973],[160],[2974],[1059],[1023],[162],[2975],[2976],[2977],[2978],[2979],[2980],[559],[2981],[9],[2982],[2983],[2984],[1060],[2985],[1059],[162],[2986]]⟩,
  ⟨equations [0,1,6,2,4,10,16,35], collision [1,2,3,14,15,4,16,28,29,27,38,39,40,51,52,53,54,30,62,73,64,65,76,87,98,109] [[239],[106,5,1,3,0,2,4,6,1061,2987],[962],[1062],[396],[106,5,1,3,0,2,4,6,680,2988],[941],[2989],[2990],[1063],[550],[411],[399],[301],[2991],[108],[2992],[285],[1063]]⟩,
  ⟨equations [0,1,6,2,4,10,16], collision [1,2,6,3,14,5,17,18,4,16,28,29,30,40,41,51,52,53,63,64,75,65,76,87,98,109] [[47],[107,5,1,3,0,2,4,6,61],[17],[109,5,1,3,0,2,4,6,7],[47],[109,5,1,3,0,2,4,6,2993],[110,5,1,3,0,2,4,6,7],[111,5,1,3,0,2,4,6,7],[107,5,1,3,0,2,4,6,2994],[81,5,1,3,0,2,7,6,64]]⟩,
  ⟨equations [0,1,6,2,4,10,27,82,131], rayCase [1,2,1,3,1,1,2,2,1,2] [2995,7,2996,0,125,1054,1055,233,1056] []⟩,
  ⟨equations [0,1,6,2,4,10,27,82], collision [1,2,3,14,15,16,18,4,17,29,30,27,28,40,41,42,52,54,53,64,75,65,76,87,98,109] [[86,5,1,3,0,2,2997,6,2998,2999],[113,5,1,3,0,2,4,6,8,61],[9],[412],[86,5,1,3,0,2,761,6,3000,3001],[194],[86,5,1,3,0,2,147,6,3002,3003],[113,5,1,3,0,2,4,6,8,3004],[86,5,1,3,0,2,7,6,3005,3006]]⟩,
  ⟨equations [0,1,6,2,4,10,27], collision [1,2,3,14,15,16,17,4,26,27,38,39,49,50,51,61,62,63,73,74,75,85,86,97,98,109] [[107,5,1,3,0,2,4,7,1061],[114,5,1,3,0,2,4,6,7],[107,5,1,3,0,2,4,147,267],[36],[81],[9],[81],[91,5,1,3,0,2,1064,6,64],[91,5,1,3,0,2,251,6,64],[91,5,1,3,0,2,78,6,64]]⟩,
  ⟨equations [0,1,6,2,4,10,23,65], collision [1,2,3,14,15,4,26,27,38,39,42,49,50,51,53,61,62,63,52,64,75,65,76,87,98,109] [[9],[949],[309],[309],[299],[309],[106,5,1,3,0,2,4,950,1065,1033],[1066],[1066],[79],[3007],[1067],[106,5,1,3,0,2,4,3008,1065,3009],[79],[91],[159]]⟩,
  ⟨equations [0,1,6,2,4,10,23], collision [1,2,3,14,15,4,26,29,30,27,38,39,40,51,52,53,54,61,62,73,64,65,76,87,98,109] [[9],[32],[32],[167],[586],[32],[413],[80],[111,5,1,3,0,2,4,3010,3011],[587],[587],[36],[79],[79],[91],[116,5,1,3,0,2,4,6,7],[3012],[91],[3013],[583],[3014],[3015],[146],[1068],[1069]]⟩,
  ⟨equations [0,1,6,2,4,10,53], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,41,50,51,52,63,53,64,75,65,76,87,98,109] [[109,5,1,3,0,2,4,7,3016],[9],[91,5,1,3,0,2,1070,7,64],[3017],[109,5,1,3,0,2,4,3018,3019],[136],[91,5,1,3,0,2,3020,1071,64],[91,5,1,3,0,2,7,1070,64]]⟩,
  ⟨equations [0,1,6,2,4,10,65,16], collision [1,2,3,14,15,18,19,4,16,28,29,30,31,27,39,40,41,42,53,64,54,65,76,87,98,109] [[303],[303],[106,5,1,3,0,2,4,8,3021,3022],[303],[304],[3023],[3024],[106,5,1,3,0,2,4,8,3025,647],[1072],[63],[63],[34],[3026],[3027],[106,5,1,3,0,2,4,8,3028,3029],[177]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block120 : List Node := [
  ⟨equations [0,1,6,2,4,10,65,27], collision [1,2,3,14,15,16,4,26,29,30,27,28,39,40,51,61,62,63,52,64,75,65,76,87,98,109] [[106,5,1,3,0,2,4,7,338,3030],[9],[3031],[944],[3032],[34],[946],[106,5,1,3,0,2,4,3033,3034,3035],[1048],[945],[3036],[3037],[304],[3038]]⟩,
  ⟨equations [0,1,6,2,4,10,65], collision [1,2,3,14,15,16,4,26,28,29,27,38,39,40,51,53,62,63,52,64,75,65,76,87,98,109] [[119,5,1,3,0,2,4,6,7],[9],[120,5,1,3,0,2,4,6,7],[63],[63],[542],[120,5,1,3,0,2,4,6,1071],[86],[177]]⟩,
  ⟨equations [0,1,6,2,4,10], collision [1,2,13,14,15,16,25,26,28,27,38,39,40,50,51,52,62,63,73,74,75,85,86,97,98,109] [[9],[588],[112,5,1,3,0,2,4,7],[115,5,1,3,0,2,4,7],[117,5,1,3,0,2,4,7],[118,5,1,3,0,2,4,7],[121,5,1,3,0,2,4,7],[100,5,1,3,0,2,251,64],[100,5,1,3,0,2,78,64]]⟩,
  ⟨equations [0,1,6,2,4,8,16,41], collision [7,3,14,5,18,4,16,29,17,28,39,40,42,49,50,51,61,62,63,64,65,85,76,87,98,109] [[3039],[657],[589],[589],[3040],[3041],[3042],[3043],[3044],[1073],[195],[3045],[3046],[3047],[9],[195],[3048],[3049],[3050],[3051],[3052],[1074],[3053],[1075],[3054],[3055],[3056],[3057],[3058],[3059],[3060],[1076],[1077],[92],[242],[16]]⟩,
  ⟨equations [0,1,6,2,4,8,16,37,81], rayCase [1,1,1,2,1,2,1,1,1,1] [55,7,27,0,280,61,326,3061,1078] []⟩,
  ⟨equations [0,1,6,2,4,8,16,37], collision [1,2,3,14,15,17,4,16,28,27,38,39,40,50,53,51,52,63,64,74,75,85,86,97,98,109] [[3062],[124,5,1,3,0,2,4,6,8,7],[239],[1067],[3063],[124,5,1,3,0,2,4,6,8,300],[3064],[1073],[3065],[3066],[124,5,1,3,0,2,4,6,8,3067]]⟩,
  ⟨equations [0,1,6,2,4,8,16,35], collision [2,3,14,15,17,4,16,28,29,27,38,39,40,41,52,54,30,62,63,64,65,85,76,87,98,109] [[961],[236],[239],[236],[3068],[1062],[3069],[396],[3070],[963],[550],[1079],[399],[399],[301],[108],[3071],[1079],[16]]⟩,
  ⟨equations [0,1,6,2,4,8,16,21], collision [1,2,3,14,15,4,16,28,29,27,38,39,40,41,42,52,54,53,64,65,75,85,76,87,98,109] [[47],[551],[3072],[124,5,1,3,0,2,4,6,7,300],[966],[1076],[124,5,1,3,0,2,4,6,264,932],[400],[1025],[92],[92],[3073],[242],[124,5,1,3,0,2,4,6,3074,3075],[388]]⟩,
  ⟨equations [0,1,6,2,4,8,16,18,31], rayCase [2,2,2,4,2,2,1,1,1,1] [540,291,541,129,3076,3077,3078,3079,3080] [1,2,13,14,25,15,26,7,37,18,38,29,39,40,49,42,50,51,61,62,63,73,74,85,86,97]⟩,
  ⟨equations [0,1,6,2,4,8,16,18,51], rayCase [1,1,1,2,1,4,2,2,2,2] [55,7,27,0,3081,943,3082,537,3083] [1,2,13,14,25,15,26,37,38,6,49,28,39,29,50,61,51,62,52,63,53,73,54,74,85,86]⟩,
  ⟨equations [0,1,6,2,4,8,16,18], collision [1,2,6,3,14,5,17,18,4,16,28,29,30,40,41,52,53,54,42,64,65,75,76,87,98,109] [[17],[128,5,1,3,0,2,4,6,8,61],[17],[124,5,1,3,0,2,4,6,147,3084],[9],[124,5,1,3,0,2,4,6,445,3085],[124,5,1,3,0,2,4,6,264,3086],[3087],[129,5,1,3,0,2,4,6,8,7],[3088]]⟩,
  ⟨equations [0,1,6,2,4,8,16], collision [1,2,3,14,15,17,4,16,28,29,27,39,40,41,51,52,53,63,64,65,75,85,76,87,98,109] [[123,5,1,3,0,2,4,6,76],[47],[125,5,1,3,0,2,4,6,7],[126,5,1,3,0,2,4,6,7],[127,5,1,3,0,2,4,6,7],[92],[92],[24],[242],[130,5,1,3,0,2,4,6,7],[16]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block132 : List Node := [
  ⟨equations [0,1,6,2,4,8,27], collision [1,2,7,3,14,5,6,17,4,29,28,39,40,41,42,51,61,62,63,64,65,85,76,87,98,109] [[17],[590],[590],[590],[3089],[588],[17],[9],[315],[414],[3090],[68],[1080],[1081],[68],[1080],[3091],[3092],[3093],[414],[92],[24],[16]]⟩,
  ⟨equations [0,1,6,2,4,8,23], collision [2,3,14,15,17,4,26,28,29,27,38,39,40,51,52,54,61,62,63,64,65,85,76,87,98,109] [[305],[306],[250],[9],[250],[250],[32],[167],[36],[79],[79],[91],[583],[91],[146],[146],[24],[92],[401],[16]]⟩,
  ⟨equations [0,1,6,2,4,8,21,37,132], rayCase [1,2,1,3,1,2,1,1,1,1] [3094,7,3095,0,3096,61,326,1082,1078] []⟩,
  ⟨equations [0,1,6,2,4,8,21,37], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,41,42,50,51,52,53,64,65,75,76,87,98,109] [[124,5,1,3,0,2,4,7,8,300],[9],[3097],[161],[124,5,1,3,0,2,4,3098,8,939],[558],[134,5,1,3,0,2,4,6,8,7],[124,5,1,3,0,2,4,677,8,3099],[136],[3100]]⟩,
  ⟨equations [0,1,6,2,4,8,21], collision [1,2,3,14,15,4,26,28,29,27,38,39,40,41,42,52,54,53,64,65,75,85,76,87,98,109] [[9],[148],[317],[135,5,1,3,0,2,4,6,7],[136],[36],[135,5,1,3,0,2,4,6,264],[137],[3101],[315],[92],[137],[24],[135,5,1,3,0,2,4,6,341],[235]]⟩,
  ⟨equations [0,1,6,2,4,8,18,27], collision [1,2,7,3,14,5,6,17,4,29,28,39,40,41,50,51,52,53,63,64,65,75,76,87,98,109] [[3102],[589],[3103],[3104],[3105],[17],[17],[9],[195],[195],[3106],[549],[391],[1083],[238]]⟩,
  ⟨equations [0,1,6,2,4,8,18,23], collision [3,14,15,4,26,28,29,27,38,39,17,40,51,52,53,54,61,62,63,64,65,75,76,87,98,109] [[9],[569],[3107],[100],[108],[3108],[3109],[1084],[30],[316],[1050],[134],[591],[134],[162],[591],[1085],[1024],[237],[1086],[3110]]⟩,
  ⟨equations [0,1,6,2,4,8,18], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,54,63,64,65,75,76,87,98,109] [[130,5,1,3,0,2,4,7,6],[9],[137,5,1,3,0,2,4,6,7],[138,5,1,3,0,2,4,6,7],[135,5,1,3,0,2,4,7,147],[137,5,1,3,0,2,4,6,548],[135,5,1,3,0,2,4,144,264],[137],[137]]⟩,
  ⟨equations [0,1,6,2,4,8], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,63,64,65,75,85,76,87,98,109] [[131,5,1,3,0,2,4,7],[9],[132,5,1,3,0,2,4,7],[133,5,1,3,0,2,4,7],[136,5,1,3,0,2,4,7],[242],[92],[24],[24],[139,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,4,14,27], collision [14,15,16,17,4,29,30,28,39,40,41,42,50,51,52,53,54,63,64,65,74,85,76,87,98,109] [[9],[3111],[3112],[315],[241],[194],[3113],[3114],[194],[970],[194],[68],[68],[1081],[308],[555],[308],[54],[3115],[968],[3116],[449],[82],[54],[82],[24],[187],[16]]⟩,
  ⟨equations [0,1,6,2,4,14,23], collision [14,15,17,4,26,28,29,27,38,39,49,50,51,52,54,61,62,63,64,65,74,85,76,87,98,109] [[3117],[974],[592],[592],[9],[975],[592],[3118],[32],[3119],[36],[167],[976],[79],[79],[91],[3120],[91],[146],[146],[3121],[82],[22],[82],[318],[3122],[16]]⟩,
  ⟨equations [0,1,6,2,4,14,21,15,16], rayCase [1,1,1,2,1,3,1,1,1,1] [230,7,3123,0,3124,3125,3126,1082,964] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block144 : List Node := [
  ⟨equations [0,1,6,2,4,14,21,15], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,41,50,51,52,63,64,65,74,75,76,87,98,109] [[143,5,1,3,0,2,4,6,8,7],[9],[3127],[3128],[143,5,1,3,0,2,4,6,8,3129],[3130],[3131],[22],[3132]]⟩,
  ⟨equations [0,1,6,2,4,14,21], collision [1,2,3,14,15,4,26,28,27,38,39,40,41,42,52,54,53,64,65,74,75,85,76,87,98,109] [[9],[164],[136],[36],[82],[144,5,1,3,0,2,4,6,7],[562],[3133],[593],[36],[593],[54],[82],[24],[787],[187],[144,5,1,3,0,2,4,6,3134],[16]]⟩,
  ⟨equations [0,1,6,2,4,14,18,16,41], rayCase [3,3,3,6,3,3,1,1,1,1] [3135,3136,3137,3138,3139,3140,3141,3142,3143] [1,2,13,14,25,15,26,7,8,37,18,19,38,29,30,39,40,41,49,43,50,51,52,61,62,63]⟩,
  ⟨equations [0,1,6,2,4,14,18,16,35], rayCase [1,1,1,2,1,6,2,2,2,2] [3144,7,3145,0,3146,3147,3148,3149,3150] [1,2,13,14,25,15,26,37,38,49,6,17,28,39,29,50,61,51,62,52,63,53,64,54,73,74]⟩,
  ⟨equations [0,1,6,2,4,14,18,16], collision [1,2,3,14,15,17,4,16,28,29,27,39,40,41,51,52,53,63,64,65,74,75,76,87,98,109] [[146,5,1,3,0,2,4,6,8,76],[9],[143,5,1,3,0,2,4,1046,3151,8],[147,5,1,3,0,2,4,6,8,7],[143,5,1,3,0,2,4,7,356,8],[319],[22],[1087],[320]]⟩,
  ⟨equations [0,1,6,2,4,14,18,27], collision [14,15,16,17,4,29,30,28,39,40,41,42,50,51,52,53,54,63,64,65,74,75,76,87,98,109] [[9],[3152],[1053],[195],[3153],[3154],[3155],[3156],[549],[1088],[3157],[391],[3158],[1089],[3159],[1089],[3160],[3161],[3162],[3163],[3164],[3165],[22],[320]]⟩,
  ⟨equations [0,1,6,2,4,14,18,23], collision [15,17,4,26,28,29,27,38,39,49,50,51,52,53,54,61,62,63,64,65,74,75,76,87,98,109] [[3166],[3167],[3168],[1090],[3169],[1090],[3170],[100],[3171],[30],[108],[3172],[316],[134],[134],[3173],[134],[162],[319],[591],[1085],[237],[237],[3174],[1091],[3175],[1087],[3176]]⟩,
  ⟨equations [0,1,6,2,4,14,18], collision [1,2,3,14,15,16,4,26,28,27,38,39,40,50,51,52,53,63,64,65,74,75,76,87,98,109] [[148,5,1,3,0,2,4,6,7],[9],[149,5,1,3,0,2,4,6,7],[150,5,1,3,0,2,4,6,7],[144,5,1,3,0,2,4,7,356],[22],[415],[22],[318]]⟩,
  ⟨equations [0,1,6,2,4,14], collision [1,2,3,14,15,4,26,28,27,38,39,40,50,51,52,53,63,64,65,74,75,85,76,87,98,109] [[9],[141,5,1,3,0,2,4,7],[142,5,1,3,0,2,4,7],[145,5,1,3,0,2,4,7],[22],[82],[54],[82],[22],[22],[187],[151,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,4], .genR 5 (branches [[152,5,1,3,0,2,7],[140,5,1,3,0,2,7],[105,5,1,3,0,2,7],[122,5,1,3,0,2,7],[10],[14]])⟩,
  ⟨equations [0,1,6,2,9,5,24,66,34], rayCase [1,1,1,2,2,1,1,1,1,1] [594,7,595,596,597,598,599,3177,600] []⟩,
  ⟨equations [0,1,6,2,9,5,24,66,28], rayCase [1,1,1,2,2,1,1,1,2,1] [594,7,595,596,597,598,599,3178,600] []⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block156 : List Node := [
  ⟨equations [0,1,6,2,9,5,24,66,42], rayCase [1,1,1,2,2,1,1,1,3,1] [594,7,595,596,597,598,599,3179,600] []⟩,
  ⟨equations [0,1,6,2,9,5,24,66], collision [1,2,3,14,15,4,26,27,16,28,39,40,50,51,54,52,62,64,63,74,75,85,86,87,98,109] [[3180],[17],[30],[3181],[3182],[154,5,1,3,0,2,4,6,8,45],[155,5,1,3,0,2,4,6,8,7],[536],[156,5,1,3,0,2,4,6,8,7],[3183],[310],[154,5,1,3,0,2,4,6,8,3184],[155,5,1,3,0,2,4,6,8,1092],[154,5,1,3,0,2,4,6,8,3185]]⟩,
  ⟨equations [0,1,6,2,9,5,24,18], collision [1,2,3,14,15,4,26,27,28,16,38,39,40,41,50,51,52,53,62,63,64,65,76,87,98,109] [[3186],[154,5,1,3,0,2,4,6,3187,3188],[17],[601],[154,5,1,3,0,2,4,6,447,1092],[191],[191],[310],[154,5,1,3,0,2,4,6,3189,125],[3190]]⟩,
  ⟨equations [0,1,6,2,9,5,24], collision [1,2,3,14,15,4,26,27,16,38,39,40,49,50,51,52,61,62,63,74,75,85,86,87,98,109] [[47],[17],[416],[157,5,1,3,0,2,4,6,7],[601],[601],[3191],[157,5,1,3,0,2,4,6,417],[310],[158,5,1,3,0,2,4,6,7]]⟩,
  ⟨equations [0,1,6,2,9,5,23,133], collision [3,14,15,4,5,27,28,29,30,16,17,42,18,40,53,41,52,64,63,74,75,85,86,87,98,109] [[9],[9],[17],[413],[250],[3192],[3193],[3194],[3195],[3196],[32],[3197],[3198],[3199],[3200],[3201],[3202]]⟩,
  ⟨equations [0,1,6,2,9,5,23], collision [1,2,3,14,15,4,5,6,28,29,30,31,32,16,17,42,18,19,43,41,54,65,76,87,98,109] [[9],[9],[17],[3203],[306],[306],[160,5,1,3,0,2,4,6,3204],[556],[556],[121],[3205],[3206]]⟩,
  ⟨equations [0,1,6,2,9,5,22,32], collision [1,2,3,14,15,17,4,5,27,16,28,39,40,49,50,51,52,61,62,63,64,65,76,87,98,109] [[154,5,1,3,0,2,4,7,3207,3208],[3209],[9],[9],[17],[418],[1074],[154,5,1,3,0,2,4,3210,7,3211],[1075],[1093],[1093],[154,5,1,3,0,2,4,3212,417,3213],[3214]]⟩,
  ⟨equations [0,1,6,2,9,5,22,51], collision [1,2,3,14,15,4,5,6,28,29,30,31,32,16,17,18,19,41,42,43,54,65,76,87,98,109] [[9],[9],[17],[3215],[1094],[1094],[100],[3216],[3217],[3218],[3219],[3220]]⟩,
  ⟨equations [0,1,6,2,9,5,22], collision [1,2,6,3,14,15,17,18,4,5,28,29,30,16,40,41,52,53,54,42,64,65,76,87,98,109] [[9],[17],[162,5,1,3,0,2,4,6,76],[158,5,1,3,0,2,4,3221,1057],[9],[9],[17],[162,5,1,3,0,2,4,6,3222],[163,5,1,3,0,2,4,6,249],[163,5,1,3,0,2,4,6,7]]⟩,
  ⟨equations [0,1,6,2,9,5,39,24], collision [1,2,3,14,15,4,26,27,16,38,39,40,49,50,51,52,61,62,63,74,75,64,76,87,98,109] [[1072],[17],[418],[155,5,1,3,0,2,4,8,7,1095],[410],[410],[3223],[155,5,1,3,0,2,4,8,417,1096],[1097],[307]]⟩,
  ⟨equations [0,1,6,2,9,5,39,37], collision [1,2,3,14,15,4,26,27,16,38,39,40,49,50,51,52,61,62,63,74,75,64,76,87,98,109] [[9],[144],[394],[155,5,1,3,0,2,4,3224,7,1095],[161],[161],[193],[155,5,1,3,0,2,4,3225,417,1096],[190],[86]]⟩,
  ⟨equations [0,1,6,2,9,5,39,40], collision [5,27,31,16,6,39,40,41,42,43,28,29,30,52,53,54,61,62,63,74,65,64,76,87,98,109] [[3226],[3227],[1084],[3228],[3229],[3230],[1047],[412],[3231],[3232],[193],[1098],[190],[138],[3233],[3234],[3235],[412],[3236],[333],[3237],[3238],[3239],[3240],[940],[3241],[3242],[3243],[3244],[1049],[3245],[1098],[3246],[3247],[3248],[3249],[576],[3250],[3251],[3252],[3253],[3254],[3255],[3256]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block168 : List Node := [
  ⟨equations [0,1,6,2,9,5,39,23], collision [9,3,14,15,4,5,6,7,29,30,31,32,16,17,18,19,41,20,42,43,65,54,76,87,98,109] [[3257],[3258],[602],[140],[3259],[3260],[602],[140],[3261],[9],[9],[17],[3262],[408],[408],[3263],[3264],[3265],[3266],[569],[3267],[1026],[3268],[602],[140],[715]]⟩,
  ⟨equations [0,1,6,2,9,5,39], collision [1,2,3,14,15,17,4,5,27,28,29,16,39,40,50,51,52,62,63,74,75,64,76,87,98,109] [[165,5,1,3,0,2,4,6,7],[9],[9],[17],[166,5,1,3,0,2,4,6,7],[167,5,1,3,0,2,4,6,7],[168,5,1,3,0,2,4,6,7],[168,5,1,3,0,2,4,6,1099],[307]]⟩,
  ⟨equations [0,1,6,2,9,5], collision [1,2,3,14,15,17,4,5,27,28,16,39,40,50,51,52,62,64,63,74,75,85,86,87,98,109] [[159,5,1,3,0,2,4,7],[9],[9],[17],[161,5,1,3,0,2,4,7],[161,5,1,3,0,2,4,1099],[164,5,1,3,0,2,4,7],[169,5,1,3,0,2,4,7],[164,5,1,3,0,2,4,124]]⟩,
  ⟨equations [0,1,6,2,9,10,32,24], collision [1,2,7,3,14,15,18,4,5,17,29,16,40,41,42,30,52,53,63,64,75,65,76,87,98,109] [[3269],[603],[154,5,1,3,0,2,1064,8,448,3270],[3271],[9],[3272],[17],[1100],[410],[154,5,1,3,0,2,3273,8,3274,3275],[604],[154,5,1,3,0,2,7,8,3276,3277]]⟩,
  ⟨equations [0,1,6,2,9,10,32], collision [1,2,3,14,15,17,4,5,27,29,16,28,39,40,41,42,52,53,63,64,75,65,76,87,98,109] [[171,5,1,3,0,2,4,6,7],[9],[9],[17],[162,5,1,3,0,2,3278,64,6],[1100],[604],[604],[162,5,1,3,0,2,7,64,6]]⟩,
  ⟨equations [0,1,6,2,9,10,45,56], collision [1,2,3,14,15,4,26,27,28,16,38,39,40,50,51,61,62,63,73,74,75,85,86,97,98,109] [[9],[154,5,1,3,0,2,3279,3280,3281,605],[17],[409],[3282],[30],[154,5,1,3,0,2,251,1101,3283,605],[154,5,1,3,0,2,78,240,3284,605]]⟩,
  ⟨equations [0,1,6,2,9,10,45], collision [1,2,13,14,15,25,26,27,28,37,39,40,50,51,52,61,62,63,73,74,75,85,86,97,98,109] [[9],[124],[124],[416],[416],[3285],[173,5,1,3,0,2,4,6,7],[1102],[1102],[158,5,1,3,0,2,251,1101,172],[158,5,1,3,0,2,78,240,7]]⟩,
  ⟨equations [0,1,6,2,9,10,59], collision [1,2,3,14,15,17,4,5,28,16,39,40,50,51,52,61,62,63,73,64,75,65,76,87,98,109] [[9],[9],[17],[376],[376],[1103],[173,5,1,3,0,2,4,147,7],[192],[192],[162,5,1,3,0,2,251,64,3286],[285],[3287],[162,5,1,3,0,2,7,64,3288]]⟩,
  ⟨equations [0,1,6,2,9,10,21,45], collision [1,2,13,14,15,25,26,27,28,37,38,40,39,50,51,61,62,63,73,74,75,85,86,97,98,109] [[9],[144],[144],[919],[418],[418],[3289],[1104],[606]]⟩,
  ⟨equations [0,1,6,2,9,10,21,59], collision [1,2,3,14,15,4,26,27,28,16,38,40,39,50,51,61,62,63,73,74,75,85,86,97,98,109] [[9],[317],[144],[1105],[1105],[419],[1077],[1106]]⟩,
  ⟨equations [0,1,6,2,9,10,21], collision [1,2,3,14,15,18,4,5,27,28,29,30,31,16,17,40,41,42,53,64,75,65,76,87,98,109] [[420],[176,5,1,3,0,2,4,6,7],[9],[9],[17],[177,5,1,3,0,2,4,6,7],[390],[34],[420],[163,5,1,3,0,2,7,64,3290]]⟩,
  ⟨equations [0,1,6,2,9,10], collision [1,2,6,3,14,15,17,18,4,5,28,29,30,16,40,41,52,53,63,64,75,65,76,87,98,109] [[9],[17],[172,5,1,3,0,2,4,76],[174,5,1,3,0,2,4,7],[9],[9],[17],[175,5,1,3,0,2,4,7],[178,5,1,3,0,2,4,7],[164,5,1,3,0,2,7,64]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block180 : List Node := [
  ⟨equations [0,1,6,2,9,8,37,18,64], rayCase [1,1,1,2,2,2,1,1,1,1] [3291,7,3292,3293,3294,125,3295,1035,3296] []⟩,
  ⟨equations [0,1,6,2,9,8,37,18], collision [1,2,3,14,15,4,26,27,28,16,38,39,40,50,51,52,53,62,63,64,65,75,76,87,98,109] [[9],[1107],[124],[81],[245],[180,5,1,3,0,2,4,6,8,7],[412],[400]]⟩,
  ⟨equations [0,1,6,2,9,8,37], collision [1,2,3,14,15,4,26,27,28,16,38,39,40,50,51,61,62,63,73,74,75,85,86,87,98,109] [[9],[3297],[124],[81],[81],[192],[54],[181,5,1,3,0,2,4,6,7]]⟩,
  ⟨equations [0,1,6,2,9,8,35], collision [2,3,14,15,17,4,5,27,28,29,30,32,16,38,18,42,40,43,41,54,65,85,76,87,98,109] [[404],[77],[9],[9],[17],[77],[3298],[3299],[32],[3300],[107],[166],[107],[3301],[3302],[165],[69],[3303],[3304],[3305],[3306],[16]]⟩,
  ⟨equations [0,1,6,2,9,8,21,18], collision [3,14,15,4,5,27,28,29,30,31,32,16,38,18,17,40,41,42,43,54,65,75,76,87,98,109] [[9],[47],[17],[3307],[317],[3308],[1106],[3309],[3310],[34],[3311],[3312],[3313],[3314],[3315],[420],[606],[3316],[420],[317],[3317],[3318],[988]]⟩,
  ⟨equations [0,1,6,2,9,8,21], collision [1,2,3,14,15,17,4,26,27,28,29,31,16,38,40,41,52,63,64,74,75,85,86,97,98,109] [[3319],[560],[148],[9],[148],[317],[405],[34],[34],[1108],[248],[248],[248],[17],[24],[92],[184,5,1,3,0,2,4,6,7]]⟩,
  ⟨equations [0,1,6,2,9,8,18,24], collision [2,3,14,15,18,4,5,17,28,16,39,40,41,50,51,52,61,62,63,64,65,75,76,87,98,109] [[195],[3320],[3321],[3322],[9],[9],[17],[3323],[3324],[1109],[3325],[1109],[3326],[3327],[1104],[1097],[137]]⟩,
  ⟨equations [0,1,6,2,9,8,18], collision [1,2,3,14,15,17,4,5,27,28,29,16,39,40,41,51,52,53,63,64,65,75,76,87,98,109] [[186,5,1,3,0,2,4,6,7],[9],[9],[17],[181,5,1,3,0,2,4,7,6],[184,5,1,3,0,2,4,3328,6],[184,5,1,3,0,2,4,7,6],[137]]⟩,
  ⟨equations [0,1,6,2,9,8], collision [1,2,3,14,15,4,26,27,28,29,16,39,40,41,51,52,53,63,64,65,75,85,76,87,98,109] [[9],[182,5,1,3,0,2,4,7],[17],[183,5,1,3,0,2,4,7],[185,5,1,3,0,2,4,7],[3329],[92],[24],[24],[187,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,9,14,35], collision [14,15,17,4,5,27,28,29,30,32,16,38,18,42,49,40,43,41,54,65,74,85,76,87,98,109] [[990],[77],[311],[9],[9],[17],[992],[311],[3330],[1110],[3331],[3332],[32],[3333],[107],[3334],[166],[107],[993],[3335],[3336],[165],[69],[1110],[994],[995],[3337],[3338],[3339],[3340],[3341],[534],[3342],[3343],[401],[3344],[16]]⟩,
  ⟨equations [0,1,6,2,9,14,21], collision [1,2,3,14,15,17,4,5,27,28,29,31,16,38,40,41,52,63,64,65,74,85,76,87,98,109] [[979],[164],[9],[588],[17],[164],[247],[63],[34],[34],[1108],[248],[248],[3345],[54],[82],[22],[82],[3346]]⟩,
  ⟨equations [0,1,6,2,9,14,18,37], collision [1,2,3,14,15,4,26,27,28,16,38,39,40,50,51,52,62,63,64,65,74,75,76,87,98,109] [[9],[3347],[17],[161],[190],[415],[22],[318]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block192 : List Node := [
  ⟨equations [0,1,6,2,9,14,18,35], collision [15,17,4,5,27,28,29,30,31,32,16,38,18,49,40,41,52,53,54,65,74,75,76,87,98,109] [[3348],[3349],[3350],[17],[3351],[568],[3352],[1111],[3353],[607],[100],[3354],[3355],[100],[3356],[3357],[3358],[3359],[3360],[3361],[559],[3362],[983],[3363],[3364],[3365],[1060],[160],[1111],[3366],[3367],[3368],[3369],[3370],[1112],[320]]⟩,
  ⟨equations [0,1,6,2,9,14,18], collision [1,2,3,14,15,4,26,27,28,29,16,39,40,41,51,52,53,63,64,65,74,75,76,87,98,109] [[9],[191,5,1,3,0,2,4,6,7],[17],[192,5,1,3,0,2,4,6,7],[192,5,1,3,0,2,4,6,3371],[319],[415],[22],[318]]⟩,
  ⟨equations [0,1,6,2,9,14], collision [1,2,3,14,15,4,26,27,28,16,39,40,41,51,52,53,63,64,65,74,75,85,76,87,98,109] [[9],[17],[189,5,1,3,0,2,4,7],[190,5,1,3,0,2,4,7],[54],[3372],[54],[82],[24],[22],[187],[193,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,9], .genR 5 (branches [[194,5,1,3,0,2,7],[188,5,1,3,0,2,7],[170,5,1,3,0,2,7],[179,5,1,3,0,2,7],[10],[14]])⟩,
  ⟨equations [0,1,6,2,13,5,24,56], collision [3,14,15,16,4,26,27,28,32,5,38,39,40,41,43,29,30,51,53,54,64,65,76,87,98,109] [[3373],[9],[3374],[3375],[3376],[3377],[421],[3378],[552],[3379],[52],[3380],[18],[191],[3381],[3382],[3383],[3384],[3385],[3386],[3387],[3388],[68],[3389]]⟩,
  ⟨equations [0,1,6,2,13,5,24,18,71], rayCase [1,1,1,2,3,1,1,1,1,1] [3390,7,3391,3392,3393,3394,3395,3396,3397] []⟩,
  ⟨equations [0,1,6,2,13,5,24,18,64], rayCase [1,2,1,3,4,2,2,2,2,2] [3398,7,3399,3400,3401,3402,3403,3404,3405] [1,2,13,14,25,15,26,37,16,6,27,38,28,39,49,40,50,41,51,42,61,43,62,73,74,85]⟩,
  ⟨equations [0,1,6,2,13,5,24,18], collision [1,2,3,14,15,16,4,26,27,37,38,39,40,41,50,51,52,53,62,63,64,65,76,87,98,109] [[28],[28],[9],[28],[194],[197,5,1,3,0,2,4,6,8,7],[68],[3406],[308],[198,5,1,3,0,2,4,6,8,7],[1083]]⟩,
  ⟨equations [0,1,6,2,13,5,24], collision [1,2,3,14,15,16,4,26,27,37,38,39,49,50,51,52,61,62,63,74,75,85,86,87,98,109] [[28],[28],[9],[28],[81],[414],[196,5,1,3,0,2,4,6,7],[308],[199,5,1,3,0,2,4,6,7]]⟩,
  ⟨equations [0,1,6,2,13,5,23], collision [2,3,14,15,16,4,26,27,28,29,30,5,17,39,40,41,52,61,62,63,74,85,86,87,98,109] [[28],[9],[32],[192],[586],[413],[608],[245],[52],[18],[18],[18],[250],[167],[608],[587],[563],[1113]]⟩,
  ⟨equations [0,1,6,2,13,5,53], collision [15,16,17,18,19,21,4,26,27,5,6,39,40,41,42,43,28,29,53,30,54,65,76,87,98,109] [[28],[564],[164],[999],[1000],[63],[63],[3407],[1001],[34],[34],[1002],[34],[312],[3408],[3409],[1003],[244],[244],[3410],[3411],[1004],[566],[18],[18],[564],[313],[18],[313],[1005],[63],[565],[34]]⟩,
  ⟨equations [0,1,6,2,13,5,18,37], collision [1,2,3,14,15,16,4,26,27,37,38,39,49,50,51,52,53,61,62,63,64,65,76,87,98,109] [[28],[28],[9],[28],[394],[193],[567],[190],[197,5,1,3,0,2,4,3412,6,3413],[3414],[3415]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block204 : List Node := [
  ⟨equations [0,1,6,2,13,5,18,35], collision [14,15,16,4,26,27,28,29,30,5,17,39,40,41,52,53,54,61,62,63,64,65,76,87,98,109] [[28],[9],[160],[419],[1114],[100],[422],[193],[52],[18],[18],[18],[236],[1115],[422],[108],[609],[3416],[3417],[411],[3418],[3419],[3420],[610],[3421]]⟩,
  ⟨equations [0,1,6,2,13,5,18,44], collision [17,18,19,20,21,4,26,27,5,6,7,40,41,42,43,28,29,30,31,53,54,65,76,87,98,109] [[3422],[3423],[3424],[3425],[3426],[1019],[3427],[611],[3428],[611],[3429],[3430],[611],[573],[3431],[3432],[573],[3433],[3434],[551],[421],[421],[626],[3435],[3436],[421],[3437],[18],[3438],[3439],[3440],[1012],[3441],[1011],[3442],[3443],[3444],[3445]]⟩,
  ⟨equations [0,1,6,2,13,5,18], collision [1,2,3,14,15,16,17,4,26,27,28,29,5,39,40,41,51,52,53,63,64,65,76,87,98,109] [[28],[18],[199,5,1,3,0,2,4,7,6],[9],[203,5,1,3,0,2,4,6,7],[52],[18],[18],[204,5,1,3,0,2,4,6,7],[205,5,1,3,0,2,4,6,45]]⟩,
  ⟨equations [0,1,6,2,13,5], collision [1,2,3,14,15,16,17,4,26,27,28,5,39,40,50,51,52,62,63,74,75,85,86,87,98,109] [[28],[18],[200,5,1,3,0,2,4,7],[9],[52],[18],[18],[201,5,1,3,0,2,4,7],[202,5,1,3,0,2,4,7],[206,5,1,3,0,2,4,7]]⟩,
  ⟨equations [0,1,6,2,13,10,24,27], collision [1,2,3,14,15,16,4,26,27,29,5,28,39,40,41,42,52,53,63,64,75,65,76,87,98,109] [[3446],[47],[197,5,1,3,0,2,3447,6,3448,3449],[3450],[3451],[606],[1088],[3452],[3453],[197,5,1,3,0,2,7,6,78,3454]]⟩,
  ⟨equations [0,1,6,2,13,10,24], collision [1,2,3,14,15,16,4,26,27,28,5,38,39,49,50,51,52,53,63,64,75,65,76,87,98,109] [[28],[47],[208,5,1,3,0,2,4,6,7],[81],[52],[3455],[18],[81],[414],[199,5,1,3,0,2,7,6,78]]⟩,
  ⟨equations [0,1,6,2,13,10,23], collision [2,3,14,15,16,4,26,27,29,30,5,38,39,40,51,52,54,61,62,73,64,65,76,87,98,109] [[28],[9],[32],[32],[192],[3456],[586],[413],[80],[608],[245],[245],[52],[18],[18],[167],[1116],[563],[1113],[998],[3457],[3458],[3459],[977],[1068],[1069]]⟩,
  ⟨equations [0,1,6,2,13,10], collision [1,2,3,14,15,16,17,4,26,27,28,5,39,40,50,51,62,63,73,74,75,85,86,97,98,109] [[28],[18],[209,5,1,3,0,2,4,7],[9],[52],[18],[18],[210,5,1,3,0,2,4,7],[206,5,1,3,0,2,251,172],[206,5,1,3,0,2,78,7]]⟩,
  ⟨equations [0,1,6,2,13,8,35], collision [14,15,16,17,4,26,27,28,29,30,5,38,39,40,51,52,61,62,63,64,74,85,86,97,98,109] [[28],[18],[404],[77],[9],[77],[3460],[69],[1103],[1117],[1117],[32],[36],[3461],[192],[52],[18],[18],[3462],[3463],[3464],[1116],[3465],[3466]]⟩,
  ⟨equations [0,1,6,2,13,8,21], collision [6,3,14,15,16,17,20,4,26,27,28,5,38,39,40,41,42,52,53,64,65,85,76,87,98,109] [[1118],[612],[407],[612],[407],[560],[28],[612],[407],[148],[312],[1013],[1014],[247],[405],[34],[34],[136],[81],[9],[148],[52],[18],[18],[1016],[416],[315],[92],[242],[1119]]⟩,
  ⟨equations [0,1,6,2,13,8,18,37], collision [2,3,14,15,16,4,26,27,28,5,38,39,40,50,51,52,61,62,63,64,65,75,76,87,98,109] [[3467],[9],[1107],[9],[603],[603],[161],[161],[3468],[567],[190],[137]]⟩,
  ⟨equations [0,1,6,2,13,8,18,35], collision [16,4,26,27,28,29,30,5,38,39,17,40,41,52,53,54,61,62,63,64,65,75,76,87,98,109] [[18],[402],[3469],[160],[419],[3470],[1114],[100],[422],[193],[18],[18],[3471],[402],[1115],[3472],[108],[609],[570],[1120],[411],[1121],[1122],[1123],[610],[571],[1086],[24]]⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block216 : List Node := [
  ⟨equations [0,1,6,2,13,8,18,21], collision [19,20,21,4,26,27,28,5,38,7,40,41,42,43,49,29,30,52,53,54,65,75,76,87,98,109] [[3473],[3474],[3475],[613],[3476],[3477],[1124],[3478],[3479],[1125],[3480],[1126],[275],[3481],[3482],[3483],[409],[3484],[3485],[1127],[3486],[1128],[1129],[1130],[3487],[1131],[3488],[1132],[585],[3489],[3490],[3491],[18],[3492],[3493],[1010],[3494],[3495],[3496],[1133],[3497],[1134],[3498],[1135],[1136],[3499],[3500],[574],[613],[3501],[3502],[3503],[3504]]⟩,
  ⟨equations [0,1,6,2,13,8,18], collision [1,2,3,14,15,16,4,26,27,28,29,5,39,40,41,51,52,53,63,64,65,75,76,87,98,109] [[18],[9],[214,5,1,3,0,2,4,6,7],[52],[18],[18],[215,5,1,3,0,2,4,6,7],[216,5,1,3,0,2,4,6,7],[137]]⟩,
  ⟨equations [0,1,6,2,13,8], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,41,51,52,53,63,64,65,75,85,76,87,98,109] [[28],[9],[52],[18],[18],[212,5,1,3,0,2,4,7],[213,5,1,3,0,2,4,7],[92],[92],[24],[24],[217,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,13,14,21], collision [3,14,15,16,17,20,4,26,27,28,5,38,39,40,41,42,52,53,64,65,74,85,76,87,98,109] [[18],[18],[313],[164],[3505],[406],[406],[63],[63],[34],[34],[136],[81],[252],[9],[164],[1118],[18],[18],[1020],[3506],[3507],[3508],[593],[54],[82],[22],[82],[1119]]⟩,
  ⟨equations [0,1,6,2,13,14,18,35], collision [4,26,27,28,29,30,5,38,39,49,50,51,52,53,54,61,62,63,64,65,74,75,76,87,98,109] [[985],[568],[3509],[160],[3510],[3511],[419],[3512],[100],[607],[607],[30],[422],[193],[18],[3513],[3514],[609],[570],[1120],[411],[1121],[319],[1122],[1123],[610],[571],[3515],[1091],[3516],[1112],[320]]⟩,
  ⟨equations [0,1,6,2,13,14,18,21], collision [20,21,4,26,27,28,5,38,39,40,41,42,43,49,29,51,52,53,54,65,74,75,76,87,98,109] [[3517],[3518],[1125],[3519],[3520],[1126],[275],[3521],[1124],[3522],[409],[3523],[3524],[3525],[1127],[3526],[3527],[1128],[1129],[1130],[3528],[1131],[3529],[1132],[585],[3530],[3531],[3532],[3533],[18],[3534],[1133],[3535],[3536],[3537],[3538],[1134],[3539],[3540],[3541],[1135],[1136],[3542],[3543],[613],[3544],[574],[3545],[3546],[3547],[3548],[320]]⟩,
  ⟨equations [0,1,6,2,13,14,18], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,41,51,52,53,63,64,65,74,75,76,87,98,109] [[18],[9],[52],[18],[18],[220,5,1,3,0,2,4,6,7],[221,5,1,3,0,2,4,6,7],[319],[415],[22],[318]]⟩,
  ⟨equations [0,1,6,2,13,14], collision [1,2,3,14,15,16,4,26,27,28,5,39,40,51,52,53,63,64,65,74,75,85,76,87,98,109] [[28],[9],[52],[18],[18],[219,5,1,3,0,2,4,7],[54],[82],[54],[82],[24],[22],[187],[222,5,1,3,0,2,4,7],[16]]⟩,
  ⟨equations [0,1,6,2,13], .genR 5 (branches [[223,5,1,3,0,2,7],[218,5,1,3,0,2,7],[207,5,1,3,0,2,7],[211,5,1,3,0,2,7],[10],[14]])⟩,
  ⟨equations [0,1,6,2], .genL 5 (branches [[9],[9],[153,5,1,3,0,7],[9],[195,5,1,3,0,7],[224,5,1,3,0,7]])⟩,
  ⟨equations [1,0,6], .genR 6 (branches [[69,1,5,3,7],[225,1,5,3,7],[11]])⟩,
  ⟨equations [0,6], .genR 7 (branches [[226,7,5,1]])⟩
]
set_option maxHeartbeats 3000000 in
private noncomputable def block228 : List Node := [
  ⟨equations [6], .genL 3 (branches [[227,7,5]])⟩
]

private noncomputable def nodes : List Node :=
  block0 ++ block12 ++ block24 ++ block36 ++ block48 ++ block60 ++ block72 ++ block84 ++ block96 ++ block108 ++ block120 ++ block132 ++ block144 ++ block156 ++ block168 ++ block180 ++ block192 ++ block204 ++ block216 ++ block228

set_option maxRecDepth 10000 in
private lemma nodesLen : nodes.length = 229 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked0 : checkRange 10 17 26 true [] nodes 0 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked18 : checkRange 10 17 26 true [] nodes 18 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked36 : checkRange 10 17 26 true [] nodes 36 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked54 : checkRange 10 17 26 true [] nodes 54 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked72 : checkRange 10 17 26 true [] nodes 72 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked90 : checkRange 10 17 26 true [] nodes 90 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked108 : checkRange 10 17 26 true [] nodes 108 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked126 : checkRange 10 17 26 true [] nodes 126 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked144 : checkRange 10 17 26 true [] nodes 144 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked162 : checkRange 10 17 26 true [] nodes 162 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked180 : checkRange 10 17 26 true [] nodes 180 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked198 : checkRange 10 17 26 true [] nodes 198 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma checked216 : checkRange 10 17 26 true [] nodes 216 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private lemma allChecked : ∀ i < nodes.length, checkNode 10 17 26 true [] nodes i = true := by
  intro i hi
  rw [nodesLen] at hi
  by_cases h0 : i < 18
  · exact checkRange_sound 10 17 26 true [] nodes 0 18 checked0 i (by omega) h0
  by_cases h18 : i < 36
  · exact checkRange_sound 10 17 26 true [] nodes 18 18 checked18 i (by omega) h18
  by_cases h36 : i < 54
  · exact checkRange_sound 10 17 26 true [] nodes 36 18 checked36 i (by omega) h36
  by_cases h54 : i < 72
  · exact checkRange_sound 10 17 26 true [] nodes 54 18 checked54 i (by omega) h54
  by_cases h72 : i < 90
  · exact checkRange_sound 10 17 26 true [] nodes 72 18 checked72 i (by omega) h72
  by_cases h90 : i < 108
  · exact checkRange_sound 10 17 26 true [] nodes 90 18 checked90 i (by omega) h90
  by_cases h108 : i < 126
  · exact checkRange_sound 10 17 26 true [] nodes 108 18 checked108 i (by omega) h108
  by_cases h126 : i < 144
  · exact checkRange_sound 10 17 26 true [] nodes 126 18 checked126 i (by omega) h126
  by_cases h144 : i < 162
  · exact checkRange_sound 10 17 26 true [] nodes 144 18 checked144 i (by omega) h144
  by_cases h162 : i < 180
  · exact checkRange_sound 10 17 26 true [] nodes 162 18 checked162 i (by omega) h162
  by_cases h180 : i < 198
  · exact checkRange_sound 10 17 26 true [] nodes 180 18 checked180 i (by omega) h180
  by_cases h198 : i < 216
  · exact checkRange_sound 10 17 26 true [] nodes 198 18 checked198 i (by omega) h198
  exact checkRange_sound 10 17 26 true [] nodes 216 13 checked216 i (by omega) hi

set_option maxRecDepth 10000 in
theorem solvedCase : OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1.H4 := by
  intro a hs hz hg hl hgl hgr hr
  by_contra hlt
  have hb : (OMA.S_arxiv_2608_04760.restrictedSumset (Finset.univ.image a)).card < 26 :=
    Nat.lt_of_not_ge hlt
  have hre : (nodes[228]?.map Node.eqs) = some [quadRow 10 0 4 2 3] := by decide +kernel
  obtain ⟨nd, hget, heqs⟩ : ∃ nd, nodes[228]? = some nd ∧ nd.eqs = [quadRow 10 0 4 2 3] := by
    cases h : nodes[228]? with
    | none => simp [h] at hre
    | some nd => exact ⟨nd, rfl, by simpa [h] using hre⟩
  have hv : Valid 10 17 26 true a :=
    ⟨hs,hz,hg,by simpa [Fin.last] using hl,hb,fun _ => ⟨hgl,fun i hi => by
      simpa [Fin.last] using hgr i hi⟩⟩
  have hres := checkDAG_sound nodes allChecked 228 (by rw [nodesLen]; omega) nd hget a hv (by
    rw [heqs]
    intro r h
    obtain rfl := List.mem_singleton.mp h
    rw [dot_quadRow a hz 0 4 2 3 (by decide) (by decide) (by decide) (by decide)]
    change (a 0 : ℤ) + a 4 - a 2 - a 3 = 0
    omega)
  exact absurd hres.1 (by decide)

end PairB

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R1.H2 :=
  OMA.R_arxiv_2608_04760_R2_H2_R1_H2_R1.main
    SmallA.solvedCase SmallB.solvedCase PairA.solvedCase PairB.solvedCase
