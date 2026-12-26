import OMAReductions.R_Constant6a_c6a_eq_half_R1_H2_R1
import Mathlib

/-!
# Irredundant covers and the family outside their Boolean cube

In a smallest counterexample, deleting one or two nonempty join-irreducible
members leaves a union-closed family. An abundant point of the smaller family
must miss both deleted members and occur exactly one short of half in doubled
counts. Thus no two generators cover the ground set.

Choose an irredundant cover by generators. Its subfamilies give distinct unions
because every generator has a private point. For each point, the number of
these unions missing it is a power of two. The remaining members cannot be
union-closed, since an abundant point there would also be abundant on the cube.
The two questions concern covers of size three and covers of larger size.
-/

namespace OMA.R_Constant6a_c6a_eq_half_R1_H2_R1_H2_R1

open Finset

private theorem combine {A D : Finset (Finset ℕ)} (h : D ⊆ A) (i : ℕ) :
    (A.filter fun X => i ∉ X).card = ((A \ D).filter fun X => i ∉ X).card + (D.filter fun X => i ∉ X).card := by
  have e := filter_union (fun X : Finset ℕ => i ∉ X) (A \ D) D
  rw [sdiff_union_of_subset h] at e
  rw [e, card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff.symm)]

private theorem getCover (A : Finset (Finset ℕ)) :
    ∃ G : Finset (Finset ℕ), (∀ S ∈ G, S ∈ A ∧ S ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = S → U = S ∨ V = S) ∧ A.biUnion id ⊆ G.biUnion id ∧
      ∀ S ∈ G, ∃ i ∈ S, ∀ T ∈ G, i ∈ T → S = T := by
  classical
  let J := A.filter (fun S => S ∈ A ∧ S ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = S → U = S ∨ V = S)
  have covers : A.biUnion id ⊆ J.biUnion id := by
    intro i hi
    obtain ⟨X, hX, hiX⟩ := mem_biUnion.mp hi
    obtain ⟨S, hS, hmin⟩ := exists_min_image (A.filter fun S => i ∈ S)
      Finset.card ⟨X, mem_filter.mpr ⟨hX, hiX⟩⟩
    obtain ⟨hs, his⟩ := mem_filter.mp hS
    refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hs, hs, nonempty_iff_ne_empty.mp ⟨i, his⟩, ?_⟩, his⟩
    intro U hu V hv he
    subst S
    rcases mem_union.mp his with hiu | hiv
    · exact Or.inl (eq_of_subset_of_card_le subset_union_left (hmin U (mem_filter.mpr ⟨hu, hiu⟩)))
    · exact Or.inr (eq_of_subset_of_card_le subset_union_right (hmin V (mem_filter.mpr ⟨hv, hiv⟩)))
  let C := J.powerset.filter fun G => A.biUnion id ⊆ G.biUnion id
  obtain ⟨G, hg, hm⟩ := exists_min_image C Finset.card
    ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), covers⟩⟩
  obtain ⟨hgj, hc⟩ := mem_filter.mp hg
  have gen : ∀ S ∈ G, S ∈ A ∧ S ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = S → U = S ∨ V = S := fun S hS =>
    (mem_filter.mp (mem_powerset.mp hgj hS)).2
  refine ⟨G, gen, hc, ?_⟩
  intro S hs
  by_contra! hn
  have he : G.erase S ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hgj)), ?_⟩
    intro i hi
    obtain ⟨U, hu, hiu⟩ := mem_biUnion.mp (hc hi)
    by_cases h : U = S
    · subst U
      obtain ⟨T, ht, hit, hne⟩ := hn i hiu
      exact mem_biUnion.mpr ⟨T, mem_erase.mpr ⟨hne.symm, ht⟩, hit⟩
    · exact mem_biUnion.mpr ⟨U, mem_erase.mpr ⟨h, hu⟩, hiu⟩
  exact (not_lt_of_ge (hm _ he)) (card_erase_lt_of_mem hs)

private theorem cubeCounts {G : Finset (Finset ℕ)}
    (hp : ∀ S ∈ G, ∃ i ∈ S, ∀ T ∈ G, i ∈ T → S = T) :
    (G.powerset.image (fun D => D.biUnion id)).card = 2 ^ G.card ∧ ∀ i, ((G.powerset.image (fun D => D.biUnion id)).filter fun X => i ∉ X).card = 2 ^ (G.filter fun X => i ∉ X).card := by
  have mono : ∀ D ⊆ G, ∀ E ⊆ G, D.biUnion id ⊆ E.biUnion id → D ⊆ E := by
    intro D hd E he h S hs
    obtain ⟨i, hi, hpriv⟩ := hp S (hd hs)
    obtain ⟨T, ht, hit⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨S, hs, hi⟩))
    exact (hpriv T (he ht) hit).symm ▸ ht
  have count (K : Finset (Finset ℕ)) (hk : K ⊆ G) : (K.powerset.image (fun D => D.biUnion id)).card = 2 ^ K.card := by
    rw [← card_powerset, card_image_iff]
    intro D hd E he h
    have hd' := (mem_powerset.mp hd).trans hk
    have he' := (mem_powerset.mp he).trans hk
    exact Subset.antisymm (mono D hd' E he' h.le) (mono E he' D hd' h.ge)
  refine ⟨count G (Subset.refl _), ?_⟩
  intro i
  have eq : (G.powerset.image (fun D => D.biUnion id)).filter (fun S => i ∉ S) = ((G.filter fun S => i ∉ S).powerset.image (fun D => D.biUnion id)) := by
    ext X
    constructor
    · intro hx
      obtain ⟨hm, hi⟩ := mem_filter.mp hx
      obtain ⟨D, hd, rfl⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨D, mem_powerset.mpr ?_, rfl⟩
      intro S hs
      exact mem_filter.mpr ⟨mem_powerset.mp hd hs, fun h => hi (mem_biUnion.mpr ⟨S, hs, h⟩)⟩
    · intro hx
      obtain ⟨D, hd, rfl⟩ := mem_image.mp hx
      have h := mem_powerset.mp hd
      refine mem_filter.mpr ⟨mem_image.mpr ⟨D, mem_powerset.mpr
        (h.trans (filter_subset _ _)), rfl⟩, ?_⟩
      intro hi
      obtain ⟨S, hs, his⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp (h hs)).2 his
  rw [eq, count _ (filter_subset _ _)]

private theorem unionMem {A : Finset (Finset ℕ)} (h0 : ∅ ∈ A) (hc : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A))
    (D : Finset (Finset ℕ)) (hd : D ⊆ A) : D.biUnion id ∈ A := by
  induction D using Finset.induction_on with
  | empty => simpa using h0
  | @insert X D _ ih =>
    rw [biUnion_insert]
    exact hc _ (hd (mem_insert_self _ _)) _ (ih ((subset_insert _ _).trans hd))

private theorem small {A : Finset (Finset ℕ)} (h0 : ∅ ∈ A) (hc : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A))
    (ha : 2 ≤ A.card) (hs : A.card ≤ 3) : ∃ i, 2 * (A.filter fun X => i ∉ X).card ≤ A.card := by
  let U := A.biUnion id
  have hu : U ∈ A := unionMem h0 hc _ (Subset.refl _)
  have pick (F : Finset (Finset ℕ)) (hf : F.card ≥ 2) : ∃ X ∈ F, X ≠ ∅ := by
    by_contra! h
    have : F.card ≤ 1 := card_le_one.mpr fun a ha b hb => (h a ha).trans (h b hb).symm
    omega
  have finish (i : ℕ) (hi : A.card ≤ 2 * (A.filter fun X => i ∈ X).card) :
      ∃ i, 2 * (A.filter fun X => i ∉ X).card ≤ A.card := by
    refine ⟨i, ?_⟩
    have := card_filter_add_card_filter_not (s := A) (fun X => i ∈ X)
    omega
  by_cases h : A.card = 2
  · obtain ⟨X, hx, hne⟩ := pick A ha
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
    have hp : 0 < (A.filter fun Y => i ∈ Y).card :=
      card_pos.mpr ⟨X, mem_filter.mpr ⟨hx, hi⟩⟩
    exact finish i (by omega)
  obtain ⟨X, hx, hne⟩ := pick (A.erase U) (by rw [card_erase_of_mem hu]; omega)
  obtain ⟨hne', hx'⟩ := mem_erase.mp hx
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
  have hp : 1 < (A.filter fun Y => i ∈ Y).card :=
    one_lt_card.mpr ⟨X, mem_filter.mpr ⟨hx', hi⟩, U,
      mem_filter.mpr ⟨hu, mem_biUnion.mpr ⟨X, hx', hi⟩⟩, hne'⟩
  exact finish i (by omega)

private theorem deletion {A D : Finset (Finset ℕ)} (h0 : ∅ ∈ A) (hc : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A))
    (hs : ∀ F : Finset (Finset ℕ), F ⊂ A → ∅ ∈ F → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) → 2 ≤ F.card →
        ∃ i, 2 * (F.filter fun X => i ∉ X).card ≤ F.card) (ha : 4 ≤ A.card)
    (hd : ∀ S ∈ D, S ∈ A ∧ S ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = S → U = S ∨ V = S) (hp : 1 ≤ D.card) (ht : D.card ≤ 2) :
    ∃ i, 2 * ((A \ D).filter fun X => i ∉ X).card ≤ (A \ D).card := by
  have sub : D ⊆ A := fun S h => (hd S h).1
  have eq := card_sdiff_of_subset sub
  have hz : ∅ ∈ A \ D := mem_sdiff.mpr ⟨h0, fun h => (hd _ h).2.1 rfl⟩
  have hh : (∀ X ∈ (A \ D), ∀ Y ∈ (A \ D), X ∪ Y ∈ (A \ D)) := by
    intro X hx Y hy
    obtain ⟨hxa, hxd⟩ := mem_sdiff.mp hx
    obtain ⟨hya, hyd⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hc _ hxa _ hya, fun h => ?_⟩
    rcases (hd _ h).2.2 X hxa Y hya rfl with e | e
    · exact hxd (e.symm ▸ h)
    · exact hyd (e.symm ▸ h)
  exact hs (A \ D) (ssubset_iff_of_subset sdiff_subset |>.mpr (by
    obtain ⟨S, hS⟩ := card_pos.mp hp
    exact ⟨S, sub hS, fun h => (mem_sdiff.mp h).2 hS⟩)) hz hh (by omega)

private theorem pairLaw {A : Finset (Finset ℕ)} (h0 : ∅ ∈ A) (hc : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A))
    (hs : ∀ F : Finset (Finset ℕ), F ⊂ A → ∅ ∈ F → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) → 2 ≤ F.card →
        ∃ i, 2 * (F.filter fun X => i ∉ X).card ≤ F.card) (ha : 4 ≤ A.card) (bad : ∀ i, A.card < 2 * (A.filter fun X => i ∉ X).card)
    {S T : Finset ℕ} (hS : S ∈ A ∧ S ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = S → U = S ∨ V = S) (hT : T ∈ A ∧ T ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = T → U = T ∨ V = T) :
    ∃ i ∈ A.biUnion id, i ∉ S ∧ i ∉ T ∧ 2 * (A.filter fun X => i ∉ X).card = A.card + 1 := by
  obtain ⟨j, hj⟩ := deletion (D := {S}) h0 hc hs ha (by simpa) (by simp) (by simp)
  have subS : ({S} : Finset (Finset ℕ)) ⊆ A := singleton_subset_iff.mpr hS.1
  have single := combine subS j
  have sj : (({S} : Finset (Finset ℕ)).filter fun X => j ∉ X).card ≤ 1 := by
    simpa only [card_singleton] using card_filter_le ({S} : Finset (Finset ℕ)) (fun X : Finset ℕ => j ∉ X)
  rw [card_sdiff_of_subset subS, card_singleton] at hj
  have hj' := bad j
  let D : Finset (Finset ℕ) := {S, T}
  have hd : ∀ X ∈ D, X ∈ A ∧ X ≠ ∅ ∧ ∀ U ∈ A, ∀ V ∈ A, U ∪ V = X → U = X ∨ V = X := by
    intro X hx
    simp only [D, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  have sub : D ⊆ A := fun X h => (hd X h).1
  have lo : 1 ≤ D.card := card_pos.mpr ⟨S, mem_insert_self _ _⟩
  have hi : D.card ≤ 2 := by
    simpa using card_insert_le S ({T} : Finset (Finset ℕ))
  have eq := card_sdiff_of_subset sub
  obtain ⟨i, h⟩ := deletion h0 hc hs ha hd lo hi
  have hm : (D.filter fun X => i ∉ X).card ≤ D.card := card_filter_le _ _
  have hm' := combine sub i
  have hb := bad i
  have he : 2 * (A.filter fun X => i ∉ X).card = A.card + 1 := by omega
  have hf : D.filter (fun X => i ∉ X) = D :=
    eq_of_subset_of_card_le (filter_subset _ _) (show D.card ≤ (D.filter fun X => i ∉ X).card by omega)
  have miss (X) (hx : X ∈ D) : i ∉ X :=
    (mem_filter.mp (show X ∈ D.filter (fun Y => i ∉ Y) from hf.symm ▸ hx)).2
  refine ⟨i, ?_, miss S (mem_insert_self _ _), miss T (by simp [D]), he⟩
  by_contra hnot
  have hall : A.filter (fun X => i ∉ X) = A := filter_eq_self.mpr fun X hx hix =>
    hnot (mem_biUnion.mpr ⟨X, hx, hix⟩)
  rw [hall] at he
  omega

private theorem outside {A G : Finset (Finset ℕ)} (h0 : ∅ ∈ A) (ha : 4 ≤ A.card)
    (clA : (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A))
    (hs : ∀ F : Finset (Finset ℕ), F ⊂ A → ∅ ∈ F → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) → 2 ≤ F.card →
        ∃ i, 2 * (F.filter fun X => i ∉ X).card ≤ F.card) (bad : ∀ i, A.card < 2 * (A.filter fun X => i ∉ X).card)
    (hc : (G.powerset.image (fun D => D.biUnion id)) ⊆ A) (cover : A.biUnion id ⊆ G.biUnion id) (hg : 3 ≤ G.card)
    (count : (G.powerset.image (fun D => D.biUnion id)).card = 2 ^ G.card)
    (miss : ∀ i, ((G.powerset.image (fun D => D.biUnion id)).filter fun X => i ∉ X).card = 2 ^ (G.filter fun X => i ∉ X).card) :
    ∃ X ∈ A \ (G.powerset.image (fun D => D.biUnion id)), ∃ Y ∈ A \ (G.powerset.image (fun D => D.biUnion id)), X ∪ Y ∈ (G.powerset.image (fun D => D.biUnion id)) := by
  let B := A \ (G.powerset.image (fun D => D.biUnion id))
  have hz : ∅ ∈ (G.powerset.image (fun D => D.biUnion id)) :=
    mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), by simp⟩
  have h0b : ∅ ∉ B := fun h => (mem_sdiff.mp h).2 hz
  have card : A.card = B.card + 2 ^ G.card := by
    have e := card_sdiff_of_subset hc
    have l := card_le_card hc
    dsimp [B]
    omega
  have strong (i : ℕ) (hi : i ∈ A.biUnion id) : B.card < 2 * (B.filter fun X => i ∉ X).card := by
    obtain ⟨S, hS, his⟩ := mem_biUnion.mp (cover hi)
    have lt : (G.filter fun X => i ∉ X).card < G.card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨S, hS, fun h => (mem_filter.mp h).2 his⟩
    have hpow : 2 ^ ((G.filter fun X => i ∉ X).card + 1) ≤ (2 : ℕ) ^ G.card :=
      Nat.pow_le_pow_right (by decide) lt
    rw [pow_succ] at hpow
    have h := bad i
    rw [combine hc, miss, card] at h
    change B.card + 2 ^ G.card < 2 * ((B.filter fun X => i ∉ X).card + 2 ^ (G.filter fun X => i ∉ X).card) at h
    omega
  by_contra! hn
  have hb : (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) := by
    intro X hx Y hy
    exact mem_sdiff.mpr ⟨clA X (mem_sdiff.mp hx).1 Y (mem_sdiff.mp hy).1, hn X hx Y hy⟩
  have bpos : B.Nonempty := by
    by_contra h
    have hem := not_nonempty_iff_eq_empty.mp h
    have htwo : 1 < A.card := by omega
    obtain ⟨X, hx, Y, hy, hne⟩ := one_lt_card.mp htwo
    obtain ⟨S, hsA, hneS⟩ : ∃ S ∈ A, S ≠ ∅ := by
      by_cases hX : X = ∅
      · exact ⟨Y, hy, fun hY => hne (hX.trans hY.symm)⟩
      exact ⟨X, hx, hX⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hneS
    have h' := strong i (mem_biUnion.mpr ⟨S, hsA, hi⟩)
    simp [hem] at h'
  have hsub : insert ∅ B ⊆ A := insert_subset h0 sdiff_subset
  have sz : (insert ∅ B).card = B.card + 1 := card_insert_of_notMem h0b
  have pow : 2 ^ 3 ≤ (2 : ℕ) ^ G.card := Nat.pow_le_pow_right (by decide) hg
  have hlt : insert ∅ B ⊂ A := by
    refine ⟨hsub, fun h => ?_⟩
    have := card_le_card h
    omega
  have cl : (∀ X ∈ (insert ∅ B), ∀ Y ∈ (insert ∅ B), X ∪ Y ∈ (insert ∅ B)) := by
    intro X hx Y hy
    rcases mem_insert.mp hx with rfl | hx
    · simpa using hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [union_empty]
      exact mem_insert_of_mem hx
    exact mem_insert_of_mem (hb X hx Y hy)
  have pos := card_pos.mpr bpos
  obtain ⟨i, hi⟩ := hs _ hlt (mem_insert_self _ _) cl (by omega)
  have eq : ((insert ∅ B).filter fun X => i ∉ X).card = (B.filter fun X => i ∉ X).card + 1 := by
    rw [filter_insert, if_pos (notMem_empty i), card_insert_of_notMem]
    exact fun h => h0b (mem_filter.mp h).1
  have act : i ∈ A.biUnion id := by
    by_contra h
    have he : B.filter (fun X => i ∉ X) = B := filter_eq_self.mpr
      fun X hx hiX => h (mem_biUnion.mpr ⟨X, (mem_sdiff.mp hx).1, hiX⟩)
    have hm : (B.filter fun X => i ∉ X).card = B.card := congrArg Finset.card he
    omega
  have := strong i act
  omega

/-- With three generators the eight cube members omit each active point at most four times. -/
def H1 : Prop :=
  ∀ G B : Finset (Finset ℕ), G.card = 3 →
  (let C := G.powerset.image (fun D => D.biUnion id)
    let A := B ∪ C
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧ Disjoint B C ∧
    (∀ S ∈ G, S ∈ A ∧ S ≠ ∅ ∧ ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y = S → X = S ∨ Y = S) ∧
    (∀ S ∈ G, ∃ i ∈ S, ∀ T ∈ G, i ∈ T → S = T) ∧
    B.biUnion id ⊆ G.biUnion id ∧
    (∀ S ∈ G, ∀ T ∈ G, ∃ i ∈ G.biUnion id,
      i ∉ S ∧ i ∉ T ∧ 2 * (A.filter fun X => i ∉ X).card = A.card + 1) ∧
    (∃ X ∈ B, ∃ Y ∈ B, X ∪ Y ∈ C)) →
    ∃ i : ℕ, 2 * ((B.filter fun X => i ∉ X).card + 2 ^ (G.filter fun X => i ∉ X).card) ≤ B.card + 8

/-- For larger covers, balance the omissions outside the cube against the exact
contribution from subfamilies of the generators missing the point. -/
def H2 : Prop :=
  ∀ G B : Finset (Finset ℕ), 4 ≤ G.card →
  (let C := G.powerset.image (fun D => D.biUnion id)
    let A := B ∪ C
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧ Disjoint B C ∧
    (∀ S ∈ G, S ∈ A ∧ S ≠ ∅ ∧ ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y = S → X = S ∨ Y = S) ∧
    (∀ S ∈ G, ∃ i ∈ S, ∀ T ∈ G, i ∈ T → S = T) ∧
    B.biUnion id ⊆ G.biUnion id ∧
    (∀ S ∈ G, ∀ T ∈ G, ∃ i ∈ G.biUnion id,
      i ∉ S ∧ i ∉ T ∧ 2 * (A.filter fun X => i ∉ X).card = A.card + 1) ∧
    (∃ X ∈ B, ∃ Y ∈ B, X ∪ Y ∈ C)) →
    ∃ i : ℕ, 2 * ((B.filter fun X => i ∉ X).card + 2 ^ (G.filter fun X => i ∉ X).card) ≤ B.card + 2 ^ G.card

theorem balance (h₁ : H1) (h₂ : H2) (A : Finset (Finset ℕ)) :
    ∅ ∈ A → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → 2 ≤ A.card → ∃ i, 2 * (A.filter fun X => i ∉ X).card ≤ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro h0 hc ha
    by_cases hsmall : A.card ≤ 3
    · exact small h0 hc ha hsmall
    have ha' : 4 ≤ A.card := by omega
    by_contra! bad
    obtain ⟨G, gen, cover, priv⟩ := getCover A
    have pair : ∀ S ∈ G, ∀ T ∈ G, ∃ i ∈ G.biUnion id,
        i ∉ S ∧ i ∉ T ∧ 2 * (A.filter fun X => i ∉ X).card = A.card + 1 := by
      intro S hS T hT
      obtain ⟨i, hi, he⟩ := pairLaw h0 hc ih ha' bad (gen S hS) (gen T hT)
      exact ⟨i, cover hi, he⟩
    have rank : 3 ≤ G.card := by
      by_contra! lt
      rcases show G.card = 0 ∨ G.card = 1 ∨ G.card = 2 by omega with e | e | e
      · have emp := card_eq_zero.mp e
        have sub : A ⊆ {∅} := by
          intro S hS
          have h : S ⊆ G.biUnion id := fun i hi => cover (mem_biUnion.mpr ⟨S, hS, hi⟩)
          simpa [emp] using h
        have l := card_le_card sub
        rw [card_singleton] at l
        omega
      · obtain ⟨S, rfl⟩ := card_eq_one.mp e
        obtain ⟨i, hi, hS, _⟩ := pair S (by simp) S (by simp)
        exact hS (by simpa using hi)
      · obtain ⟨S, T, _, rfl⟩ := card_eq_two.mp e
        obtain ⟨i, hi, hS, hT, _⟩ := pair S (by simp) T (by simp)
        simp [hS, hT] at hi
    have sub : (G.powerset.image (fun D => D.biUnion id)) ⊆ A := by
      intro X hx
      obtain ⟨D, hd, rfl⟩ := mem_image.mp hx
      exact unionMem h0 hc D fun S hs => (gen _ (mem_powerset.mp hd hs)).1
    obtain ⟨count, miss⟩ := cubeCounts priv
    let B := A \ (G.powerset.image (fun D => D.biUnion id))
    have eq : B ∪ (G.powerset.image (fun D => D.biUnion id)) = A := sdiff_union_of_subset sub
    have config : (let C := G.powerset.image (fun D => D.biUnion id)
        let A := B ∪ C
        (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) ∧ Disjoint B C ∧
        (∀ S ∈ G, S ∈ A ∧ S ≠ ∅ ∧ ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y = S → X = S ∨ Y = S) ∧
        (∀ S ∈ G, ∃ i ∈ S, ∀ T ∈ G, i ∈ T → S = T) ∧
        B.biUnion id ⊆ G.biUnion id ∧
        (∀ S ∈ G, ∀ T ∈ G, ∃ i ∈ G.biUnion id,
          i ∉ S ∧ i ∉ T ∧ 2 * (A.filter fun X => i ∉ X).card = A.card + 1) ∧
        (∃ X ∈ B, ∃ Y ∈ B, X ∪ Y ∈ C)) := by
      dsimp only
      rw [eq]
      exact ⟨hc, disjoint_sdiff.symm, gen, priv,
        (biUnion_subset_biUnion_of_subset_left id sdiff_subset).trans cover,
        pair, outside h0 ha' hc ih bad sub cover rank count miss⟩
    obtain ⟨i, hi⟩ : ∃ i, 2 * ((B.filter fun X => i ∉ X).card + 2 ^ (G.filter fun X => i ∉ X).card) ≤ B.card + 2 ^ G.card := by
      rcases rank.eq_or_lt with e | l
      · simpa only [← e, show (2 : ℕ) ^ 3 = 8 by decide] using h₁ G B e.symm config
      · exact h₂ G B l config
    have e : A.card = B.card + 2 ^ G.card := by
      have h := card_sdiff_of_subset sub
      have h' := card_le_card sub
      dsimp [B]
      omega
    apply (bad i).not_ge
    rw [combine sub, miss, e]
    exact hi

theorem main : H1 → H2 → OMA.R_Constant6a_c6a_eq_half_R1_H2_R1.H2 := by
  intro h₁ h₂ A h0 ha hc
  obtain ⟨i, hi⟩ := balance h₁ h₂ A h0 hc (by omega)
  refine ⟨i, ?_⟩
  have := card_filter_add_card_filter_not (s := A) (fun X => i ∈ X)
  omega

end OMA.R_Constant6a_c6a_eq_half_R1_H2_R1_H2_R1
