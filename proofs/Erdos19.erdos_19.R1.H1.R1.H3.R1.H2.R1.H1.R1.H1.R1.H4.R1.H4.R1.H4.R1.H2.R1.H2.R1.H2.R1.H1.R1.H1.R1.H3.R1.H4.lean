import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists

/-! Close the inside star with five off-star triples through its free point. -/
namespace E19H3SmallTables
private def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

end E19H3SmallTables
namespace E19H3SmallCases
open E19H3SmallTables
lemma zipAll_exists {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β)
    (h : zipAll f as bs = true) {a : α} (ha : a ∈ as) : ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => cases ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [zipAll] at h
    | cons y ys =>
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨y, h.1⟩
      · exact ih ys h.2 hmem

end E19H3SmallCases
section
/- Label an outside degree-five star by its center, five pairs, and two unused points. -/

open Finset
open scoped Classical

namespace E19StarNormalize

private abbrev Block := Finset (Fin 13)
private abbrev Coordinates := Unit ⊕ ((Fin 5 × Fin 2) ⊕ Fin 2)

private def point : Coordinates → Fin 13
  | .inl _ => 0
  | .inr (.inl (i,j)) => ⟨1+2*i.val+j.val,by omega⟩
  | .inr (.inr i) => ⟨11+i.val,by omega⟩

theorem point_injective : Function.Injective point := by
  intro x y h
  have hh := congrArg Fin.val h
  cases x with
  | inl u =>
    cases y with
    | inl w => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr y =>
      cases y with
      | inl a =>
        change 0 = 1+2*a.1.val+a.2.val at hh
        omega
      | inr i =>
        change 0 = 11+i.val at hh
        omega
  | inr x =>
    cases x with
    | inl a =>
      cases y with
      | inl _ =>
        change 1+2*a.1.val+a.2.val = 0 at hh
        omega
      | inr y =>
        cases y with
        | inl b =>
          change 1+2*a.1.val+a.2.val = 1+2*b.1.val+b.2.val at hh
          have ha := a.2.isLt
          have hb := b.2.isLt
          have hj : a.1 = b.1 := Fin.ext (by omega)
          have hk : a.2 = b.2 := Fin.ext (by omega)
          exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext hj hk)
        | inr j =>
          change 1+2*a.1.val+a.2.val = 11+j.val at hh
          have ha := a.1.isLt
          have hb := a.2.isLt
          omega
    | inr i =>
      cases y with
      | inl _ =>
        change 11+i.val = 0 at hh
        omega
      | inr y =>
        cases y with
        | inl b =>
          change 11+i.val = 1+2*b.1.val+b.2.val at hh
          have ha := b.1.isLt
          have hb := b.2.isLt
          omega
        | inr j =>
          change 11+i.val = 11+j.val at hh
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

private noncomputable def coord : Coordinates ≃ Fin 13 :=
  Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr ⟨point_injective,by decide⟩)

private def petal (i : Fin 5) : Block := {0, point (.inr (.inl (i,0))),point (.inr (.inl (i,1)))}

set_option maxHeartbeats 1500000 in
theorem label (S : Finset Block) (v : Fin 13) (h5 : S.card = 5)
    (hu : (S.biUnion id).card = 11)
    (hS : ∀ A ∈ S, A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13, e 0 = v ∧ S = univ.image (fun i => (petal i).image e) := by
  let p : Fin 5 ≃ ↑S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h5])).symm
  let tail (i : Fin 5) := (p i).1.erase v
  have htail (i : Fin 5) : (tail i).card = 2 := by
    rw [show tail i = (p i).1.erase v from rfl,card_erase_of_mem (hS _ (p i).2).2,(hS _ (p i).2).1]
  let pair (i : Fin 5) : Fin 2 ≃ ↑(tail i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,htail])).symm
  let W := (univ : Finset (Fin 13)) \ S.biUnion id
  have hW : W.card = 2 := by simp [W,card_sdiff_of_subset (subset_univ (S.biUnion id)),hu]
  let rest : Fin 2 ≃ ↑W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hW])).symm
  have hv : v ∈ S.biUnion id :=
    mem_biUnion.mpr ⟨(p 0).1,(p 0).2,(hS _ (p 0).2).2⟩
  have hpart (i : Fin 5) (j : Fin 2) : (pair i j).1 ∈ (p i).1 :=
    (mem_erase.mp (pair i j).2).2
  have hnot (i : Fin 5) (j : Fin 2) : (pair i j).1 ≠ v :=
    (mem_erase.mp (pair i j).2).1
  have hU (i : Fin 5) (j : Fin 2) : (pair i j).1 ∈ S.biUnion id :=
    mem_biUnion.mpr ⟨(p i).1,(p i).2,hpart i j⟩
  have hrest (i : Fin 2) : (rest i).1 ∉ S.biUnion id := (mem_sdiff.mp (rest i).2).2
  let f : Coordinates → Fin 13
    | .inl _ => v
    | .inr (.inl (i,j)) => (pair i j).1
    | .inr (.inr i) => (rest i).1
  have hf : Function.Injective f := by
    intro x y he
    rcases x with a | (⟨i,j⟩ | a) <;> rcases y with c | (⟨k,t⟩ | c)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact False.elim (hnot k t he.symm)
    · change v = (rest c).1 at he
      exact False.elim (hrest c (he ▸ hv))
    · exact False.elim (hnot i j he)
    · by_cases hik : i = k
      · subst k
        have hjt := (pair i).injective (Subtype.ext he)
        subst t
        rfl
      · have hne : (p i).1 ≠ (p k).1 := fun h => hik (p.injective (Subtype.ext h))
        change (pair i j).1 = (pair k t).1 at he
        have hI : ({v,(pair i j).1} : Block) ⊆ (p i).1 ∩ (p k).1 :=
          insert_subset (mem_inter.mpr ⟨(hS _ (p i).2).2,(hS _ (p k).2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpart i j,he.symm ▸ hpart k t⟩))
        have hle := (card_le_card hI).trans (hlin _ (p i).2 _ (p k).2 hne)
        rw [card_pair (hnot i j).symm] at hle
        omega
    · change (pair i j).1 = (rest c).1 at he
      exact False.elim (hrest c (he ▸ hU i j))
    · change (rest a).1 = v at he
      exact False.elim (hrest a (he.symm ▸ hv))
    · change (rest a).1 = (pair k t).1 at he
      exact False.elim (hrest a (he.symm ▸ hU k t))
    · exact congrArg (Sum.inr ∘ Sum.inr) (rest.injective (Subtype.ext he))
  let e := coord.symm.trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by decide⟩))
  have he (x : Coordinates) : e (point x) = f x :=
    congrArg (fun x => f x) (coord.symm_apply_apply x)
  have hcenter : e 0 = v := he (.inl ())
  have hblock (i : Fin 5) : (petal i).image e = (p i).1 := by
    have hset : (petal i).image e = {v,(pair i 0).1,(pair i 1).1} := by
      simp only [petal,image_insert,image_singleton,hcenter,he,f]
    rw [hset]
    apply eq_of_subset_of_card_le
    · exact insert_subset (hS _ (p i).2).2
        (insert_subset (hpart i 0) (singleton_subset_iff.mpr (hpart i 1)))
    · have hne : (pair i 0).1 ≠ (pair i 1).1 := fun h =>
        (by decide : (0 : Fin 2) ≠ 1) ((pair i).injective (Subtype.ext h))
      rw [(hS _ (p i).2).1,card_insert_of_notMem,card_pair hne]
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨(hnot i 0).symm,(hnot i 1).symm⟩
  refine ⟨e,hcenter,?_⟩
  ext A
  simp only [mem_image,mem_univ,true_and,hblock]
  exact ⟨fun h => ⟨p.symm ⟨A,h⟩,congrArg Subtype.val (p.apply_symm_apply ⟨A,h⟩)⟩,
    fun ⟨i,hi⟩ => hi ▸ (p i).2⟩

end E19StarNormalize
end
section
/- Normalize an inside star by temporarily removing one point of its four-set. -/

open Finset
open scoped Classical
open E19StarNormalize

namespace E19StarInsideNormalize

private def freePoint (i : Fin 2) : Fin 13 := point (.inr (.inr i))

set_option maxHeartbeats 1300000 in
theorem normalize
    (S : Finset Block) (v : Fin 13) (hS5 : S.card = 5) (hspan : (S.biUnion id).card = 12)
    (b : Block) (hb : b ∈ S) (hb4 : b.card = 4) (hvb : v ∈ b)
    (hS : ∀ A ∈ S, A ≠ b → A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (e : Fin 13 ≃ Fin 13) (i : Fin 5) (j : Fin 2),
      e 0 = v ∧
      b = insert (e (freePoint j)) ((petal i).image e) ∧
      S.erase b = ((univ : Finset (Fin 5)).erase i).image (fun k => (petal k).image e) := by
  have htail : (b.erase v).card = 3 := by rw [card_erase_of_mem hvb,hb4]
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [htail]; decide : 0 < (b.erase v).card)
  obtain ⟨hxv,hxb⟩ := mem_erase.mp hx
  let B := b.erase x
  let U := S.erase b
  let T := insert B U
  have hB3 : B.card = 3 := by rw [show B = b.erase x from rfl,card_erase_of_mem hxb,hb4]
  have hvB : v ∈ B := mem_erase.mpr ⟨hxv.symm,hvb⟩
  have hU (A : Block) (hA : A ∈ U) : A ∈ S ∧ A ≠ b := (mem_erase.mp hA).symm
  have hxU (A : Block) (hA : A ∈ U) : x ∉ A := by
    intro hxA
    obtain ⟨hAS,hne⟩ := hU A hA
    have htwo : ({x,v} : Block) ⊆ A ∩ b :=
      insert_subset (mem_inter.mpr ⟨hxA,hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hS A hAS hne).2,hvb⟩))
    have hh := (card_le_card htwo).trans (hlin A hAS b hb hne)
    rw [card_pair hxv] at hh
    omega
  have hBU : B ∉ U := by
    intro h
    obtain ⟨hBS,hne⟩ := hU B h
    have hsub : B ⊆ b := erase_subset _ _
    have hcard := hlin B hBS b hb hne
    rw [inter_eq_left.mpr hsub,hB3] at hcard
    omega
  have hT5 : T.card = 5 := by
    change (insert B (S.erase b)).card = 5
    rw [card_insert_of_notMem hBU,card_erase_of_mem hb,hS5]
  have hT (A : Block) (hA : A ∈ T) : A.card = 3 ∧ v ∈ A := by
    rcases mem_insert.mp hA with rfl | hU'
    · exact ⟨hB3,hvB⟩
    · exact hS A (hU A hU').1 (hU A hU').2
  have hlinT (A : Block) (hA : A ∈ T) (C : Block) (hC : C ∈ T) (hne : A ≠ C) :
      (A ∩ C).card ≤ 1 := by
    rcases mem_insert.mp hA with rfl | hAU
    · have hCU := (mem_insert.mp hC).resolve_left (Ne.symm hne)
      exact (card_le_card (inter_subset_inter (erase_subset x b) subset_rfl)).trans
        (hlin b hb C (hU C hCU).1 (hU C hCU).2.symm)
    · rcases mem_insert.mp hC with rfl | hCU
      · exact (card_le_card (inter_subset_inter subset_rfl (erase_subset x b))).trans
          (hlin A (hU A hAU).1 b hb (hU A hAU).2)
      · exact hlin A (hU A hAU).1 C (hU C hCU).1 hne
  have hxSpan : x ∈ S.biUnion id := mem_biUnion.mpr ⟨b,hb,hxb⟩
  have hTspan : T.biUnion id = (S.biUnion id).erase x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      rcases mem_insert.mp hA with rfl | hAU
      · obtain ⟨hyx,hyb⟩ := mem_erase.mp hyA
        exact mem_erase.mpr ⟨hyx,mem_biUnion.mpr ⟨b,hb,hyb⟩⟩
      · exact mem_erase.mpr ⟨fun he => hxU A hAU (he ▸ hyA),
          mem_biUnion.mpr ⟨A,(hU A hAU).1,hyA⟩⟩
    · rintro hy
      obtain ⟨hyx,hy⟩ := mem_erase.mp hy
      obtain ⟨A,hAS,hyA⟩ := mem_biUnion.mp hy
      by_cases hAb : A = b
      · subst A
        exact mem_biUnion.mpr ⟨B,mem_insert_self _ _,mem_erase.mpr ⟨hyx,hyA⟩⟩
      · exact mem_biUnion.mpr ⟨A,mem_insert_of_mem (mem_erase.mpr ⟨hAb,hAS⟩),hyA⟩
  have hT11 : (T.biUnion id).card = 11 := by rw [hTspan,card_erase_of_mem hxSpan,hspan]
  obtain ⟨e,he0,heT⟩ := E19StarNormalize.label T v hT5 hT11 hT hlinT
  let f (k : Fin 5) := (petal k).image e
  obtain ⟨i,_,hi⟩ : ∃ i ∈ (univ : Finset (Fin 5)), f i = B :=
    mem_image.mp (heT ▸ mem_insert_self B U)
  have hxfree : ∃ j, e (freePoint j) = x := by
    have hnot : x ∉ T.biUnion id := by rw [hTspan]; exact notMem_erase _ _
    obtain ⟨c,hc⟩ := coord.surjective (e.symm x)
    have hx' : e (point c) = x := by
      change e (coord c) = x
      rw [hc,e.apply_symm_apply]
    rcases c with u | (⟨k,t⟩ | j)
    · exact False.elim (hxv (hx'.symm.trans he0))
    · have hmem : point (.inr (.inl (k,t))) ∈ petal k := by
        fin_cases t <;> simp [petal]
      have hfk : f k ∈ T := by rw [heT]; exact mem_image_of_mem _ (mem_univ k)
      exact False.elim (hnot (mem_biUnion.mpr ⟨f k,hfk,hx' ▸ mem_image_of_mem e hmem⟩))
    · exact ⟨j,hx'⟩
  obtain ⟨j,hj⟩ := hxfree
  refine ⟨e,i,j,he0,?_ ,?_⟩
  · change b = insert (e (freePoint j)) (f i)
    rw [hj,hi]
    exact (insert_erase hxb).symm
  · have hf : Function.Injective f := by
      intro k l h
      have hp : petal k = petal l := image_inj e.injective |>.mp h
      have hk : point (.inr (.inl (k,0))) ∈ petal l := hp ▸ (by simp [petal])
      rcases mem_insert.mp hk with hz | hk
      · have hz' : (Sum.inr (.inl (k,0)) : Coordinates) = Sum.inl () := point_injective hz
        cases hz'
      · rcases mem_insert.mp hk with he | he
        · simpa using point_injective he
        · have hh := point_injective (mem_singleton.mp he)
          simp at hh
    have herase : T.erase B = U := by simp [T,hBU]
    have heT' : T = univ.image f := heT
    change U = ((univ : Finset (Fin 5)).erase i).image f
    rw [← herase,heT',← hi]
    exact (Finset.image_erase hf _ _).symm

end E19StarInsideNormalize
end
section
/- Choose fixed coordinates for the unique four-set and the four inside-star triples. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideNormalize

namespace E19StarInsideCanon

private def base : Block := insert (freePoint 0) (petal 0)

private def petals : Finset Block := ((univ : Finset (Fin 5)).erase 0).image petal

private noncomputable def permute (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) : Fin 13 ≃ Fin 13 :=
  coord.symm.trans ((Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (Equiv.prodCongr s (Equiv.refl (Fin 2))) t)).trans coord)

private theorem permute_center (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) :
    permute s t 0 = 0 := by
  change permute s t (coord (.inl ())) = coord (.inl ())
  simp [permute]

private theorem permute_free (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (j : Fin 2) :
    permute s t (freePoint j) = freePoint (t j) := by
  change permute s t (coord (.inr (.inr j))) = coord (.inr (.inr (t j)))
  simp [permute]

private theorem permute_pair (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (i : Fin 5) (j : Fin 2) :
    permute s t (point (.inr (.inl (i,j)))) = point (.inr (.inl (s i,j))) := by
  change permute s t (coord (.inr (.inl (i,j)))) = coord (.inr (.inl (s i,j)))
  simp [permute]

private theorem permute_petal (s : Fin 5 ≃ Fin 5) (t : Fin 2 ≃ Fin 2) (i : Fin 5) :
    (petal i).image (permute s t) = petal (s i) := by
  simp only [petal,image_insert,image_singleton,permute_center,permute_pair]

theorem canonical
    (S : Finset Block) (v : Fin 13) (hS5 : S.card = 5) (hspan : (S.biUnion id).card = 12)
    (b : Block) (hb : b ∈ S) (hb4 : b.card = 4) (hvb : v ∈ b)
    (hS : ∀ A ∈ S, A ≠ b → A.card = 3 ∧ v ∈ A)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13, e 0 = v ∧ base.image e = b ∧
      petals.image (Finset.image e) = S.erase b := by
  obtain ⟨e,i,j,he0,hb',hS'⟩ := normalize S v hS5 hspan b hb hb4 hvb hS hlin
  let s := Equiv.swap 0 i
  let t := Equiv.swap 0 j
  let p := permute s t
  have hs0 : s 0 = i := Equiv.swap_apply_left _ _
  have ht0 : t 0 = j := Equiv.swap_apply_left _ _
  let f := p.trans e
  have hf : (Finset.image f : Block → Block) = Finset.image e ∘ Finset.image p := by
    funext A
    change A.image (fun x => e (p x)) = (A.image p).image e
    rw [image_image]
    rfl
  refine ⟨f,?_,?_,?_⟩
  · change e (p 0) = v
    rw [show p 0 = 0 from permute_center _ _,he0]
  · rw [hf,Function.comp_apply]
    have hbp : base.image p = insert (freePoint j) (petal i) := by
      simp only [base,p,image_insert,permute_free,permute_petal,hs0,ht0]
    rw [hbp,image_insert,← hb']
  · rw [hf,← image_image,hS']
    have hpe : petals.image (Finset.image p) = ((univ : Finset (Fin 5)).erase i).image petal := by
      rw [petals,image_image]
      have hmap : Finset.image p ∘ petal = petal ∘ s := by
        funext k
        exact permute_petal s t k
      rw [hmap,← image_image,Finset.image_erase s.injective]
      rw [image_univ_of_surjective s.surjective,hs0]
    rw [hpe,image_image]
    rfl

end E19StarInsideCanon
end
section
namespace E19StarOutsidePermutations
private def label (code : Nat) (i : Fin 13) : Fin 13 :=
  Fin.ofNat (n := 13) ((code >>> (4*i.val)) % 16)

end E19StarOutsidePermutations
end
section
/- Test intersections of encoded blocks during the exact layout search. -/

open Finset

namespace E19H3Case5BitPartition

private abbrev Block := Finset (Fin 13)

private def blockPoints (A : Block) : List (Fin 13) :=
  (List.finRange 13).filter (fun i => decide (i ∈ A))

private def encodePoints : List (Fin 13) → Nat
  | [] => 0
  | i :: tail => (2 ^ i.val) ||| encodePoints tail

private def encodeBlock (A : Block) : Nat := encodePoints (blockPoints A)

private theorem testBit_encodePoints (l : List (Fin 13)) (n : Nat) :
    (encodePoints l).testBit n = decide (∃ v ∈ l, v.val = n) := by
  induction l with
  | nil => simp [encodePoints]
  | cons v l ih =>
    simp [encodePoints, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons,
      or_and_right, exists_or]

private theorem mem_blockPoints (v : Fin 13) (A : Block) : v ∈ blockPoints A ↔ v ∈ A := by
  simp [blockPoints]

private theorem testBit_encodeBlock (A : Block) (n : Nat) :
    (encodeBlock A).testBit n = decide (∃ v ∈ A, v.val = n) := by
  simp only [encodeBlock, testBit_encodePoints, mem_blockPoints]

private theorem encodeBlock_inter (A B : Block) : encodeBlock A &&& encodeBlock B = encodeBlock (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, testBit_encodeBlock, testBit_encodeBlock, testBit_encodeBlock, ← Bool.decide_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨v,hv,hvi⟩,⟨w,hw,hwi⟩⟩
    have hx : v = w := Fin.ext (hvi.trans hwi.symm)
    exact ⟨v,mem_inter.mpr ⟨hv,hx.symm ▸ hw⟩,hvi⟩
  · rintro ⟨v,hv,hi⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact ⟨⟨v,ha,hi⟩,⟨v,hb,hi⟩⟩

private def compatible (a b : Nat) : Bool :=
  let common := a &&& b
  (common &&& (common-1)) == 0

theorem compatible_of_linear (A B : Block) (h : (A ∩ B).card ≤ 1) :
    compatible (encodeBlock A) (encodeBlock B) = true := by
  unfold compatible
  rw [encodeBlock_inter]
  apply beq_iff_eq.mpr
  have hsize : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 := by omega
  rcases hsize with h0 | h1
  · rw [card_eq_zero.mp h0]
    decide
  · obtain ⟨v,hv⟩ := card_eq_one.mp h1
    have hv' : encodeBlock {v} = 2 ^ v.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_encodeBlock, Nat.testBit_two_pow]
    rw [hv,hv']
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : v.val = i
    · simp [hi]
    · simp [hi]

private theorem filter_blockPoints (A S : Block) (hsub : A ⊆ S) :
    (blockPoints S).filter (fun v => decide (v ∈ A)) = blockPoints A := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  rw [← Bool.decide_and]
  congr 1
  exact propext ⟨And.left, fun h => ⟨h,hsub h⟩⟩

private theorem blockPoints_card (A : Block) : (blockPoints A).length = A.card := by
  have he : (blockPoints A).toFinset = A := by
    ext v
    simp only [List.mem_toFinset, mem_blockPoints]
  have hn : (blockPoints A).Nodup := (List.nodup_finRange 13).filter _
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

private theorem filter_difference (A S : Block) :
    (blockPoints S).filter (fun v => !(List.contains (blockPoints A) v)) = blockPoints (S \ A) := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h : (List.finRange 13 |>.filter fun i => decide (i ∈ A)).contains v = decide (v ∈ A) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [h]
  by_cases ha : v ∈ A <;> by_cases hs : v ∈ S <;> simp [ha,hs,mem_sdiff]

private def bitSplits (used : List Nat) (support : List (Fin 13)) : List (Nat × Nat) :=
  (support.sublistsLen 3).filterMap fun A =>
    let B := support.filter fun v => !A.contains v
    let a := encodePoints A
    let b := encodePoints B
    if used.all (fun x => compatible x a && compatible x b) then some (a,b) else none

theorem bitSplits_of_split (used : List Block) (S A B : Block)
    (hsub : A ⊆ S) (hA : A.card = 3) (hB : S \ A = B)
    (hlin : ∀ X ∈ used, (X ∩ A).card ≤ 1 ∧ (X ∩ B).card ≤ 1) :
    (encodeBlock A, encodeBlock B) ∈ bitSplits (used.map encodeBlock) (blockPoints S) := by
  have hsublist : List.Sublist (blockPoints A) (blockPoints S) := by
    rw [← filter_blockPoints _ _ hsub]
    exact List.filter_sublist
  have hmem : blockPoints A ∈ (blockPoints S).sublistsLen 3 :=
    List.mem_sublistsLen.mpr ⟨hsublist, (blockPoints_card A).trans hA⟩
  apply List.mem_filterMap.mpr
  refine ⟨blockPoints A,hmem,?_⟩
  simp only [filter_difference, hB]
  have hall : (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    exact Bool.and_eq_true_iff.mpr
      ⟨compatible_of_linear _ _ (hlin X hX).1, compatible_of_linear _ _ (hlin X hX).2⟩
  change (if (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B))
      then some (encodeBlock A,encodeBlock B) else none) = some (encodeBlock A,encodeBlock B)
  rw [if_pos hall]

end E19H3Case5BitPartition
end
section
/- Enumerate linear partitions of paired triple colors, up to block order. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition

namespace E19TwelvePartition

theorem point_test (B : Block) (v : Fin 13) :
    (encodeBlock B).testBit v.val = decide (v ∈ B) := by
  have he (ps : List (Fin 13)) :
      (encodePoints ps).testBit v.val = decide (v ∈ ps) := by
    induction ps with
    | nil => simp [encodePoints]
    | cons p ps ih =>
      simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,Fin.ext_iff,eq_comm]
  rw [encodeBlock,he]
  simp [blockPoints]

private def pairs (used : List Nat) (S : Block) : List (Nat × Nat) :=
  (bitSplits used (blockPoints S)).filter fun (a,_) =>
    match (blockPoints S).head? with
    | some v => a.testBit v.val
    | none => false

private def partitions (used : List Nat) : List Block → List (List Nat)
  | [] => [used]
  | S :: tail => (pairs used S).flatMap fun (a,b) =>
      partitions (used ++ [a,b]) tail

private structure Split where
  first : Block
  second : Block
  firstThree : first.card = 3
  secondThree : second.card = 3
  disjoint : Disjoint first second

private def Split.support (s : Split) : Block := s.first ∪ s.second

private def Split.blocks (s : Split) : List Block := [s.first,s.second]

private theorem pair_mem (used : List Block) (s : Split)
    (v : Fin 13) (hv : (blockPoints s.support).head? = some v) (hvA : v ∈ s.first)
    (hl : ∀ X ∈ used, (X ∩ s.first).card ≤ 1 ∧ (X ∩ s.second).card ≤ 1) :
    (encodeBlock s.first,encodeBlock s.second) ∈ pairs (used.map encodeBlock) s.support := by
  have hd : s.support \ s.first = s.second := by
    ext x
    simp only [Split.support,mem_sdiff,mem_union]
    exact ⟨fun ⟨h,hn⟩ => h.resolve_left hn,
      fun h => ⟨Or.inr h,fun ha => disjoint_left.mp s.disjoint ha h⟩⟩
  have hm := bitSplits_of_split used s.support s.first s.second
    (show s.first ⊆ s.support from subset_union_left) s.firstThree hd hl
  exact List.mem_filter.mpr ⟨hm,by simp [hv,point_test,hvA]⟩

set_option maxHeartbeats 1200000 in
theorem partitions_complete (ss : List Split) (used : List Block)
    (hlin : (used ++ ss.flatMap Split.blocks).Pairwise (fun X Y => (X ∩ Y).card ≤ 1)) :
    ∃ blocks : List Block, blocks.Perm (used ++ ss.flatMap Split.blocks) ∧
      blocks.map encodeBlock ∈ partitions (used.map encodeBlock) (ss.map Split.support) := by
  induction ss generalizing used with
  | nil =>
    exact ⟨used,by simp,by simp [partitions]⟩
  | cons s ss ih =>
    let tail := ss.flatMap Split.blocks
    have hfull : (used ++ s.first :: s.second :: tail).Pairwise
        (fun X Y => (X ∩ Y).card ≤ 1) := hlin
    have hswap : (used ++ s.second :: s.first :: tail).Perm
        (used ++ s.first :: s.second :: tail) :=
      (List.Perm.swap s.first s.second tail).append_left used
    have hrev := hswap.symm.pairwise hfull (fun {_ _} h => by simpa [inter_comm] using h)
    have hpoint : ∃ v, (blockPoints s.support).head? = some v ∧ v ∈ s.support := by
      cases he : (blockPoints s.support).head? with
      | none =>
        have he' := List.head?_eq_none_iff.mp he
        obtain ⟨v,hv⟩ := card_pos.mp (by rw [s.firstThree]; decide : 0 < s.first.card)
        have hmem : v ∈ blockPoints s.support := by simp [blockPoints,Split.support,hv]
        rw [he'] at hmem
        exact False.elim (List.not_mem_nil hmem)
      | some v =>
        have hmem := List.mem_of_mem_head? (show v ∈ (blockPoints s.support).head?
          from he ▸ Option.mem_def.mpr rfl)
        exact ⟨v,rfl,by simpa [blockPoints] using hmem⟩
    obtain ⟨v,hv0,hv⟩ := hpoint
    rcases mem_union.mp hv with hvA | hvB
    · have hl (X : Block) (hX : X ∈ used) :
          (X ∩ s.first).card ≤ 1 ∧ (X ∩ s.second).card ≤ 1 := by
        have hh := (List.pairwise_append.mp hfull).2.2
        exact ⟨hh X hX _ (by simp),hh X hX _ (by simp)⟩
      obtain ⟨blocks,hperm,hmem⟩ := ih (used ++ [s.first,s.second])
        (by simpa [tail,List.append_assoc] using hfull)
      refine ⟨blocks,by simpa [tail,Split.blocks,List.append_assoc] using hperm,?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨_,pair_mem used s v hv0 hvA hl,by simpa only [List.map_append,List.map_cons,List.map_nil] using hmem⟩
    · let t : Split := ⟨s.second,s.first,s.secondThree,s.firstThree,s.disjoint.symm⟩
      have ht : t.support = s.support := union_comm _ _
      have htv : (blockPoints t.support).head? = some v := ht.symm ▸ hv0
      have hl (X : Block) (hX : X ∈ used) :
          (X ∩ t.first).card ≤ 1 ∧ (X ∩ t.second).card ≤ 1 := by
        have hh := (List.pairwise_append.mp hrev).2.2
        exact ⟨hh X hX _ (by simp [t]),hh X hX _ (by simp [t])⟩
      obtain ⟨blocks,hperm,hmem⟩ := ih (used ++ [t.first,t.second])
        (by simpa [t,tail,List.append_assoc] using hrev)
      have hs : blocks.Perm (used ++ s.second :: s.first :: tail) := by
        simpa [t,tail,List.append_assoc] using hperm
      refine ⟨blocks,hs.trans hswap,?_⟩
      apply List.mem_flatMap.mpr
      have hp := pair_mem used t v htv hvB hl
      rw [ht] at hp
      exact ⟨_,hp,by simpa only [List.map_append,List.map_cons,List.map_nil] using hmem⟩

end E19TwelvePartition
end
section
/- A packed layout key preserves the order and contents of its block masks. -/

open E19H3Case5BitPartition

namespace E19TwelveLayoutKey

private def code (blocks : List Nat) : Nat :=
  blocks.foldr (fun b rest => b ||| (rest <<< 13)) 0

theorem mask_bound (B : Block) : encodeBlock B < 2^13 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold encodeBlock
  induction blockPoints B with
  | nil => simp [encodePoints]
  | cons v vs ih =>
    have hne : v.val ≠ i := Nat.ne_of_lt (v.isLt.trans_le hi)
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,hne,ih]

private theorem code_cons (a : Nat) (as : List Nat) (ha : a < 2^13) :
    code (a :: as) = code as * 8192 + a := by
  change a ||| (code as <<< 13) = _
  rw [Nat.lor_comm,← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq]

theorem injective_of_length (as bs : List Nat) (hl : as.length = bs.length)
    (ha : ∀ a ∈ as, a < 2^13) (hb : ∀ b ∈ bs, b < 2^13)
    (h : code as = code bs) : as = bs := by
  induction as generalizing bs with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h1 := ha a (List.mem_cons_self ..)
      have h2 := hb b (List.mem_cons_self ..)
      rw [code_cons a as h1,code_cons b bs h2] at h
      have hab : a = b := by omega
      have htail : code as = code bs := by omega
      have he := ih bs (by simpa using hl)
        (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) htail
      rw [hab,he]

end E19TwelveLayoutKey
end
section
/- Normalize the four-set after labeling an outside star. -/

open Finset E19StarNormalize
open E19H3Case5BitPartition (blockPoints encodePoints encodeBlock)

namespace E19StarCanonBase

private def base : Fin 3 → Block
  | 0 => {1,3,5,7}
  | 1 => {1,3,5,11}
  | _ => {1,3,11,12}

private def front (i : Fin 5) : Fin 13 := point (.inr (.inl (i,0)))
private def back (i : Fin 5) : Fin 13 := point (.inr (.inl (i,1)))

private def hit (B : Block) (i : Fin 5) : Bool := decide (front i ∈ B ∨ back i ∈ B)

private def pair (B : Block) (i : Fin 5) : List (Fin 13) :=
  if back i ∈ B then [back i,front i] else [front i,back i]

private def ordered (B : Block) : List (Fin 13) :=
  let ps := List.finRange 5
  [0] ++ ((ps.filter (hit B)) ++ ps.filter (fun i => !(hit B i))).flatMap (pair B) ++
    (if 12 ∈ B then [12,11] else [11,12])

private def relabel (B : Block) (i : Fin 13) : Fin 13 := (ordered B).getD i.val 0

private def star : Finset Block := univ.image petal

private def Good (B : Block) : Prop :=
  B.card = 4 → 0 ∉ B → (∀ i, (B ∩ petal i).card ≤ 1) →
  (ordered B).length = 13 ∧ (ordered B).Nodup ∧ relabel B 0 = 0 ∧
    (∀ i, (petal i).image (relabel B) ∈ star) ∧
    ∃ j : Fin 3, (base j).image (relabel B) = B

private instance (B : Block) : Decidable (Good B) := by
  unfold Good
  infer_instance

private def decode (k : Nat) : Block := univ.filter (fun i => k.testBit i.val)

theorem decode_card (m : Nat) : (decode m).card = (List.finRange 13).countP (fun i => m.testBit i.val) := by
  have hfull : (List.finRange 13).toFinset = (univ : Finset (Fin 13)) := by ext; simp
  simpa only [decode,hfull,Bool.decide_coe] using
    (List.nodup_finRange 13).card_eq_countP (P := fun i => m.testBit i.val = true)

private theorem testEncode (l : List (Fin 13)) (n : Nat) :
    (encodePoints l).testBit n = decide (∃ i ∈ l, i.val = n) := by
  induction l with
  | nil => simp [encodePoints]
  | cons v l ih =>
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,or_and_right,exists_or]

theorem decode_encode (B : Block) : decode (encodeBlock B) = B := by
  ext v
  simp only [decode,encodeBlock,mem_filter,mem_univ,true_and,testEncode,decide_eq_true_eq,
    blockPoints,List.mem_filter,List.mem_finRange,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hv⟩
    exact (Fin.ext hv) ▸ hi
  · exact fun h => ⟨v,h,rfl⟩

theorem canonical_of_codes (goodCode : ∀ k : Fin (2^13), Good (decode k.val)) (B : Block) (hB4 : B.card = 4) (h0 : 0 ∉ B)
    (hpetal : ∀ i, (B ∩ petal i).card ≤ 1) :
    ∃ (e : Fin 13 ≃ Fin 13) (j : Fin 3),
      e 0 = 0 ∧ star.image (Finset.image e) = star ∧ (base j).image e = B := by
  have hgood := goodCode ⟨encodeBlock B,E19TwelveLayoutKey.mask_bound B⟩
  have hgood' : Good (decode (encodeBlock B)) := hgood
  rw [decode_encode] at hgood'
  obtain ⟨hlen,hnd,hcenter,hstar,j,hbase⟩ := hgood' hB4 h0 hpetal
  have hinj : Function.Injective (relabel B) := by
    intro i j h
    have hi : i.val < (ordered B).length := hlen.symm ▸ i.isLt
    have hj : j.val < (ordered B).length := hlen.symm ▸ j.isLt
    rw [relabel,relabel,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext (hnd.getElem_inj_iff.mp h)
  let e := Equiv.ofBijective (relabel B) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e,j,hcenter,?_,hbase⟩
  have he : Function.Injective (Finset.image e : Block → Block) := by
    intro A C he
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,hwe⟩ := mem_image.mp (he ▸ mem_image_of_mem e h)
      exact (e.injective hwe) ▸ hw
    · intro h
      obtain ⟨w,hw,hwe⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem e h)
      exact (e.injective hwe) ▸ hw
  apply eq_of_subset_of_card_le
  · intro A hA
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact hstar i
  · rw [card_image_of_injective _ he]

end E19StarCanonBase
end
section
/- Choose a lexicographically minimal layout under the symmetries of a canonical star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarCanonBase
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarLayoutOrder

private def preserves (j : Fin 3) (e : Fin 13 ≃ Fin 13) : Prop :=
  e 0 = 0 ∧ E19StarCanonBase.star.image (Finset.image e) = E19StarCanonBase.star ∧
    (base j).image e = base j

theorem preserves_refl (j : Fin 3) : preserves j (Equiv.refl (Fin 13)) := by
  refine ⟨rfl,?_,?_⟩
  · change E19StarCanonBase.star.image (Finset.image id) = _
    have h : (Finset.image id : Block → Block) = id := by
      funext A
      exact Finset.image_id
    rw [h,Finset.image_id]
  · change (base j).image id = _
    simp

theorem preserves_trans (j : Fin 3) {e f : Fin 13 ≃ Fin 13}
    (he : preserves j e) (hf : preserves j f) : preserves j (e.trans f) := by
  obtain ⟨he0,heS,heb⟩ := he
  obtain ⟨hf0,hfS,hfb⟩ := hf
  have h : (Finset.image (e.trans f) : Block → Block) =
      Finset.image f ∘ Finset.image e := by
    funext A
    change A.image (fun x => f (e x)) = (A.image e).image f
    rw [image_image]
    rfl
  refine ⟨?_,?_,?_⟩
  · change f (e 0) = 0
    rw [he0,hf0]
  · rw [h,← image_image,heS,hfS]
  · rw [h,Function.comp_apply,heb,hfb]

theorem preserves_symm (j : Fin 3) {e : Fin 13 ≃ Fin 13}
    (he : preserves j e) : preserves j e.symm := by
  obtain ⟨h0,hS,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm h0.symm
      _ = 0 := e.symm_apply_apply 0
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hS]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

private def weight : List Nat → Nat
  | [] => 0
  | a :: xs => a * (8192 ^ xs.length) + weight xs

private def key (D : Finset Block) : Nat := weight ((D.image encodeBlock).sort (· ≤ ·))

theorem minimal (j : Fin 3) (D : Finset Block) :
    ∃ e : Fin 13 ≃ Fin 13, preserves j e ∧
      ∀ q, preserves j q → key (D.image (Finset.image e)) ≤
        key ((D.image (Finset.image e)).image (Finset.image q)) := by
  let Good (n : Nat) := ∃ r : Fin 13 ≃ Fin 13, preserves j r ∧
    key (D.image (Finset.image r)) = n
  have h : ∃ n, Good n :=
    ⟨_,Equiv.refl _,preserves_refl j,rfl⟩
  obtain ⟨e,he,hkey⟩ := Nat.find_spec h
  refine ⟨e,he,fun q hq => ?_⟩
  rw [hkey]
  have heq : (D.image (Finset.image e)).image (Finset.image q) =
      D.image (Finset.image (e.trans q)) := by
    rw [image_image]
    congr 1
    funext A
    change (A.image e).image q = A.image (fun x => q (e x))
    rw [image_image]
    rfl
  rw [heq]
  exact Nat.find_min' h ⟨e.trans q,preserves_trans j he hq,rfl⟩

end E19StarLayoutOrder
end
section
/- Compare the packed keys of initial parts of sorted layouts. -/

open E19StarLayoutOrder

namespace E19StarWeightOrder

theorem weight_append (xs ys : List Nat) :
    weight (xs ++ ys) = weight xs * 8192^ys.length + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [List.cons_append,weight,List.length_append,ih,Nat.pow_add,Nat.add_mul,
      Nat.mul_assoc,Nat.add_assoc]

theorem weight_bound (xs : List Nat) (h : ∀ x ∈ xs, x < 8192) : weight xs < 8192^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [weight,List.length_cons,Nat.pow_succ]
    calc
      x * 8192^xs.length + weight xs < x * 8192^xs.length + 8192^xs.length :=
        Nat.add_lt_add_left htail _
      _ = (x+1) * 8192^xs.length := by simp [Nat.add_mul]
      _ ≤ 8192 ^ xs.length * 8192 := by
        rw [Nat.mul_comm _ 8192]
        exact Nat.mul_le_mul_right _ hx

theorem weight_mono {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys) :
    weight xs ≤ weight ys := by
  induction h with
  | nil => exact le_rfl
  | @cons a b xs ys hab ht ih =>
    simp only [weight,List.Forall₂.length_eq ht]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) ih

private theorem front_take (a : Nat) (xs : List Nat) (k : Nat)
    (hk : k ≤ xs.length) (ha : ∀ x ∈ xs, a ≤ x) (hs : xs.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) ((a :: xs).take k) (xs.take k) := by
  induction xs generalizing a k with
  | nil =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [h0]
  | cons b xs ih =>
    cases k with
    | zero => exact List.Forall₂.nil
    | succ k =>
      obtain ⟨hb,hs'⟩ := List.pairwise_cons.mp hs
      exact List.Forall₂.cons (ha b (by simp)) (ih b k (Nat.le_of_succ_le_succ hk) hb hs')

private theorem forall₂_le_trans {xs ys zs : List Nat}
    (hxy : List.Forall₂ (· ≤ ·) xs ys) (hyz : List.Forall₂ (· ≤ ·) ys zs) :
    List.Forall₂ (· ≤ ·) xs zs := by
  apply List.forall₂_of_length_eq_of_get (hxy.length_eq.trans hyz.length_eq)
  intro i hx hz
  have hy : i < ys.length := hxy.length_eq ▸ hx
  exact le_trans (hxy.get hx hy) (hyz.get hy hz)

theorem take_of_sublist (xs ys : List Nat) (hsub : xs.Sublist ys) (hs : ys.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) (ys.take xs.length) xs := by
  induction hsub with
  | slnil => simp
  | @cons xs ys a h ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    exact forall₂_le_trans (front_take a ys xs.length h.length_le ha ht) (ih ht)
  | @cons_cons xs ys a h ih =>
    exact List.Forall₂.cons le_rfl (ih (List.pairwise_cons.mp hs).2)

theorem minimum_prefix (xs ys : List Nat) (k : Nat)
    (hlen : xs.length = ys.length) (hc : ∀ b ∈ ys, b < 8192)
    (hmin : weight xs ≤ weight ys) : weight (xs.take k) ≤ weight (ys.take k) := by
  by_contra hn
  have hgt : weight (ys.take k) + 1 ≤ weight (xs.take k) := Nat.lt_of_not_ge hn
  have hd : (xs.drop k).length = (ys.drop k).length := by simp [hlen]
  have hb' := weight_bound (ys.drop k) (fun b hb' => hc b (List.mem_of_mem_drop hb'))
  have hx := weight_append (xs.take k) (xs.drop k)
  have hy := weight_append (ys.take k) (ys.drop k)
  rw [List.take_append_drop,hd] at hx
  rw [List.take_append_drop] at hy
  have hprod := Nat.mul_le_mul_right (8192^(ys.drop k).length) hgt
  rw [Nat.add_mul,Nat.one_mul] at hprod
  omega

end E19StarWeightOrder
end
section
/- A minimal layout has minimal sorted prefixes under each star symmetry. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarLayoutOrder E19StarWeightOrder
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarOutsidePrefixOrder

private def masks (D : Finset Block) : List Nat := (D.image encodeBlock).sort (· ≤ ·)

private theorem encode_injective : Function.Injective encodeBlock :=
  fun A B h => (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))

private theorem mask_length (D : Finset Block) : (masks D).length = D.card := by
  simp [masks,card_image_of_injective _ encode_injective]

private theorem mask_bound (D : Finset Block) (x : Nat) (hx : x ∈ masks D) : x < 8192 := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hx)
  exact E19TwelveLayoutKey.mask_bound A

private theorem mask_sublist {D E : Finset Block} (hDE : D ⊆ E) :
    (masks D).Sublist (masks E) := by
  apply List.sublist_of_subperm_of_sortedLE
  · apply List.subperm_of_subset (sort_nodup _ (· ≤ ·))
    intro x hx
    exact (mem_sort (· ≤ ·)).mpr
      (image_subset_image hDE ((mem_sort (· ≤ ·)).mp hx))
  · exact (pairwise_sort _ _).sortedLE
  · exact (pairwise_sort _ _).sortedLE

theorem prefix_le (D : Finset Block) (k : Nat) (e : Fin 13 ≃ Fin 13)
    (hk : k ≤ (masks D).length) (hmin : key D ≤ key (D.image (Finset.image e))) :
    weight ((masks D).take k) ≤
      key (((((masks D).take k).map decode).toFinset).image (Finset.image e)) := by
  let xs := (masks D).take k
  let P := (xs.map decode).toFinset
  have hPD : P ⊆ D := by
    intro A hA
    obtain ⟨m,hm,hAm⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
    rw [decode_encode] at hAm
    exact hAm ▸ hB
  have hPkey : P.image encodeBlock = xs.toFinset := by
    ext x
    constructor
    · rintro hx
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
      obtain ⟨B,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
      simpa only [decode_encode,List.mem_toFinset] using hm
    · intro hx
      have hm := List.mem_toFinset.mp hx
      obtain ⟨B,_,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm))
      exact mem_image.mpr ⟨B,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,decode_encode B⟩),rfl⟩
  have hcardP : P.card = k := by
    rw [← card_image_of_injective _ encode_injective,hPkey,List.toFinset_card_of_nodup]
    · simp [xs,Nat.min_eq_left hk]
    · exact (sort_nodup _ _).sublist (List.take_sublist k (masks D))
  let E := D.image (Finset.image e)
  let PE := P.image (Finset.image e)
  have hmap : Function.Injective (Finset.image e : Block → Block) :=
    image_injective e.injective
  have hlenE : (masks D).length = (masks E).length := by
    simp only [mask_length,E,card_image_of_injective _ hmap]
  have hlenPE : (masks PE).length = k := by
    rw [mask_length,show PE.card = P.card from card_image_of_injective _ hmap,hcardP]
  have hsub : (masks PE).Sublist (masks E) := mask_sublist (image_subset_image hPD)
  have hordered := take_of_sublist _ _ hsub (pairwise_sort _ _)
  rw [hlenPE] at hordered
  have hprefix : weight xs ≤ weight ((masks E).take k) :=
    minimum_prefix (masks D) (masks E) k hlenE (mask_bound E) hmin
  exact hprefix.trans (weight_mono hordered)

end E19StarOutsidePrefixOrder
end
section
/- Evaluate prefix symmetry tests without decoding intermediate finite sets. -/

open Finset
open E19StarNormalize E19StarCanonBase E19StarOutsidePermutations
open E19StarLayoutOrder E19StarOutsidePrefixOrder
open E19H3Case5BitPartition (encodeBlock encodePoints blockPoints)

namespace E19StarOutsideMaskMap

private def mapMask (code mask : Nat) : Nat :=
  encodePoints (((List.finRange 13).filter fun i => mask.testBit i.val).map (label code))

private theorem encode_bit (xs : List (Fin 13)) (n : Nat) :
    (encodePoints xs).testBit n = decide (∃ i ∈ xs, i.val = n) := by
  induction xs with
  | nil => simp [encodePoints]
  | cons i xs ih =>
    simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,or_and_right,exists_or]

theorem mapMask_eq (code mask : Nat) :
    mapMask code mask = encodeBlock ((decode mask).image (label code)) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [mapMask,encodeBlock,encode_bit,encode_bit]
  congr 1
  apply propext
  constructor
  · rintro ⟨x,hx,hxn⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' : y ∈ decode mask := by simpa [decode] using (List.mem_filter.mp hy).2
    have hmem := mem_image_of_mem (label code) hy'
    exact ⟨label code y,by simpa [blockPoints] using hmem,hxn⟩
  · rintro ⟨x,hx,hxn⟩
    have hx' : x ∈ (decode mask).image (label code) := by simpa [blockPoints] using hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact ⟨label code y,List.mem_map.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_finRange _,by simpa [decode] using hy⟩,rfl⟩,hxn⟩

theorem image_eq (code : Nat) (xs : List Nat) :
    (((xs.map decode).toFinset.image (Finset.image (label code))).image encodeBlock) =
      (xs.map (mapMask code)).toFinset := by
  ext x
  simp only [mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,hx⟩
    exact ⟨m,hm,(mapMask_eq _ _).trans hx⟩
  · rintro ⟨m,hm,rfl⟩
    rw [mapMask_eq]
    exact ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,rfl⟩

end E19StarOutsideMaskMap
end
section
/- Validate the coordinate symmetries of a normalized inside star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarLayoutOrder

namespace E19StarInsidePermutations

open E19StarOutsidePermutations (label)

private def Check (code : Nat) : Prop :=
  let f := label code
  (List.ofFn f).Nodup ∧ f 0 = 0 ∧
    petals.image (Finset.image f) = petals ∧ base.image f = base

private instance (code : Nat) : Decidable (Check code) := by
  unfold Check
  infer_instance

private def part0 : List Nat := [0xcba9876534210, 0xcba9875643210, 0xcba9875634210, 0xcba9786543210, 0xcba9786534210, 0xcba9785643210, 0xcba9785634210, 0xcb9a876543210, 0xcb9a876534210, 0xcb9a875643210, 0xcb9a875634210, 0xcb9a786543210, 0xcb9a786534210, 0xcb9a785643210, 0xcb9a785634210, 0xcb87a96543210, 0xcb87a96534210, 0xcb87a95643210, 0xcb87a95634210, 0xcb879a6543210, 0xcb879a6534210, 0xcb879a5643210, 0xcb879a5634210, 0xcb78a96543210, 0xcb78a96534210, 0xcb78a95643210, 0xcb78a95634210, 0xcb789a6543210, 0xcb789a6534210, 0xcb789a5643210, 0xcb789a5634210, 0xcba9658743210, 0xcba9658734210, 0xcba9657843210, 0xcba9657834210, 0xcba9568743210, 0xcba9568734210, 0xcba9567843210, 0xcba9567834210, 0xcb9a658743210, 0xcb9a658734210, 0xcb9a657843210, 0xcb9a657834210, 0xcb9a568743210, 0xcb9a568734210, 0xcb9a567843210, 0xcb9a567834210, 0xcb65a98743210, 0xcb65a98734210, 0xcb65a97843210, 0xcb65a97834210, 0xcb659a8743210, 0xcb659a8734210, 0xcb659a7843210, 0xcb659a7834210, 0xcb56a98743210, 0xcb56a98734210, 0xcb56a97843210, 0xcb56a97834210, 0xcb569a8743210, 0xcb569a8734210, 0xcb569a7843210, 0xcb569a7834210, 0xcb8765a943210, 0xcb8765a934210, 0xcb87659a43210, 0xcb87659a34210, 0xcb8756a943210, 0xcb8756a934210, 0xcb87569a43210, 0xcb87569a34210, 0xcb7865a943210, 0xcb7865a934210, 0xcb78659a43210, 0xcb78659a34210, 0xcb7856a943210, 0xcb7856a934210, 0xcb78569a43210, 0xcb78569a34210, 0xcb6587a943210, 0xcb6587a934210, 0xcb65879a43210, 0xcb65879a34210, 0xcb6578a943210, 0xcb6578a934210, 0xcb65789a43210, 0xcb65789a34210, 0xcb5687a943210, 0xcb5687a934210, 0xcb56879a43210, 0xcb56879a34210, 0xcb5678a943210, 0xcb5678a934210, 0xcb56789a43210, 0xcb56789a34210, 0xcba9874365210, 0xcba9874356210, 0xcba9873465210, 0xcba9873456210, 0xcba9784365210, 0xcba9784356210, 0xcba9783465210, 0xcba9783456210, 0xcb9a874365210, 0xcb9a874356210, 0xcb9a873465210, 0xcb9a873456210, 0xcb9a784365210, 0xcb9a784356210, 0xcb9a783465210, 0xcb9a783456210, 0xcb87a94365210, 0xcb87a94356210, 0xcb87a93465210, 0xcb87a93456210, 0xcb879a4365210, 0xcb879a4356210, 0xcb879a3465210, 0xcb879a3456210, 0xcb78a94365210, 0xcb78a94356210, 0xcb78a93465210, 0xcb78a93456210, 0xcb789a4365210, 0xcb789a4356210, 0xcb789a3465210, 0xcb789a3456210, 0xcba9438765210, 0xcba9438756210, 0xcba9437865210, 0xcba9437856210, 0xcba9348765210, 0xcba9348756210, 0xcba9347865210, 0xcba9347856210, 0xcb9a438765210, 0xcb9a438756210, 0xcb9a437865210, 0xcb9a437856210, 0xcb9a348765210, 0xcb9a348756210, 0xcb9a347865210, 0xcb9a347856210, 0xcb43a98765210]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part0_checked : part0.all (fun c => decide (Check c)) = true := by decide +kernel

private def part1 : List Nat := [0xcb43a98756210, 0xcb43a97865210, 0xcb43a97856210, 0xcb439a8765210, 0xcb439a8756210, 0xcb439a7865210, 0xcb439a7856210, 0xcb34a98765210, 0xcb34a98756210, 0xcb34a97865210, 0xcb34a97856210, 0xcb349a8765210, 0xcb349a8756210, 0xcb349a7865210, 0xcb349a7856210, 0xcb8743a965210, 0xcb8743a956210, 0xcb87439a65210, 0xcb87439a56210, 0xcb8734a965210, 0xcb8734a956210, 0xcb87349a65210, 0xcb87349a56210, 0xcb7843a965210, 0xcb7843a956210, 0xcb78439a65210, 0xcb78439a56210, 0xcb7834a965210, 0xcb7834a956210, 0xcb78349a65210, 0xcb78349a56210, 0xcb4387a965210, 0xcb4387a956210, 0xcb43879a65210, 0xcb43879a56210, 0xcb4378a965210, 0xcb4378a956210, 0xcb43789a65210, 0xcb43789a56210, 0xcb3487a965210, 0xcb3487a956210, 0xcb34879a65210, 0xcb34879a56210, 0xcb3478a965210, 0xcb3478a956210, 0xcb34789a65210, 0xcb34789a56210, 0xcba9654387210, 0xcba9654378210, 0xcba9653487210, 0xcba9653478210, 0xcba9564387210, 0xcba9564378210, 0xcba9563487210, 0xcba9563478210, 0xcb9a654387210, 0xcb9a654378210, 0xcb9a653487210, 0xcb9a653478210, 0xcb9a564387210, 0xcb9a564378210, 0xcb9a563487210, 0xcb9a563478210, 0xcb65a94387210, 0xcb65a94378210, 0xcb65a93487210, 0xcb65a93478210, 0xcb659a4387210, 0xcb659a4378210, 0xcb659a3487210, 0xcb659a3478210, 0xcb56a94387210, 0xcb56a94378210, 0xcb56a93487210, 0xcb56a93478210, 0xcb569a4387210, 0xcb569a4378210, 0xcb569a3487210, 0xcb569a3478210, 0xcba9436587210, 0xcba9436578210, 0xcba9435687210, 0xcba9435678210, 0xcba9346587210, 0xcba9346578210, 0xcba9345687210, 0xcba9345678210, 0xcb9a436587210, 0xcb9a436578210, 0xcb9a435687210, 0xcb9a435678210, 0xcb9a346587210, 0xcb9a346578210, 0xcb9a345687210, 0xcb9a345678210, 0xcb43a96587210, 0xcb43a96578210, 0xcb43a95687210, 0xcb43a95678210, 0xcb439a6587210, 0xcb439a6578210, 0xcb439a5687210, 0xcb439a5678210, 0xcb34a96587210, 0xcb34a96578210, 0xcb34a95687210, 0xcb34a95678210, 0xcb349a6587210, 0xcb349a6578210, 0xcb349a5687210, 0xcb349a5678210, 0xcb6543a987210, 0xcb6543a978210, 0xcb65439a87210, 0xcb65439a78210, 0xcb6534a987210, 0xcb6534a978210, 0xcb65349a87210, 0xcb65349a78210, 0xcb5643a987210, 0xcb5643a978210, 0xcb56439a87210, 0xcb56439a78210, 0xcb5634a987210, 0xcb5634a978210, 0xcb56349a87210, 0xcb56349a78210, 0xcb4365a987210, 0xcb4365a978210, 0xcb43659a87210, 0xcb43659a78210, 0xcb4356a987210, 0xcb4356a978210, 0xcb43569a87210, 0xcb43569a78210, 0xcb3465a987210, 0xcb3465a978210, 0xcb34659a87210, 0xcb34659a78210, 0xcb3456a987210, 0xcb3456a978210, 0xcb34569a87210, 0xcb34569a78210, 0xcb876543a9210]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part1_checked : part1.all (fun c => decide (Check c)) = true := by decide +kernel

private def part2 : List Nat := [0xcb8765439a210, 0xcb876534a9210, 0xcb8765349a210, 0xcb875643a9210, 0xcb8756439a210, 0xcb875634a9210, 0xcb8756349a210, 0xcb786543a9210, 0xcb7865439a210, 0xcb786534a9210, 0xcb7865349a210, 0xcb785643a9210, 0xcb7856439a210, 0xcb785634a9210, 0xcb7856349a210, 0xcb658743a9210, 0xcb6587439a210, 0xcb658734a9210, 0xcb6587349a210, 0xcb657843a9210, 0xcb6578439a210, 0xcb657834a9210, 0xcb6578349a210, 0xcb568743a9210, 0xcb5687439a210, 0xcb568734a9210, 0xcb5687349a210, 0xcb567843a9210, 0xcb5678439a210, 0xcb567834a9210, 0xcb5678349a210, 0xcb874365a9210, 0xcb8743659a210, 0xcb874356a9210, 0xcb8743569a210, 0xcb873465a9210, 0xcb8734659a210, 0xcb873456a9210, 0xcb8734569a210, 0xcb784365a9210, 0xcb7843659a210, 0xcb784356a9210, 0xcb7843569a210, 0xcb783465a9210, 0xcb7834659a210, 0xcb783456a9210, 0xcb7834569a210, 0xcb438765a9210, 0xcb4387659a210, 0xcb438756a9210, 0xcb4387569a210, 0xcb437865a9210, 0xcb4378659a210, 0xcb437856a9210, 0xcb4378569a210, 0xcb348765a9210, 0xcb3487659a210, 0xcb348756a9210, 0xcb3487569a210, 0xcb347865a9210, 0xcb3478659a210, 0xcb347856a9210, 0xcb3478569a210, 0xcb654387a9210, 0xcb6543879a210, 0xcb654378a9210, 0xcb6543789a210, 0xcb653487a9210, 0xcb6534879a210, 0xcb653478a9210, 0xcb6534789a210, 0xcb564387a9210, 0xcb5643879a210, 0xcb564378a9210, 0xcb5643789a210, 0xcb563487a9210, 0xcb5634879a210, 0xcb563478a9210, 0xcb5634789a210, 0xcb436587a9210, 0xcb4365879a210, 0xcb436578a9210, 0xcb4365789a210, 0xcb435687a9210, 0xcb4356879a210, 0xcb435678a9210, 0xcb4356789a210, 0xcb346587a9210, 0xcb3465879a210, 0xcb346578a9210, 0xcb3465789a210, 0xcb345687a9210, 0xcb3456879a210, 0xcb345678a9210, 0xcb3456789a210, 0xc2a9876543b10, 0xc2a9876534b10, 0xc2a9875643b10, 0xc2a9875634b10, 0xc2a9786543b10, 0xc2a9786534b10, 0xc2a9785643b10, 0xc2a9785634b10, 0xc29a876543b10, 0xc29a876534b10, 0xc29a875643b10, 0xc29a875634b10, 0xc29a786543b10, 0xc29a786534b10, 0xc29a785643b10, 0xc29a785634b10, 0xc287a96543b10, 0xc287a96534b10, 0xc287a95643b10, 0xc287a95634b10, 0xc2879a6543b10, 0xc2879a6534b10, 0xc2879a5643b10, 0xc2879a5634b10, 0xc278a96543b10, 0xc278a96534b10, 0xc278a95643b10, 0xc278a95634b10, 0xc2789a6543b10, 0xc2789a6534b10, 0xc2789a5643b10, 0xc2789a5634b10, 0xc2a9658743b10, 0xc2a9658734b10, 0xc2a9657843b10, 0xc2a9657834b10, 0xc2a9568743b10, 0xc2a9568734b10, 0xc2a9567843b10, 0xc2a9567834b10, 0xc29a658743b10, 0xc29a658734b10, 0xc29a657843b10, 0xc29a657834b10, 0xc29a568743b10, 0xc29a568734b10, 0xc29a567843b10, 0xc29a567834b10, 0xc265a98743b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part2_checked : part2.all (fun c => decide (Check c)) = true := by decide +kernel

private def part3 : List Nat := [0xc265a98734b10, 0xc265a97843b10, 0xc265a97834b10, 0xc2659a8743b10, 0xc2659a8734b10, 0xc2659a7843b10, 0xc2659a7834b10, 0xc256a98743b10, 0xc256a98734b10, 0xc256a97843b10, 0xc256a97834b10, 0xc2569a8743b10, 0xc2569a8734b10, 0xc2569a7843b10, 0xc2569a7834b10, 0xc28765a943b10, 0xc28765a934b10, 0xc287659a43b10, 0xc287659a34b10, 0xc28756a943b10, 0xc28756a934b10, 0xc287569a43b10, 0xc287569a34b10, 0xc27865a943b10, 0xc27865a934b10, 0xc278659a43b10, 0xc278659a34b10, 0xc27856a943b10, 0xc27856a934b10, 0xc278569a43b10, 0xc278569a34b10, 0xc26587a943b10, 0xc26587a934b10, 0xc265879a43b10, 0xc265879a34b10, 0xc26578a943b10, 0xc26578a934b10, 0xc265789a43b10, 0xc265789a34b10, 0xc25687a943b10, 0xc25687a934b10, 0xc256879a43b10, 0xc256879a34b10, 0xc25678a943b10, 0xc25678a934b10, 0xc256789a43b10, 0xc256789a34b10, 0xc2a9874365b10, 0xc2a9874356b10, 0xc2a9873465b10, 0xc2a9873456b10, 0xc2a9784365b10, 0xc2a9784356b10, 0xc2a9783465b10, 0xc2a9783456b10, 0xc29a874365b10, 0xc29a874356b10, 0xc29a873465b10, 0xc29a873456b10, 0xc29a784365b10, 0xc29a784356b10, 0xc29a783465b10, 0xc29a783456b10, 0xc287a94365b10, 0xc287a94356b10, 0xc287a93465b10, 0xc287a93456b10, 0xc2879a4365b10, 0xc2879a4356b10, 0xc2879a3465b10, 0xc2879a3456b10, 0xc278a94365b10, 0xc278a94356b10, 0xc278a93465b10, 0xc278a93456b10, 0xc2789a4365b10, 0xc2789a4356b10, 0xc2789a3465b10, 0xc2789a3456b10, 0xc2a9438765b10, 0xc2a9438756b10, 0xc2a9437865b10, 0xc2a9437856b10, 0xc2a9348765b10, 0xc2a9348756b10, 0xc2a9347865b10, 0xc2a9347856b10, 0xc29a438765b10, 0xc29a438756b10, 0xc29a437865b10, 0xc29a437856b10, 0xc29a348765b10, 0xc29a348756b10, 0xc29a347865b10, 0xc29a347856b10, 0xc243a98765b10, 0xc243a98756b10, 0xc243a97865b10, 0xc243a97856b10, 0xc2439a8765b10, 0xc2439a8756b10, 0xc2439a7865b10, 0xc2439a7856b10, 0xc234a98765b10, 0xc234a98756b10, 0xc234a97865b10, 0xc234a97856b10, 0xc2349a8765b10, 0xc2349a8756b10, 0xc2349a7865b10, 0xc2349a7856b10, 0xc28743a965b10, 0xc28743a956b10, 0xc287439a65b10, 0xc287439a56b10, 0xc28734a965b10, 0xc28734a956b10, 0xc287349a65b10, 0xc287349a56b10, 0xc27843a965b10, 0xc27843a956b10, 0xc278439a65b10, 0xc278439a56b10, 0xc27834a965b10, 0xc27834a956b10, 0xc278349a65b10, 0xc278349a56b10, 0xc24387a965b10, 0xc24387a956b10, 0xc243879a65b10, 0xc243879a56b10, 0xc24378a965b10, 0xc24378a956b10, 0xc243789a65b10, 0xc243789a56b10, 0xc23487a965b10, 0xc23487a956b10, 0xc234879a65b10, 0xc234879a56b10, 0xc23478a965b10, 0xc23478a956b10, 0xc234789a65b10, 0xc234789a56b10, 0xc2a9654387b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part3_checked : part3.all (fun c => decide (Check c)) = true := by decide +kernel

private def part4 : List Nat := [0xc2a9654378b10, 0xc2a9653487b10, 0xc2a9653478b10, 0xc2a9564387b10, 0xc2a9564378b10, 0xc2a9563487b10, 0xc2a9563478b10, 0xc29a654387b10, 0xc29a654378b10, 0xc29a653487b10, 0xc29a653478b10, 0xc29a564387b10, 0xc29a564378b10, 0xc29a563487b10, 0xc29a563478b10, 0xc265a94387b10, 0xc265a94378b10, 0xc265a93487b10, 0xc265a93478b10, 0xc2659a4387b10, 0xc2659a4378b10, 0xc2659a3487b10, 0xc2659a3478b10, 0xc256a94387b10, 0xc256a94378b10, 0xc256a93487b10, 0xc256a93478b10, 0xc2569a4387b10, 0xc2569a4378b10, 0xc2569a3487b10, 0xc2569a3478b10, 0xc2a9436587b10, 0xc2a9436578b10, 0xc2a9435687b10, 0xc2a9435678b10, 0xc2a9346587b10, 0xc2a9346578b10, 0xc2a9345687b10, 0xc2a9345678b10, 0xc29a436587b10, 0xc29a436578b10, 0xc29a435687b10, 0xc29a435678b10, 0xc29a346587b10, 0xc29a346578b10, 0xc29a345687b10, 0xc29a345678b10, 0xc243a96587b10, 0xc243a96578b10, 0xc243a95687b10, 0xc243a95678b10, 0xc2439a6587b10, 0xc2439a6578b10, 0xc2439a5687b10, 0xc2439a5678b10, 0xc234a96587b10, 0xc234a96578b10, 0xc234a95687b10, 0xc234a95678b10, 0xc2349a6587b10, 0xc2349a6578b10, 0xc2349a5687b10, 0xc2349a5678b10, 0xc26543a987b10, 0xc26543a978b10, 0xc265439a87b10, 0xc265439a78b10, 0xc26534a987b10, 0xc26534a978b10, 0xc265349a87b10, 0xc265349a78b10, 0xc25643a987b10, 0xc25643a978b10, 0xc256439a87b10, 0xc256439a78b10, 0xc25634a987b10, 0xc25634a978b10, 0xc256349a87b10, 0xc256349a78b10, 0xc24365a987b10, 0xc24365a978b10, 0xc243659a87b10, 0xc243659a78b10, 0xc24356a987b10, 0xc24356a978b10, 0xc243569a87b10, 0xc243569a78b10, 0xc23465a987b10, 0xc23465a978b10, 0xc234659a87b10, 0xc234659a78b10, 0xc23456a987b10, 0xc23456a978b10, 0xc234569a87b10, 0xc234569a78b10, 0xc2876543a9b10, 0xc28765439ab10, 0xc2876534a9b10, 0xc28765349ab10, 0xc2875643a9b10, 0xc28756439ab10, 0xc2875634a9b10, 0xc28756349ab10, 0xc2786543a9b10, 0xc27865439ab10, 0xc2786534a9b10, 0xc27865349ab10, 0xc2785643a9b10, 0xc27856439ab10, 0xc2785634a9b10, 0xc27856349ab10, 0xc2658743a9b10, 0xc26587439ab10, 0xc2658734a9b10, 0xc26587349ab10, 0xc2657843a9b10, 0xc26578439ab10, 0xc2657834a9b10, 0xc26578349ab10, 0xc2568743a9b10, 0xc25687439ab10, 0xc2568734a9b10, 0xc25687349ab10, 0xc2567843a9b10, 0xc25678439ab10, 0xc2567834a9b10, 0xc25678349ab10, 0xc2874365a9b10, 0xc28743659ab10, 0xc2874356a9b10, 0xc28743569ab10, 0xc2873465a9b10, 0xc28734659ab10, 0xc2873456a9b10, 0xc28734569ab10, 0xc2784365a9b10, 0xc27843659ab10, 0xc2784356a9b10, 0xc27843569ab10, 0xc2783465a9b10, 0xc27834659ab10, 0xc2783456a9b10, 0xc27834569ab10, 0xc2438765a9b10]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part4_checked : part4.all (fun c => decide (Check c)) = true := by decide +kernel

private def part5 : List Nat := [0xc24387659ab10, 0xc2438756a9b10, 0xc24387569ab10, 0xc2437865a9b10, 0xc24378659ab10, 0xc2437856a9b10, 0xc24378569ab10, 0xc2348765a9b10, 0xc23487659ab10, 0xc2348756a9b10, 0xc23487569ab10, 0xc2347865a9b10, 0xc23478659ab10, 0xc2347856a9b10, 0xc23478569ab10, 0xc2654387a9b10, 0xc26543879ab10, 0xc2654378a9b10, 0xc26543789ab10, 0xc2653487a9b10, 0xc26534879ab10, 0xc2653478a9b10, 0xc26534789ab10, 0xc2564387a9b10, 0xc25643879ab10, 0xc2564378a9b10, 0xc25643789ab10, 0xc2563487a9b10, 0xc25634879ab10, 0xc2563478a9b10, 0xc25634789ab10, 0xc2436587a9b10, 0xc24365879ab10, 0xc2436578a9b10, 0xc24365789ab10, 0xc2435687a9b10, 0xc24356879ab10, 0xc2435678a9b10, 0xc24356789ab10, 0xc2346587a9b10, 0xc23465879ab10, 0xc2346578a9b10, 0xc23465789ab10, 0xc2345687a9b10, 0xc23456879ab10, 0xc2345678a9b10, 0xc23456789ab10, 0xcba9876543120, 0xcba9876534120, 0xcba9875643120, 0xcba9875634120, 0xcba9786543120, 0xcba9786534120, 0xcba9785643120, 0xcba9785634120, 0xcb9a876543120, 0xcb9a876534120, 0xcb9a875643120, 0xcb9a875634120, 0xcb9a786543120, 0xcb9a786534120, 0xcb9a785643120, 0xcb9a785634120, 0xcb87a96543120, 0xcb87a96534120, 0xcb87a95643120, 0xcb87a95634120, 0xcb879a6543120, 0xcb879a6534120, 0xcb879a5643120, 0xcb879a5634120, 0xcb78a96543120, 0xcb78a96534120, 0xcb78a95643120, 0xcb78a95634120, 0xcb789a6543120, 0xcb789a6534120, 0xcb789a5643120, 0xcb789a5634120, 0xcba9658743120, 0xcba9658734120, 0xcba9657843120, 0xcba9657834120, 0xcba9568743120, 0xcba9568734120, 0xcba9567843120, 0xcba9567834120, 0xcb9a658743120, 0xcb9a658734120, 0xcb9a657843120, 0xcb9a657834120, 0xcb9a568743120, 0xcb9a568734120, 0xcb9a567843120, 0xcb9a567834120, 0xcb65a98743120, 0xcb65a98734120, 0xcb65a97843120, 0xcb65a97834120, 0xcb659a8743120, 0xcb659a8734120, 0xcb659a7843120, 0xcb659a7834120, 0xcb56a98743120, 0xcb56a98734120, 0xcb56a97843120, 0xcb56a97834120, 0xcb569a8743120, 0xcb569a8734120, 0xcb569a7843120, 0xcb569a7834120, 0xcb8765a943120, 0xcb8765a934120, 0xcb87659a43120, 0xcb87659a34120, 0xcb8756a943120, 0xcb8756a934120, 0xcb87569a43120, 0xcb87569a34120, 0xcb7865a943120, 0xcb7865a934120, 0xcb78659a43120, 0xcb78659a34120, 0xcb7856a943120, 0xcb7856a934120, 0xcb78569a43120, 0xcb78569a34120, 0xcb6587a943120, 0xcb6587a934120, 0xcb65879a43120, 0xcb65879a34120, 0xcb6578a943120, 0xcb6578a934120, 0xcb65789a43120, 0xcb65789a34120, 0xcb5687a943120, 0xcb5687a934120, 0xcb56879a43120, 0xcb56879a34120, 0xcb5678a943120, 0xcb5678a934120, 0xcb56789a43120, 0xcb56789a34120, 0xcba9874365120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part5_checked : part5.all (fun c => decide (Check c)) = true := by decide +kernel

private def part6 : List Nat := [0xcba9874356120, 0xcba9873465120, 0xcba9873456120, 0xcba9784365120, 0xcba9784356120, 0xcba9783465120, 0xcba9783456120, 0xcb9a874365120, 0xcb9a874356120, 0xcb9a873465120, 0xcb9a873456120, 0xcb9a784365120, 0xcb9a784356120, 0xcb9a783465120, 0xcb9a783456120, 0xcb87a94365120, 0xcb87a94356120, 0xcb87a93465120, 0xcb87a93456120, 0xcb879a4365120, 0xcb879a4356120, 0xcb879a3465120, 0xcb879a3456120, 0xcb78a94365120, 0xcb78a94356120, 0xcb78a93465120, 0xcb78a93456120, 0xcb789a4365120, 0xcb789a4356120, 0xcb789a3465120, 0xcb789a3456120, 0xcba9438765120, 0xcba9438756120, 0xcba9437865120, 0xcba9437856120, 0xcba9348765120, 0xcba9348756120, 0xcba9347865120, 0xcba9347856120, 0xcb9a438765120, 0xcb9a438756120, 0xcb9a437865120, 0xcb9a437856120, 0xcb9a348765120, 0xcb9a348756120, 0xcb9a347865120, 0xcb9a347856120, 0xcb43a98765120, 0xcb43a98756120, 0xcb43a97865120, 0xcb43a97856120, 0xcb439a8765120, 0xcb439a8756120, 0xcb439a7865120, 0xcb439a7856120, 0xcb34a98765120, 0xcb34a98756120, 0xcb34a97865120, 0xcb34a97856120, 0xcb349a8765120, 0xcb349a8756120, 0xcb349a7865120, 0xcb349a7856120, 0xcb8743a965120, 0xcb8743a956120, 0xcb87439a65120, 0xcb87439a56120, 0xcb8734a965120, 0xcb8734a956120, 0xcb87349a65120, 0xcb87349a56120, 0xcb7843a965120, 0xcb7843a956120, 0xcb78439a65120, 0xcb78439a56120, 0xcb7834a965120, 0xcb7834a956120, 0xcb78349a65120, 0xcb78349a56120, 0xcb4387a965120, 0xcb4387a956120, 0xcb43879a65120, 0xcb43879a56120, 0xcb4378a965120, 0xcb4378a956120, 0xcb43789a65120, 0xcb43789a56120, 0xcb3487a965120, 0xcb3487a956120, 0xcb34879a65120, 0xcb34879a56120, 0xcb3478a965120, 0xcb3478a956120, 0xcb34789a65120, 0xcb34789a56120, 0xcba9654387120, 0xcba9654378120, 0xcba9653487120, 0xcba9653478120, 0xcba9564387120, 0xcba9564378120, 0xcba9563487120, 0xcba9563478120, 0xcb9a654387120, 0xcb9a654378120, 0xcb9a653487120, 0xcb9a653478120, 0xcb9a564387120, 0xcb9a564378120, 0xcb9a563487120, 0xcb9a563478120, 0xcb65a94387120, 0xcb65a94378120, 0xcb65a93487120, 0xcb65a93478120, 0xcb659a4387120, 0xcb659a4378120, 0xcb659a3487120, 0xcb659a3478120, 0xcb56a94387120, 0xcb56a94378120, 0xcb56a93487120, 0xcb56a93478120, 0xcb569a4387120, 0xcb569a4378120, 0xcb569a3487120, 0xcb569a3478120, 0xcba9436587120, 0xcba9436578120, 0xcba9435687120, 0xcba9435678120, 0xcba9346587120, 0xcba9346578120, 0xcba9345687120, 0xcba9345678120, 0xcb9a436587120, 0xcb9a436578120, 0xcb9a435687120, 0xcb9a435678120, 0xcb9a346587120, 0xcb9a346578120, 0xcb9a345687120, 0xcb9a345678120, 0xcb43a96587120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part6_checked : part6.all (fun c => decide (Check c)) = true := by decide +kernel

private def part7 : List Nat := [0xcb43a96578120, 0xcb43a95687120, 0xcb43a95678120, 0xcb439a6587120, 0xcb439a6578120, 0xcb439a5687120, 0xcb439a5678120, 0xcb34a96587120, 0xcb34a96578120, 0xcb34a95687120, 0xcb34a95678120, 0xcb349a6587120, 0xcb349a6578120, 0xcb349a5687120, 0xcb349a5678120, 0xcb6543a987120, 0xcb6543a978120, 0xcb65439a87120, 0xcb65439a78120, 0xcb6534a987120, 0xcb6534a978120, 0xcb65349a87120, 0xcb65349a78120, 0xcb5643a987120, 0xcb5643a978120, 0xcb56439a87120, 0xcb56439a78120, 0xcb5634a987120, 0xcb5634a978120, 0xcb56349a87120, 0xcb56349a78120, 0xcb4365a987120, 0xcb4365a978120, 0xcb43659a87120, 0xcb43659a78120, 0xcb4356a987120, 0xcb4356a978120, 0xcb43569a87120, 0xcb43569a78120, 0xcb3465a987120, 0xcb3465a978120, 0xcb34659a87120, 0xcb34659a78120, 0xcb3456a987120, 0xcb3456a978120, 0xcb34569a87120, 0xcb34569a78120, 0xcb876543a9120, 0xcb8765439a120, 0xcb876534a9120, 0xcb8765349a120, 0xcb875643a9120, 0xcb8756439a120, 0xcb875634a9120, 0xcb8756349a120, 0xcb786543a9120, 0xcb7865439a120, 0xcb786534a9120, 0xcb7865349a120, 0xcb785643a9120, 0xcb7856439a120, 0xcb785634a9120, 0xcb7856349a120, 0xcb658743a9120, 0xcb6587439a120, 0xcb658734a9120, 0xcb6587349a120, 0xcb657843a9120, 0xcb6578439a120, 0xcb657834a9120, 0xcb6578349a120, 0xcb568743a9120, 0xcb5687439a120, 0xcb568734a9120, 0xcb5687349a120, 0xcb567843a9120, 0xcb5678439a120, 0xcb567834a9120, 0xcb5678349a120, 0xcb874365a9120, 0xcb8743659a120, 0xcb874356a9120, 0xcb8743569a120, 0xcb873465a9120, 0xcb8734659a120, 0xcb873456a9120, 0xcb8734569a120, 0xcb784365a9120, 0xcb7843659a120, 0xcb784356a9120, 0xcb7843569a120, 0xcb783465a9120, 0xcb7834659a120, 0xcb783456a9120, 0xcb7834569a120, 0xcb438765a9120, 0xcb4387659a120, 0xcb438756a9120, 0xcb4387569a120, 0xcb437865a9120, 0xcb4378659a120, 0xcb437856a9120, 0xcb4378569a120, 0xcb348765a9120, 0xcb3487659a120, 0xcb348756a9120, 0xcb3487569a120, 0xcb347865a9120, 0xcb3478659a120, 0xcb347856a9120, 0xcb3478569a120, 0xcb654387a9120, 0xcb6543879a120, 0xcb654378a9120, 0xcb6543789a120, 0xcb653487a9120, 0xcb6534879a120, 0xcb653478a9120, 0xcb6534789a120, 0xcb564387a9120, 0xcb5643879a120, 0xcb564378a9120, 0xcb5643789a120, 0xcb563487a9120, 0xcb5634879a120, 0xcb563478a9120, 0xcb5634789a120, 0xcb436587a9120, 0xcb4365879a120, 0xcb436578a9120, 0xcb4365789a120, 0xcb435687a9120, 0xcb4356879a120, 0xcb435678a9120, 0xcb4356789a120, 0xcb346587a9120, 0xcb3465879a120, 0xcb346578a9120, 0xcb3465789a120, 0xcb345687a9120, 0xcb3456879a120, 0xcb345678a9120, 0xcb3456789a120, 0xc1a9876543b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part7_checked : part7.all (fun c => decide (Check c)) = true := by decide +kernel

private def part8 : List Nat := [0xc1a9876534b20, 0xc1a9875643b20, 0xc1a9875634b20, 0xc1a9786543b20, 0xc1a9786534b20, 0xc1a9785643b20, 0xc1a9785634b20, 0xc19a876543b20, 0xc19a876534b20, 0xc19a875643b20, 0xc19a875634b20, 0xc19a786543b20, 0xc19a786534b20, 0xc19a785643b20, 0xc19a785634b20, 0xc187a96543b20, 0xc187a96534b20, 0xc187a95643b20, 0xc187a95634b20, 0xc1879a6543b20, 0xc1879a6534b20, 0xc1879a5643b20, 0xc1879a5634b20, 0xc178a96543b20, 0xc178a96534b20, 0xc178a95643b20, 0xc178a95634b20, 0xc1789a6543b20, 0xc1789a6534b20, 0xc1789a5643b20, 0xc1789a5634b20, 0xc1a9658743b20, 0xc1a9658734b20, 0xc1a9657843b20, 0xc1a9657834b20, 0xc1a9568743b20, 0xc1a9568734b20, 0xc1a9567843b20, 0xc1a9567834b20, 0xc19a658743b20, 0xc19a658734b20, 0xc19a657843b20, 0xc19a657834b20, 0xc19a568743b20, 0xc19a568734b20, 0xc19a567843b20, 0xc19a567834b20, 0xc165a98743b20, 0xc165a98734b20, 0xc165a97843b20, 0xc165a97834b20, 0xc1659a8743b20, 0xc1659a8734b20, 0xc1659a7843b20, 0xc1659a7834b20, 0xc156a98743b20, 0xc156a98734b20, 0xc156a97843b20, 0xc156a97834b20, 0xc1569a8743b20, 0xc1569a8734b20, 0xc1569a7843b20, 0xc1569a7834b20, 0xc18765a943b20, 0xc18765a934b20, 0xc187659a43b20, 0xc187659a34b20, 0xc18756a943b20, 0xc18756a934b20, 0xc187569a43b20, 0xc187569a34b20, 0xc17865a943b20, 0xc17865a934b20, 0xc178659a43b20, 0xc178659a34b20, 0xc17856a943b20, 0xc17856a934b20, 0xc178569a43b20, 0xc178569a34b20, 0xc16587a943b20, 0xc16587a934b20, 0xc165879a43b20, 0xc165879a34b20, 0xc16578a943b20, 0xc16578a934b20, 0xc165789a43b20, 0xc165789a34b20, 0xc15687a943b20, 0xc15687a934b20, 0xc156879a43b20, 0xc156879a34b20, 0xc15678a943b20, 0xc15678a934b20, 0xc156789a43b20, 0xc156789a34b20, 0xc1a9874365b20, 0xc1a9874356b20, 0xc1a9873465b20, 0xc1a9873456b20, 0xc1a9784365b20, 0xc1a9784356b20, 0xc1a9783465b20, 0xc1a9783456b20, 0xc19a874365b20, 0xc19a874356b20, 0xc19a873465b20, 0xc19a873456b20, 0xc19a784365b20, 0xc19a784356b20, 0xc19a783465b20, 0xc19a783456b20, 0xc187a94365b20, 0xc187a94356b20, 0xc187a93465b20, 0xc187a93456b20, 0xc1879a4365b20, 0xc1879a4356b20, 0xc1879a3465b20, 0xc1879a3456b20, 0xc178a94365b20, 0xc178a94356b20, 0xc178a93465b20, 0xc178a93456b20, 0xc1789a4365b20, 0xc1789a4356b20, 0xc1789a3465b20, 0xc1789a3456b20, 0xc1a9438765b20, 0xc1a9438756b20, 0xc1a9437865b20, 0xc1a9437856b20, 0xc1a9348765b20, 0xc1a9348756b20, 0xc1a9347865b20, 0xc1a9347856b20, 0xc19a438765b20, 0xc19a438756b20, 0xc19a437865b20, 0xc19a437856b20, 0xc19a348765b20, 0xc19a348756b20, 0xc19a347865b20, 0xc19a347856b20, 0xc143a98765b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part8_checked : part8.all (fun c => decide (Check c)) = true := by decide +kernel

private def part9 : List Nat := [0xc143a98756b20, 0xc143a97865b20, 0xc143a97856b20, 0xc1439a8765b20, 0xc1439a8756b20, 0xc1439a7865b20, 0xc1439a7856b20, 0xc134a98765b20, 0xc134a98756b20, 0xc134a97865b20, 0xc134a97856b20, 0xc1349a8765b20, 0xc1349a8756b20, 0xc1349a7865b20, 0xc1349a7856b20, 0xc18743a965b20, 0xc18743a956b20, 0xc187439a65b20, 0xc187439a56b20, 0xc18734a965b20, 0xc18734a956b20, 0xc187349a65b20, 0xc187349a56b20, 0xc17843a965b20, 0xc17843a956b20, 0xc178439a65b20, 0xc178439a56b20, 0xc17834a965b20, 0xc17834a956b20, 0xc178349a65b20, 0xc178349a56b20, 0xc14387a965b20, 0xc14387a956b20, 0xc143879a65b20, 0xc143879a56b20, 0xc14378a965b20, 0xc14378a956b20, 0xc143789a65b20, 0xc143789a56b20, 0xc13487a965b20, 0xc13487a956b20, 0xc134879a65b20, 0xc134879a56b20, 0xc13478a965b20, 0xc13478a956b20, 0xc134789a65b20, 0xc134789a56b20, 0xc1a9654387b20, 0xc1a9654378b20, 0xc1a9653487b20, 0xc1a9653478b20, 0xc1a9564387b20, 0xc1a9564378b20, 0xc1a9563487b20, 0xc1a9563478b20, 0xc19a654387b20, 0xc19a654378b20, 0xc19a653487b20, 0xc19a653478b20, 0xc19a564387b20, 0xc19a564378b20, 0xc19a563487b20, 0xc19a563478b20, 0xc165a94387b20, 0xc165a94378b20, 0xc165a93487b20, 0xc165a93478b20, 0xc1659a4387b20, 0xc1659a4378b20, 0xc1659a3487b20, 0xc1659a3478b20, 0xc156a94387b20, 0xc156a94378b20, 0xc156a93487b20, 0xc156a93478b20, 0xc1569a4387b20, 0xc1569a4378b20, 0xc1569a3487b20, 0xc1569a3478b20, 0xc1a9436587b20, 0xc1a9436578b20, 0xc1a9435687b20, 0xc1a9435678b20, 0xc1a9346587b20, 0xc1a9346578b20, 0xc1a9345687b20, 0xc1a9345678b20, 0xc19a436587b20, 0xc19a436578b20, 0xc19a435687b20, 0xc19a435678b20, 0xc19a346587b20, 0xc19a346578b20, 0xc19a345687b20, 0xc19a345678b20, 0xc143a96587b20, 0xc143a96578b20, 0xc143a95687b20, 0xc143a95678b20, 0xc1439a6587b20, 0xc1439a6578b20, 0xc1439a5687b20, 0xc1439a5678b20, 0xc134a96587b20, 0xc134a96578b20, 0xc134a95687b20, 0xc134a95678b20, 0xc1349a6587b20, 0xc1349a6578b20, 0xc1349a5687b20, 0xc1349a5678b20, 0xc16543a987b20, 0xc16543a978b20, 0xc165439a87b20, 0xc165439a78b20, 0xc16534a987b20, 0xc16534a978b20, 0xc165349a87b20, 0xc165349a78b20, 0xc15643a987b20, 0xc15643a978b20, 0xc156439a87b20, 0xc156439a78b20, 0xc15634a987b20, 0xc15634a978b20, 0xc156349a87b20, 0xc156349a78b20, 0xc14365a987b20, 0xc14365a978b20, 0xc143659a87b20, 0xc143659a78b20, 0xc14356a987b20, 0xc14356a978b20, 0xc143569a87b20, 0xc143569a78b20, 0xc13465a987b20, 0xc13465a978b20, 0xc134659a87b20, 0xc134659a78b20, 0xc13456a987b20, 0xc13456a978b20, 0xc134569a87b20, 0xc134569a78b20, 0xc1876543a9b20]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part9_checked : part9.all (fun c => decide (Check c)) = true := by decide +kernel

private def part10 : List Nat := [0xc18765439ab20, 0xc1876534a9b20, 0xc18765349ab20, 0xc1875643a9b20, 0xc18756439ab20, 0xc1875634a9b20, 0xc18756349ab20, 0xc1786543a9b20, 0xc17865439ab20, 0xc1786534a9b20, 0xc17865349ab20, 0xc1785643a9b20, 0xc17856439ab20, 0xc1785634a9b20, 0xc17856349ab20, 0xc1658743a9b20, 0xc16587439ab20, 0xc1658734a9b20, 0xc16587349ab20, 0xc1657843a9b20, 0xc16578439ab20, 0xc1657834a9b20, 0xc16578349ab20, 0xc1568743a9b20, 0xc15687439ab20, 0xc1568734a9b20, 0xc15687349ab20, 0xc1567843a9b20, 0xc15678439ab20, 0xc1567834a9b20, 0xc15678349ab20, 0xc1874365a9b20, 0xc18743659ab20, 0xc1874356a9b20, 0xc18743569ab20, 0xc1873465a9b20, 0xc18734659ab20, 0xc1873456a9b20, 0xc18734569ab20, 0xc1784365a9b20, 0xc17843659ab20, 0xc1784356a9b20, 0xc17843569ab20, 0xc1783465a9b20, 0xc17834659ab20, 0xc1783456a9b20, 0xc17834569ab20, 0xc1438765a9b20, 0xc14387659ab20, 0xc1438756a9b20, 0xc14387569ab20, 0xc1437865a9b20, 0xc14378659ab20, 0xc1437856a9b20, 0xc14378569ab20, 0xc1348765a9b20, 0xc13487659ab20, 0xc1348756a9b20, 0xc13487569ab20, 0xc1347865a9b20, 0xc13478659ab20, 0xc1347856a9b20, 0xc13478569ab20, 0xc1654387a9b20, 0xc16543879ab20, 0xc1654378a9b20, 0xc16543789ab20, 0xc1653487a9b20, 0xc16534879ab20, 0xc1653478a9b20, 0xc16534789ab20, 0xc1564387a9b20, 0xc15643879ab20, 0xc1564378a9b20, 0xc15643789ab20, 0xc1563487a9b20, 0xc15634879ab20, 0xc1563478a9b20, 0xc15634789ab20, 0xc1436587a9b20, 0xc14365879ab20, 0xc1436578a9b20, 0xc14365789ab20, 0xc1435687a9b20, 0xc14356879ab20, 0xc1435678a9b20, 0xc14356789ab20, 0xc1346587a9b20, 0xc13465879ab20, 0xc1346578a9b20, 0xc13465789ab20, 0xc1345687a9b20, 0xc13456879ab20, 0xc1345678a9b20, 0xc13456789ab20, 0xc2a98765431b0, 0xc2a98765341b0, 0xc2a98756431b0, 0xc2a98756341b0, 0xc2a97865431b0, 0xc2a97865341b0, 0xc2a97856431b0, 0xc2a97856341b0, 0xc29a8765431b0, 0xc29a8765341b0, 0xc29a8756431b0, 0xc29a8756341b0, 0xc29a7865431b0, 0xc29a7865341b0, 0xc29a7856431b0, 0xc29a7856341b0, 0xc287a965431b0, 0xc287a965341b0, 0xc287a956431b0, 0xc287a956341b0, 0xc2879a65431b0, 0xc2879a65341b0, 0xc2879a56431b0, 0xc2879a56341b0, 0xc278a965431b0, 0xc278a965341b0, 0xc278a956431b0, 0xc278a956341b0, 0xc2789a65431b0, 0xc2789a65341b0, 0xc2789a56431b0, 0xc2789a56341b0, 0xc2a96587431b0, 0xc2a96587341b0, 0xc2a96578431b0, 0xc2a96578341b0, 0xc2a95687431b0, 0xc2a95687341b0, 0xc2a95678431b0, 0xc2a95678341b0, 0xc29a6587431b0, 0xc29a6587341b0, 0xc29a6578431b0, 0xc29a6578341b0, 0xc29a5687431b0, 0xc29a5687341b0, 0xc29a5678431b0, 0xc29a5678341b0, 0xc265a987431b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part10_checked : part10.all (fun c => decide (Check c)) = true := by decide +kernel

private def part11 : List Nat := [0xc265a987341b0, 0xc265a978431b0, 0xc265a978341b0, 0xc2659a87431b0, 0xc2659a87341b0, 0xc2659a78431b0, 0xc2659a78341b0, 0xc256a987431b0, 0xc256a987341b0, 0xc256a978431b0, 0xc256a978341b0, 0xc2569a87431b0, 0xc2569a87341b0, 0xc2569a78431b0, 0xc2569a78341b0, 0xc28765a9431b0, 0xc28765a9341b0, 0xc287659a431b0, 0xc287659a341b0, 0xc28756a9431b0, 0xc28756a9341b0, 0xc287569a431b0, 0xc287569a341b0, 0xc27865a9431b0, 0xc27865a9341b0, 0xc278659a431b0, 0xc278659a341b0, 0xc27856a9431b0, 0xc27856a9341b0, 0xc278569a431b0, 0xc278569a341b0, 0xc26587a9431b0, 0xc26587a9341b0, 0xc265879a431b0, 0xc265879a341b0, 0xc26578a9431b0, 0xc26578a9341b0, 0xc265789a431b0, 0xc265789a341b0, 0xc25687a9431b0, 0xc25687a9341b0, 0xc256879a431b0, 0xc256879a341b0, 0xc25678a9431b0, 0xc25678a9341b0, 0xc256789a431b0, 0xc256789a341b0, 0xc2a98743651b0, 0xc2a98743561b0, 0xc2a98734651b0, 0xc2a98734561b0, 0xc2a97843651b0, 0xc2a97843561b0, 0xc2a97834651b0, 0xc2a97834561b0, 0xc29a8743651b0, 0xc29a8743561b0, 0xc29a8734651b0, 0xc29a8734561b0, 0xc29a7843651b0, 0xc29a7843561b0, 0xc29a7834651b0, 0xc29a7834561b0, 0xc287a943651b0, 0xc287a943561b0, 0xc287a934651b0, 0xc287a934561b0, 0xc2879a43651b0, 0xc2879a43561b0, 0xc2879a34651b0, 0xc2879a34561b0, 0xc278a943651b0, 0xc278a943561b0, 0xc278a934651b0, 0xc278a934561b0, 0xc2789a43651b0, 0xc2789a43561b0, 0xc2789a34651b0, 0xc2789a34561b0, 0xc2a94387651b0, 0xc2a94387561b0, 0xc2a94378651b0, 0xc2a94378561b0, 0xc2a93487651b0, 0xc2a93487561b0, 0xc2a93478651b0, 0xc2a93478561b0, 0xc29a4387651b0, 0xc29a4387561b0, 0xc29a4378651b0, 0xc29a4378561b0, 0xc29a3487651b0, 0xc29a3487561b0, 0xc29a3478651b0, 0xc29a3478561b0, 0xc243a987651b0, 0xc243a987561b0, 0xc243a978651b0, 0xc243a978561b0, 0xc2439a87651b0, 0xc2439a87561b0, 0xc2439a78651b0, 0xc2439a78561b0, 0xc234a987651b0, 0xc234a987561b0, 0xc234a978651b0, 0xc234a978561b0, 0xc2349a87651b0, 0xc2349a87561b0, 0xc2349a78651b0, 0xc2349a78561b0, 0xc28743a9651b0, 0xc28743a9561b0, 0xc287439a651b0, 0xc287439a561b0, 0xc28734a9651b0, 0xc28734a9561b0, 0xc287349a651b0, 0xc287349a561b0, 0xc27843a9651b0, 0xc27843a9561b0, 0xc278439a651b0, 0xc278439a561b0, 0xc27834a9651b0, 0xc27834a9561b0, 0xc278349a651b0, 0xc278349a561b0, 0xc24387a9651b0, 0xc24387a9561b0, 0xc243879a651b0, 0xc243879a561b0, 0xc24378a9651b0, 0xc24378a9561b0, 0xc243789a651b0, 0xc243789a561b0, 0xc23487a9651b0, 0xc23487a9561b0, 0xc234879a651b0, 0xc234879a561b0, 0xc23478a9651b0, 0xc23478a9561b0, 0xc234789a651b0, 0xc234789a561b0, 0xc2a96543871b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part11_checked : part11.all (fun c => decide (Check c)) = true := by decide +kernel

private def part12 : List Nat := [0xc2a96543781b0, 0xc2a96534871b0, 0xc2a96534781b0, 0xc2a95643871b0, 0xc2a95643781b0, 0xc2a95634871b0, 0xc2a95634781b0, 0xc29a6543871b0, 0xc29a6543781b0, 0xc29a6534871b0, 0xc29a6534781b0, 0xc29a5643871b0, 0xc29a5643781b0, 0xc29a5634871b0, 0xc29a5634781b0, 0xc265a943871b0, 0xc265a943781b0, 0xc265a934871b0, 0xc265a934781b0, 0xc2659a43871b0, 0xc2659a43781b0, 0xc2659a34871b0, 0xc2659a34781b0, 0xc256a943871b0, 0xc256a943781b0, 0xc256a934871b0, 0xc256a934781b0, 0xc2569a43871b0, 0xc2569a43781b0, 0xc2569a34871b0, 0xc2569a34781b0, 0xc2a94365871b0, 0xc2a94365781b0, 0xc2a94356871b0, 0xc2a94356781b0, 0xc2a93465871b0, 0xc2a93465781b0, 0xc2a93456871b0, 0xc2a93456781b0, 0xc29a4365871b0, 0xc29a4365781b0, 0xc29a4356871b0, 0xc29a4356781b0, 0xc29a3465871b0, 0xc29a3465781b0, 0xc29a3456871b0, 0xc29a3456781b0, 0xc243a965871b0, 0xc243a965781b0, 0xc243a956871b0, 0xc243a956781b0, 0xc2439a65871b0, 0xc2439a65781b0, 0xc2439a56871b0, 0xc2439a56781b0, 0xc234a965871b0, 0xc234a965781b0, 0xc234a956871b0, 0xc234a956781b0, 0xc2349a65871b0, 0xc2349a65781b0, 0xc2349a56871b0, 0xc2349a56781b0, 0xc26543a9871b0, 0xc26543a9781b0, 0xc265439a871b0, 0xc265439a781b0, 0xc26534a9871b0, 0xc26534a9781b0, 0xc265349a871b0, 0xc265349a781b0, 0xc25643a9871b0, 0xc25643a9781b0, 0xc256439a871b0, 0xc256439a781b0, 0xc25634a9871b0, 0xc25634a9781b0, 0xc256349a871b0, 0xc256349a781b0, 0xc24365a9871b0, 0xc24365a9781b0, 0xc243659a871b0, 0xc243659a781b0, 0xc24356a9871b0, 0xc24356a9781b0, 0xc243569a871b0, 0xc243569a781b0, 0xc23465a9871b0, 0xc23465a9781b0, 0xc234659a871b0, 0xc234659a781b0, 0xc23456a9871b0, 0xc23456a9781b0, 0xc234569a871b0, 0xc234569a781b0, 0xc2876543a91b0, 0xc28765439a1b0, 0xc2876534a91b0, 0xc28765349a1b0, 0xc2875643a91b0, 0xc28756439a1b0, 0xc2875634a91b0, 0xc28756349a1b0, 0xc2786543a91b0, 0xc27865439a1b0, 0xc2786534a91b0, 0xc27865349a1b0, 0xc2785643a91b0, 0xc27856439a1b0, 0xc2785634a91b0, 0xc27856349a1b0, 0xc2658743a91b0, 0xc26587439a1b0, 0xc2658734a91b0, 0xc26587349a1b0, 0xc2657843a91b0, 0xc26578439a1b0, 0xc2657834a91b0, 0xc26578349a1b0, 0xc2568743a91b0, 0xc25687439a1b0, 0xc2568734a91b0, 0xc25687349a1b0, 0xc2567843a91b0, 0xc25678439a1b0, 0xc2567834a91b0, 0xc25678349a1b0, 0xc2874365a91b0, 0xc28743659a1b0, 0xc2874356a91b0, 0xc28743569a1b0, 0xc2873465a91b0, 0xc28734659a1b0, 0xc2873456a91b0, 0xc28734569a1b0, 0xc2784365a91b0, 0xc27843659a1b0, 0xc2784356a91b0, 0xc27843569a1b0, 0xc2783465a91b0, 0xc27834659a1b0, 0xc2783456a91b0, 0xc27834569a1b0, 0xc2438765a91b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part12_checked : part12.all (fun c => decide (Check c)) = true := by decide +kernel

private def part13 : List Nat := [0xc24387659a1b0, 0xc2438756a91b0, 0xc24387569a1b0, 0xc2437865a91b0, 0xc24378659a1b0, 0xc2437856a91b0, 0xc24378569a1b0, 0xc2348765a91b0, 0xc23487659a1b0, 0xc2348756a91b0, 0xc23487569a1b0, 0xc2347865a91b0, 0xc23478659a1b0, 0xc2347856a91b0, 0xc23478569a1b0, 0xc2654387a91b0, 0xc26543879a1b0, 0xc2654378a91b0, 0xc26543789a1b0, 0xc2653487a91b0, 0xc26534879a1b0, 0xc2653478a91b0, 0xc26534789a1b0, 0xc2564387a91b0, 0xc25643879a1b0, 0xc2564378a91b0, 0xc25643789a1b0, 0xc2563487a91b0, 0xc25634879a1b0, 0xc2563478a91b0, 0xc25634789a1b0, 0xc2436587a91b0, 0xc24365879a1b0, 0xc2436578a91b0, 0xc24365789a1b0, 0xc2435687a91b0, 0xc24356879a1b0, 0xc2435678a91b0, 0xc24356789a1b0, 0xc2346587a91b0, 0xc23465879a1b0, 0xc2346578a91b0, 0xc23465789a1b0, 0xc2345687a91b0, 0xc23456879a1b0, 0xc2345678a91b0, 0xc23456789a1b0, 0xc1a98765432b0, 0xc1a98765342b0, 0xc1a98756432b0, 0xc1a98756342b0, 0xc1a97865432b0, 0xc1a97865342b0, 0xc1a97856432b0, 0xc1a97856342b0, 0xc19a8765432b0, 0xc19a8765342b0, 0xc19a8756432b0, 0xc19a8756342b0, 0xc19a7865432b0, 0xc19a7865342b0, 0xc19a7856432b0, 0xc19a7856342b0, 0xc187a965432b0, 0xc187a965342b0, 0xc187a956432b0, 0xc187a956342b0, 0xc1879a65432b0, 0xc1879a65342b0, 0xc1879a56432b0, 0xc1879a56342b0, 0xc178a965432b0, 0xc178a965342b0, 0xc178a956432b0, 0xc178a956342b0, 0xc1789a65432b0, 0xc1789a65342b0, 0xc1789a56432b0, 0xc1789a56342b0, 0xc1a96587432b0, 0xc1a96587342b0, 0xc1a96578432b0, 0xc1a96578342b0, 0xc1a95687432b0, 0xc1a95687342b0, 0xc1a95678432b0, 0xc1a95678342b0, 0xc19a6587432b0, 0xc19a6587342b0, 0xc19a6578432b0, 0xc19a6578342b0, 0xc19a5687432b0, 0xc19a5687342b0, 0xc19a5678432b0, 0xc19a5678342b0, 0xc165a987432b0, 0xc165a987342b0, 0xc165a978432b0, 0xc165a978342b0, 0xc1659a87432b0, 0xc1659a87342b0, 0xc1659a78432b0, 0xc1659a78342b0, 0xc156a987432b0, 0xc156a987342b0, 0xc156a978432b0, 0xc156a978342b0, 0xc1569a87432b0, 0xc1569a87342b0, 0xc1569a78432b0, 0xc1569a78342b0, 0xc18765a9432b0, 0xc18765a9342b0, 0xc187659a432b0, 0xc187659a342b0, 0xc18756a9432b0, 0xc18756a9342b0, 0xc187569a432b0, 0xc187569a342b0, 0xc17865a9432b0, 0xc17865a9342b0, 0xc178659a432b0, 0xc178659a342b0, 0xc17856a9432b0, 0xc17856a9342b0, 0xc178569a432b0, 0xc178569a342b0, 0xc16587a9432b0, 0xc16587a9342b0, 0xc165879a432b0, 0xc165879a342b0, 0xc16578a9432b0, 0xc16578a9342b0, 0xc165789a432b0, 0xc165789a342b0, 0xc15687a9432b0, 0xc15687a9342b0, 0xc156879a432b0, 0xc156879a342b0, 0xc15678a9432b0, 0xc15678a9342b0, 0xc156789a432b0, 0xc156789a342b0, 0xc1a98743652b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part13_checked : part13.all (fun c => decide (Check c)) = true := by decide +kernel

private def part14 : List Nat := [0xc1a98743562b0, 0xc1a98734652b0, 0xc1a98734562b0, 0xc1a97843652b0, 0xc1a97843562b0, 0xc1a97834652b0, 0xc1a97834562b0, 0xc19a8743652b0, 0xc19a8743562b0, 0xc19a8734652b0, 0xc19a8734562b0, 0xc19a7843652b0, 0xc19a7843562b0, 0xc19a7834652b0, 0xc19a7834562b0, 0xc187a943652b0, 0xc187a943562b0, 0xc187a934652b0, 0xc187a934562b0, 0xc1879a43652b0, 0xc1879a43562b0, 0xc1879a34652b0, 0xc1879a34562b0, 0xc178a943652b0, 0xc178a943562b0, 0xc178a934652b0, 0xc178a934562b0, 0xc1789a43652b0, 0xc1789a43562b0, 0xc1789a34652b0, 0xc1789a34562b0, 0xc1a94387652b0, 0xc1a94387562b0, 0xc1a94378652b0, 0xc1a94378562b0, 0xc1a93487652b0, 0xc1a93487562b0, 0xc1a93478652b0, 0xc1a93478562b0, 0xc19a4387652b0, 0xc19a4387562b0, 0xc19a4378652b0, 0xc19a4378562b0, 0xc19a3487652b0, 0xc19a3487562b0, 0xc19a3478652b0, 0xc19a3478562b0, 0xc143a987652b0, 0xc143a987562b0, 0xc143a978652b0, 0xc143a978562b0, 0xc1439a87652b0, 0xc1439a87562b0, 0xc1439a78652b0, 0xc1439a78562b0, 0xc134a987652b0, 0xc134a987562b0, 0xc134a978652b0, 0xc134a978562b0, 0xc1349a87652b0, 0xc1349a87562b0, 0xc1349a78652b0, 0xc1349a78562b0, 0xc18743a9652b0, 0xc18743a9562b0, 0xc187439a652b0, 0xc187439a562b0, 0xc18734a9652b0, 0xc18734a9562b0, 0xc187349a652b0, 0xc187349a562b0, 0xc17843a9652b0, 0xc17843a9562b0, 0xc178439a652b0, 0xc178439a562b0, 0xc17834a9652b0, 0xc17834a9562b0, 0xc178349a652b0, 0xc178349a562b0, 0xc14387a9652b0, 0xc14387a9562b0, 0xc143879a652b0, 0xc143879a562b0, 0xc14378a9652b0, 0xc14378a9562b0, 0xc143789a652b0, 0xc143789a562b0, 0xc13487a9652b0, 0xc13487a9562b0, 0xc134879a652b0, 0xc134879a562b0, 0xc13478a9652b0, 0xc13478a9562b0, 0xc134789a652b0, 0xc134789a562b0, 0xc1a96543872b0, 0xc1a96543782b0, 0xc1a96534872b0, 0xc1a96534782b0, 0xc1a95643872b0, 0xc1a95643782b0, 0xc1a95634872b0, 0xc1a95634782b0, 0xc19a6543872b0, 0xc19a6543782b0, 0xc19a6534872b0, 0xc19a6534782b0, 0xc19a5643872b0, 0xc19a5643782b0, 0xc19a5634872b0, 0xc19a5634782b0, 0xc165a943872b0, 0xc165a943782b0, 0xc165a934872b0, 0xc165a934782b0, 0xc1659a43872b0, 0xc1659a43782b0, 0xc1659a34872b0, 0xc1659a34782b0, 0xc156a943872b0, 0xc156a943782b0, 0xc156a934872b0, 0xc156a934782b0, 0xc1569a43872b0, 0xc1569a43782b0, 0xc1569a34872b0, 0xc1569a34782b0, 0xc1a94365872b0, 0xc1a94365782b0, 0xc1a94356872b0, 0xc1a94356782b0, 0xc1a93465872b0, 0xc1a93465782b0, 0xc1a93456872b0, 0xc1a93456782b0, 0xc19a4365872b0, 0xc19a4365782b0, 0xc19a4356872b0, 0xc19a4356782b0, 0xc19a3465872b0, 0xc19a3465782b0, 0xc19a3456872b0, 0xc19a3456782b0, 0xc143a965872b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part14_checked : part14.all (fun c => decide (Check c)) = true := by decide +kernel

private def part15 : List Nat := [0xc143a965782b0, 0xc143a956872b0, 0xc143a956782b0, 0xc1439a65872b0, 0xc1439a65782b0, 0xc1439a56872b0, 0xc1439a56782b0, 0xc134a965872b0, 0xc134a965782b0, 0xc134a956872b0, 0xc134a956782b0, 0xc1349a65872b0, 0xc1349a65782b0, 0xc1349a56872b0, 0xc1349a56782b0, 0xc16543a9872b0, 0xc16543a9782b0, 0xc165439a872b0, 0xc165439a782b0, 0xc16534a9872b0, 0xc16534a9782b0, 0xc165349a872b0, 0xc165349a782b0, 0xc15643a9872b0, 0xc15643a9782b0, 0xc156439a872b0, 0xc156439a782b0, 0xc15634a9872b0, 0xc15634a9782b0, 0xc156349a872b0, 0xc156349a782b0, 0xc14365a9872b0, 0xc14365a9782b0, 0xc143659a872b0, 0xc143659a782b0, 0xc14356a9872b0, 0xc14356a9782b0, 0xc143569a872b0, 0xc143569a782b0, 0xc13465a9872b0, 0xc13465a9782b0, 0xc134659a872b0, 0xc134659a782b0, 0xc13456a9872b0, 0xc13456a9782b0, 0xc134569a872b0, 0xc134569a782b0, 0xc1876543a92b0, 0xc18765439a2b0, 0xc1876534a92b0, 0xc18765349a2b0, 0xc1875643a92b0, 0xc18756439a2b0, 0xc1875634a92b0, 0xc18756349a2b0, 0xc1786543a92b0, 0xc17865439a2b0, 0xc1786534a92b0, 0xc17865349a2b0, 0xc1785643a92b0, 0xc17856439a2b0, 0xc1785634a92b0, 0xc17856349a2b0, 0xc1658743a92b0, 0xc16587439a2b0, 0xc1658734a92b0, 0xc16587349a2b0, 0xc1657843a92b0, 0xc16578439a2b0, 0xc1657834a92b0, 0xc16578349a2b0, 0xc1568743a92b0, 0xc15687439a2b0, 0xc1568734a92b0, 0xc15687349a2b0, 0xc1567843a92b0, 0xc15678439a2b0, 0xc1567834a92b0, 0xc15678349a2b0, 0xc1874365a92b0, 0xc18743659a2b0, 0xc1874356a92b0, 0xc18743569a2b0, 0xc1873465a92b0, 0xc18734659a2b0, 0xc1873456a92b0, 0xc18734569a2b0, 0xc1784365a92b0, 0xc17843659a2b0, 0xc1784356a92b0, 0xc17843569a2b0, 0xc1783465a92b0, 0xc17834659a2b0, 0xc1783456a92b0, 0xc17834569a2b0, 0xc1438765a92b0, 0xc14387659a2b0, 0xc1438756a92b0, 0xc14387569a2b0, 0xc1437865a92b0, 0xc14378659a2b0, 0xc1437856a92b0, 0xc14378569a2b0, 0xc1348765a92b0, 0xc13487659a2b0, 0xc1348756a92b0, 0xc13487569a2b0, 0xc1347865a92b0, 0xc13478659a2b0, 0xc1347856a92b0, 0xc13478569a2b0, 0xc1654387a92b0, 0xc16543879a2b0, 0xc1654378a92b0, 0xc16543789a2b0, 0xc1653487a92b0, 0xc16534879a2b0, 0xc1653478a92b0, 0xc16534789a2b0, 0xc1564387a92b0, 0xc15643879a2b0, 0xc1564378a92b0, 0xc15643789a2b0, 0xc1563487a92b0, 0xc15634879a2b0, 0xc1563478a92b0, 0xc15634789a2b0, 0xc1436587a92b0, 0xc14365879a2b0, 0xc1436578a92b0, 0xc14365789a2b0, 0xc1435687a92b0, 0xc14356879a2b0, 0xc1435678a92b0, 0xc14356789a2b0, 0xc1346587a92b0, 0xc13465879a2b0, 0xc1346578a92b0, 0xc13465789a2b0, 0xc1345687a92b0, 0xc13456879a2b0, 0xc1345678a92b0, 0xc13456789a2b0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem part15_checked : part15.all (fun c => decide (Check c)) = true := by decide +kernel

private def codes : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15

theorem checked : codes.all (fun c => decide (Check c)) = true := by
  simp only [codes,List.all_append,part0_checked,part1_checked,part2_checked,part3_checked,part4_checked,part5_checked,part6_checked,part7_checked,part8_checked,part9_checked,part10_checked,part11_checked,part12_checked,part13_checked,part14_checked,part15_checked,Bool.and_self]

private def preserves (e : Fin 13 ≃ Fin 13) : Prop :=
  e 0 = 0 ∧ petals.image (Finset.image e) = petals ∧ base.image e = base

theorem equivalence (code : Nat) (hc : code ∈ codes) :
    ∃ e : Fin 13 ≃ Fin 13, (e : Fin 13 → Fin 13) = label code ∧ preserves e := by
  obtain ⟨hn,he0,heP,heB⟩ := of_decide_eq_true (List.all_eq_true.mp checked code hc)
  let e := Equiv.ofBijective (label code) (Finite.injective_iff_bijective.mp (List.nodup_ofFn.mp hn))
  exact ⟨e,rfl,he0,heP,heB⟩

theorem preserves_refl : preserves (Equiv.refl (Fin 13)) := by
  refine ⟨rfl,?_,by simp⟩
  have hf : (Finset.image (Equiv.refl (Fin 13)) : Block → Block) = id := by
    funext A
    exact Finset.image_id
  rw [hf,Finset.image_id]

theorem preserves_trans {e f : Fin 13 ≃ Fin 13} (he : preserves e) (hf : preserves f) :
    preserves (e.trans f) := by
  obtain ⟨he0,heP,heB⟩ := he
  obtain ⟨hf0,hfP,hfB⟩ := hf
  have h : (Finset.image (e.trans f) : Block → Block) =
      Finset.image f ∘ Finset.image e := by
    funext A
    change A.image (fun x => f (e x)) = (A.image e).image f
    rw [image_image]
    rfl
  refine ⟨?_,?_,?_⟩
  · change f (e 0) = 0
    rw [he0,hf0]
  · rw [h,← image_image,heP,hfP]
  · rw [h,Function.comp_apply,heB,hfB]

theorem minimal (D : Finset Block) :
    ∃ e : Fin 13 ≃ Fin 13, preserves e ∧
      ∀ q, preserves q → key (D.image (Finset.image e)) ≤
        key ((D.image (Finset.image e)).image (Finset.image q)) := by
  let Good (n : Nat) := ∃ r : Fin 13 ≃ Fin 13, preserves r ∧ key (D.image (Finset.image r)) = n
  have h : ∃ n, Good n := ⟨_,Equiv.refl _,preserves_refl,rfl⟩
  obtain ⟨e,he,hkey⟩ := Nat.find_spec h
  refine ⟨e,he,fun q hq => ?_⟩
  rw [hkey]
  have heq : (D.image (Finset.image e)).image (Finset.image q) = D.image (Finset.image (e.trans q)) := by
    rw [image_image]
    congr 1
    funext A
    change (A.image e).image q = A.image (fun x => q (e x))
    rw [image_image]
    rfl
  rw [heq]
  exact Nat.find_min' h ⟨e.trans q,preserves_trans he hq,rfl⟩

end E19StarInsidePermutations
end
section
/- Explicit 13-colorings of the last nonempty meeting-singleton layouts. -/

namespace E19TwelveExplicit

private def allPairs : List Nat := (List.range 13).flatMap fun i =>
  ((List.range 13).drop (i+1)).map fun j => (1 <<< i) ||| (1 <<< j)

private def completion (L : List Nat) : List Nat :=
  L ++ allPairs.filter fun e => L.all fun b => Nat.land e b != e

private def labels (count pack : Nat) : List Nat :=
  (List.range count).map fun i => (pack >>> (4*i)) % 16

private def separated (xs : List (Nat × Nat)) (color : Nat) (used : Nat) : Bool :=
  match xs with
  | [] => true
  | (b,c) :: rest =>
      if c == color then (Nat.land b used == 0) && separated rest color (Nat.lor b used)
      else separated rest color used

private def verify (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) &&
    (List.range 13).all fun c => separated (E.zip cs) c 0

private theorem separated_lor {a b c : Nat} (h : Nat.land a (Nat.lor b c) = 0) :
    Nat.land a b = 0 ∧ Nat.land a c = 0 := by
  change a &&& (b ||| c) = 0 at h
  have hh (i : Nat) : (a.testBit i && (b.testBit i || c.testBit i)) = false := by
    rw [← Nat.testBit_lor,← Nat.testBit_land,h,Nat.zero_testBit]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    change (a &&& b).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_land,Nat.zero_testBit]
    have hi := hh i
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · apply Nat.eq_of_testBit_eq
    intro i
    change (a &&& c).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_land,Nat.zero_testBit]
    have hi := hh i
    cases h1 : a.testBit i <;> cases h2 : c.testBit i <;> simp_all


private lemma separated_tail (xs : List (Nat × Nat)) (c u : Nat)
    (h : separated xs c u = true) :
    ∀ x ∈ xs, x.2 = c → Nat.land x.1 u = 0 := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    unfold separated at h
    split at h
    next ht =>
      have hx := Bool.and_eq_true_iff.mp h
      intro y hy hcolor
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact beq_iff_eq.mp hx.1
      · have hz := ih _ hx.2 y hy hcolor
        exact (separated_lor hz).2
    next ht =>
      intro y hy hcolor
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact False.elim (ht (beq_iff_eq.mpr hcolor))
      · exact ih _ h y hy hcolor

private lemma separated_pairs (xs : List (Nat × Nat)) (c u : Nat)
    (h : separated xs c u = true) :
    xs.Pairwise (fun x y => x.2 = c → y.2 = c → Nat.land x.1 y.1 = 0) := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    unfold separated at h
    apply List.pairwise_cons.mpr
    split at h
    next ht =>
      have hx := Bool.and_eq_true_iff.mp h
      refine ⟨?_, ih _ hx.2⟩
      intro y hy _ hyc
      have hz := separated_tail xs c (Nat.lor x.1 u) hx.2 y hy hyc
      change x.1 &&& y.1 = 0
      rw [Nat.land_comm]
      exact (separated_lor hz).1
    next ht =>
      exact ⟨fun y hy hxc hyc => False.elim (ht (beq_iff_eq.mpr hxc)),ih _ h⟩

theorem verify_separated (layout : List Nat) (pack : Nat) (h : verify layout pack = true)
    (c : Nat) (hc : c < 13) :
    ((completion layout).zip (labels (completion layout).length pack)).Pairwise
      (fun x y => x.2 = c → y.2 = c → Nat.land x.1 y.1 = 0) := by
  obtain ⟨_, hcheck⟩ := Bool.and_eq_true_iff.mp h
  exact separated_pairs _ _ 0 (List.all_eq_true.mp hcheck c (List.mem_range.mpr hc))


end E19TwelveExplicit
end
section
/- Transport a checked finite coloring to actual blocks. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition E19TwelvePartition E19TwelveExplicit

namespace E19TwelveExplicitTransfer

private theorem encode_inj : Function.Injective encodeBlock := by
  intro A B h
  ext v
  have hh := congrArg (fun a : Nat => a.testBit v.val) h
  rw [point_test,point_test] at hh
  by_cases hv : v ∈ A <;> simp_all

private theorem intersection_nonzero (A B : Block) (h : (A ∩ B).Nonempty) :
    Nat.land (encodeBlock A) (encodeBlock B) ≠ 0 := by
  intro hz
  obtain ⟨v,hv⟩ := h
  obtain ⟨hA,hB⟩ := mem_inter.mp hv
  have ht := congrArg (fun a : Nat => a.testBit v.val) hz
  change ((encodeBlock A) &&& (encodeBlock B)).testBit v.val = _ at ht
  simp [Nat.testBit_land,point_test,hA,hB] at ht

private theorem encode_pair (i j : Fin 13) :
    encodeBlock {i,j} = (1 <<< i.val) ||| (1 <<< j.val) := by
  apply Nat.eq_of_testBit_eq
  intro n
  have he (ps : List (Fin 13)) :
      (encodePoints ps).testBit n = decide (∃ v ∈ ps, v.val = n) := by
    induction ps with
    | nil => simp [encodePoints]
    | cons p ps ih =>
      simp [encodePoints,Nat.testBit_or,Nat.testBit_two_pow,ih,List.mem_cons,
        or_and_right,exists_or]
  rw [encodeBlock,he,Nat.testBit_or,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.testBit_two_pow,Nat.testBit_two_pow,← Bool.decide_or]
  apply Bool.decide_congr
  simp only [blockPoints,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]

private theorem mem_allPairs (A : Block) (hA : A.card = 2) : encodeBlock A ∈ allPairs := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hA
  suffices h : ∀ (i j : Fin 13), i < j → encodeBlock {i,j} ∈ allPairs by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact h i j hij
    · rw [pair_comm]
      exact h j i hji
  intro i j hij
  rw [encode_pair]
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨j.val,?_,rfl⟩⟩
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨j.val-(i.val+1),by simp; omega,?_⟩
  rw [List.getElem_range]
  omega

private theorem subset_of_land (A B : Block)
    (h : Nat.land (encodeBlock A) (encodeBlock B) = encodeBlock A) : A ⊆ B := by
  intro v hv
  have ht := congrArg (fun a : Nat => a.testBit v.val) h
  change ((encodeBlock A) &&& (encodeBlock B)).testBit v.val = _ at ht
  simpa [Nat.testBit_land,point_test,hv] using ht

theorem completion_contains (L : Finset Block) (large : List Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlarge : ∀ A ∈ L, 3 ≤ A.card → A ∈ large)
    (hlin : ∀ A ∈ L, ∀ B ∈ large, (A ∩ B).card ≤ 1 ∨ A = B) :
    ∀ A ∈ L, encodeBlock A ∈ completion (large.map encodeBlock) := by
  intro A hA
  apply List.mem_append.mpr
  by_cases ha : A ∈ large
  · exact Or.inl (List.mem_map_of_mem ha)
  · have hcard : A.card = 2 := by
      have hl := hsize A hA
      by_contra hn
      exact ha (hlarge A hA (by omega))
    refine Or.inr (List.mem_filter.mpr ⟨mem_allPairs A hcard,List.all_eq_true.mpr ?_⟩)
    intro n hn
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hn
    apply bne_iff_ne.mpr
    intro hsub
    have he := subset_of_land A B hsub
    rcases hlin A hA B hB with h | rfl
    · rw [inter_eq_left.mpr he,hcard] at h
      omega
    · exact ha hB

set_option maxHeartbeats 1200000 in
theorem transport (L : Finset Block) (layout : List Nat) (pack : Nat)
    (h : verify layout pack = true)
    (hmem : ∀ A ∈ L, encodeBlock A ∈ completion layout) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let E := completion layout
  let C := labels E.length pack
  have hlen : C.length = E.length := by simp [C,labels]
  have hcol : ∀ x ∈ C, x < 13 := by
    intro x hx
    exact Nat.blt_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 x hx)
  let idx (A : ↑L) : Fin E.length :=
    ⟨E.idxOf (encodeBlock A.1),List.idxOf_lt_length_of_mem (hmem A.1 A.2)⟩
  have he (A : ↑L) : E[(idx A).val] = encodeBlock A.1 := by
    exact List.getElem_idxOf (idx A).isLt
  have hidx : Function.Injective idx := by
    intro A B hh
    exact Subtype.ext (encode_inj ((he A).symm.trans (hh ▸ he B)))
  let colors (i : Fin E.length) := C[i.val]'(hlen.symm ▸ i.isLt)
  let c (A : ↑L) : Fin 13 := ⟨colors (idx A),hcol _ (List.getElem_mem _)⟩
  refine ⟨c,?_⟩
  have hzip : (E.zip C).length = E.length := by simp [List.length_zip,hlen]
  have hz (i : Fin E.length) : (E.zip C)[i.val]'(hzip.symm ▸ i.isLt) = (E[i.val],colors i) := by
    simp [List.getElem_zip,colors]
  have hlt (A B : ↑L) (hAB : idx A < idx B) (hABcol : c A = c B) :
      Nat.land (encodeBlock A.1) (encodeBlock B.1) = 0 := by
    have hh := List.pairwise_iff_getElem.mp
      (verify_separated layout pack h (c A).val (c A).isLt)
      (idx A).val (idx B).val (hzip.symm ▸ (idx A).isLt) (hzip.symm ▸ (idx B).isLt) hAB
    change (((E.zip C)[(idx A).val]).2 = (c A).val →
      ((E.zip C)[(idx B).val]).2 = (c A).val →
      Nat.land ((E.zip C)[(idx A).val]).1 ((E.zip C)[(idx B).val]).1 = 0) at hh
    rw [hz (idx A),hz (idx B),he A,he B] at hh
    exact hh rfl (congrArg Fin.val hABcol.symm)
  intro A B hab hint heq
  rcases lt_or_gt_of_ne (fun he => hab (hidx he)) with hx | hx
  · exact intersection_nonzero A.1 B.1 hint (hlt A B hx heq)
  · exact intersection_nonzero B.1 A.1 (by simpa [inter_comm] using hint) (hlt B A hx heq.symm)

end E19TwelveExplicitTransfer
end
section
/- Transfer checked full colorings of relabeled star layouts to the original blocks. -/

open Finset
open scoped Classical
open E19H3Case5BitPartition (Block encodeBlock)

namespace E19StarColorTransport

set_option maxHeartbeats 1500000 in
theorem color (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (large : List Block)
    (hlarge : ∀ B, B ∈ large ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B)
    (pack : Nat) (hcheck : E19TwelveExplicit.verify (large.map encodeBlock) pack = true) :
    ∃ C : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B := by
  let f (A : Block) := A.image e
  let M := L.image f
  have hcard (A : Block) : (f A).card = A.card := card_image_of_injective _ e.injective
  have hm (A : Block) (hA : A ∈ L) : f A ∈ M := mem_image_of_mem f hA
  have hMsize (A : Block) (hA : A ∈ M) : 2 ≤ A.card := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (hcard B).symm ▸ hsize B hB
  have hMlarge (A : Block) (hA : A ∈ M) (hA3 : 3 ≤ A.card) : A ∈ large := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [hcard] at hA3
    exact (hlarge _).mpr ⟨B,hB,hA3,rfl⟩
  have hMlin (A : Block) (hA : A ∈ M) (B : Block) (hB : B ∈ large) :
      (A ∩ B).card ≤ 1 ∨ A = B := by
    obtain ⟨A',hA',rfl⟩ := mem_image.mp hA
    obtain ⟨B',hB',_,rfl⟩ := (hlarge B).mp hB
    by_cases he : A' = B'
    · exact Or.inr (congrArg f he)
    · apply Or.inl
      change (A'.image e ∩ B'.image e).card ≤ 1
      rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
      exact hlin A' hA' B' hB' he
  have hmem := E19TwelveExplicitTransfer.completion_contains M large hMsize hMlarge hMlin
  obtain ⟨c,hc⟩ := E19TwelveExplicitTransfer.transport M (large.map encodeBlock) pack hcheck hmem
  let lift (A : ↑L) : ↑M := ⟨f A.1,hm A.1 A.2⟩
  refine ⟨c ∘ lift,?_⟩
  intro A B hne hI
  apply hc
  · intro h
    apply hne
    apply Subtype.ext
    have hh : A.1.image e = B.1.image e := congrArg Subtype.val h
    exact image_injective e.injective hh
  · change (A.1.image e ∩ B.1.image e).Nonempty
    rw [← image_inter _ _ e.injective]
    exact hI.image _

end E19StarColorTransport
end
section
/- Apply a checked coloring of a canonical inside-star layout to its original blocks. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsideLayouts

private noncomputable def layout (D : Finset Block) : List Block :=
  base :: ((List.finRange 5).filter fun i => i != 0).map petal ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))

theorem mem_layout (D : Finset Block) (A : Block) :
    A ∈ layout D ↔ A ∈ insert base (petals ∪ D) := by
  simp only [layout,petals,List.mem_cons,List.mem_append,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,List.mem_mergeSort,Finset.mem_toList,mem_insert,mem_union,
    mem_image,mem_erase,mem_univ,and_true,bne_iff_ne,or_assoc]

private theorem preserves_symm {e : Fin 13 ≃ Fin 13}
    (he : E19StarInsidePermutations.preserves e) : E19StarInsidePermutations.preserves e.symm := by
  obtain ⟨h0,hP,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply 0)
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hP]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem colorWith (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (freeBound : Nat)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ freeBound)
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card ≤ freeBound →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∀ e : Fin 13 ≃ Fin 13,
        (∀ B, B ∈ layout D ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B) →
        ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S := L3.filter fun A => v ∈ A
  let R := L3 \ S
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hbS : b ∈ S := mem_filter.mpr ⟨hbL3,hvb⟩
  have hSL3 : S ⊆ L3 := filter_subset _ _
  have hSL : S ⊆ L := hSL3.trans (filter_subset _ _)
  have hRL : R ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hS3 (A : Block) (hA : A ∈ S) (hne : A ≠ b) : A.card = 3 ∧ v ∈ A :=
    ⟨(hb3 A (hSL hA) hne).antisymm (mem_filter.mp (hSL3 hA)).2,(mem_filter.mp hA).2⟩
  have hR3 (A : Block) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hA3,hnS⟩ := mem_sdiff.mp hA
    have hne : A ≠ b := fun he => hnS (he ▸ hbS)
    exact ⟨(hb3 A (hRL hA) hne).antisymm (mem_filter.mp hA3).2,
      fun h => hnS (mem_filter.mpr ⟨hA3,h⟩)⟩
  obtain ⟨e0,he00,he0b,he0S⟩ := canonical S v hS5 hS12 b hbS hb4 hvb hS3
    (fun A hA B hB => hlin A (hSL hA) B (hSL hB))
  obtain ⟨q,hq,hmin⟩ := E19StarInsidePermutations.minimal (R.image (Finset.image e0.symm))
  let e := q.symm.trans e0
  obtain ⟨hq0,hqP,hqB⟩ := preserves_symm hq
  have he0 : e 0 = v := by
    change e0 (q.symm 0) = v
    rw [hq0,he00]
  have heSym : (Finset.image e : Block → Block) =
      Finset.image e0 ∘ Finset.image q.symm := by
    funext A
    change A.image (fun a => e0 (q.symm a)) = (A.image q.symm).image e0
    rw [image_image]
    rfl
  have heS : petals.image (Finset.image e) = S.erase b := by
    rw [heSym,← image_image,hqP,he0S]
  have heb : base.image e = b := by rw [heSym,Function.comp_apply,hqB,he0b]
  let norm := (Finset.image e.symm : Block → Block)
  let D := R.image norm
  have heD : D = (R.image (Finset.image e0.symm)).image (Finset.image q) := by
    unfold D
    rw [image_image]
    congr 1
    funext A
    change A.image (fun a => q (e0.symm a)) = (Finset.image q ∘ Finset.image e0.symm) A
    rw [Function.comp_apply,image_image]
    rfl
  let F := (Finset.image e : Block → Block)
  have hinv (A : Block) : F (norm A) = A := by simp [F,norm,image_image]
  have hnormF (A : Block) : norm (F A) = A := by simp [F,norm,image_image]
  have hF : Function.Injective F := image_injective e.injective
  have hnorm : Function.Injective norm := image_injective e.symm.injective
  have hDcard : D.card = n-5 := by
    rw [show D.card = R.card from card_image_of_injective _ hnorm,show R = L3 \ S from rfl,
      card_sdiff_of_subset hSL3,hcard,hS5]
  have hDF : D.image F = R := by
    rw [show D = R.image norm from rfl,image_image]
    have he : F ∘ norm = id := funext hinv
    rw [he,image_id]
  have hDFmem (A : Block) (hA : A ∈ D) : F A ∈ R := hDF ▸ mem_image_of_mem F hA
  have hD3 (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨ha,hnot⟩ := hR3 (F A) (hDFmem A hA)
    have hc : (F A).card = A.card := card_image_of_injective _ e.injective
    exact ⟨hc.symm.trans ha,fun hv => hnot (he0 ▸ mem_image_of_mem e hv)⟩
  have hside (A B : Block) : (A ∩ B).card = (F A ∩ F B).card := by
    change _ = (A.image e ∩ B.image e).card
    rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
  have hDb (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ insert base petals) :
      (A ∩ B).card ≤ 1 := by
    have hBS : F B ∈ S := by
      rcases mem_insert.mp hB with rfl | hB
      · exact show base.image e ∈ S from heb.symm ▸ hbS
      · exact (mem_erase.mp (heS ▸ mem_image_of_mem F hB)).2
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hSL hBS)
      (fun he => (mem_sdiff.mp (hDFmem A hA)).2 (he.symm ▸ hBS))
  have hDD (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ D) (he : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hRL (hDFmem B hB)) (fun h => he (hF h))
  have hwhole : (insert base (petals ∪ D)).image F = L3 := by
    rw [image_insert,image_union,hDF,show F base = b from heb,show petals.image F = S.erase b from heS]
    rw [← insert_union,insert_erase hbS,union_sdiff_of_subset hSL3]
  have hdegree (w : Fin 13) :
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card =
        (L3.filter fun A => e w ∈ A).card := by
    let Z := insert base (petals ∪ D)
    have hw (A : Block) : w ∈ A ↔ e w ∈ F A := by simp [F]
    have he : (Z.filter fun A => w ∈ A).image F = L3.filter (fun A => e w ∈ A) := by
      rw [← hwhole]
      ext B
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨A,⟨hA,hwA⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(hw A).mp hwA⟩
      · rintro ⟨⟨A,hA,rfl⟩,hwA⟩
        exact ⟨A,⟨hA,(hw A).mpr hwA⟩,rfl⟩
    rw [← show ((Z.filter fun A => w ∈ A).image F).card =
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card from card_image_of_injective _ hF,he]
  have hout : e 12 ∉ S.biUnion id := by
    rintro hw
    obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
    by_cases hAb : A = b
    · subst A
      have he : e 12 ∈ base.image e := heb.symm ▸ hwA
      exact (by decide : (12 : Fin 13) ∉ base) (by simpa using he)
    · have hA' : A ∈ petals.image F := heS.symm ▸ mem_erase.mpr ⟨hAb,hA⟩
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      have hb12 : ∀ k : Fin 5, (12 : Fin 13) ∉ petal k := by decide +kernel
      exact hb12 i (by simpa [F] using hwA)
  refine lookup D hDcard hD3 hDb hDD
    (fun w => (hdegree w).trans_le (hmax (e w))) ((hdegree 12).trans_le (hfree (e 12) hout))
    (fun r hr => by simpa only [heD] using hmin r hr) e.symm ?_
  intro A
  rw [mem_layout]
  constructor
  · intro hA
    have hFA : F A ∈ L3 := hwhole ▸ mem_image_of_mem F hA
    exact ⟨F A,(mem_filter.mp hFA).1,(mem_filter.mp hFA).2,hnormF A⟩
  · rintro ⟨B,hB,hB3,rfl⟩
    have hB3' : B ∈ L3 := mem_filter.mpr ⟨hB,hB3⟩
    rw [← hwhole] at hB3'
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB3'
    have he : (F C).image e.symm = C := hnormF C
    rwa [he]

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (freeBound : Nat)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ freeBound)
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card ≤ freeBound →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∃ pack, E19TwelveExplicit.verify ((layout D).map encodeBlock) pack = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax freeBound hfree ?_
  intro D hcardD hD hside hlinD hmaxD hfreeD hmin e he
  obtain ⟨p,hp⟩ := lookup D hcardD hD hside hlinD hmaxD hfreeD hmin
  exact E19StarColorTransport.color L e hsize hlin (layout D) he p hp

end E19StarInsideLayouts
end
section
open E19H3Case5BitPartition (compatible)
namespace E19StarOutsideEnumeration
private def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, masks =>
      masks.flatMap fun m =>
        (choose n (masks.filter fun k => Nat.blt m k && compatible m k)).map (m :: ·)

theorem mem_choose (xs masks : List Nat)
    (hm : ∀ x ∈ xs, x ∈ masks)
    (hord : xs.Pairwise (· < ·))
    (hcompat : xs.Pairwise (fun a b => compatible a b = true)) :
    xs ∈ choose xs.length masks := by
  induction xs generalizing masks with
  | nil => simp [choose]
  | cons a xs ih =>
    obtain ⟨hla,hord⟩ := List.pairwise_cons.mp hord
    obtain ⟨hca,hcompat⟩ := List.pairwise_cons.mp hcompat
    refine List.mem_flatMap.mpr ⟨a,hm a (by simp),?_⟩
    exact List.mem_map.mpr ⟨xs,ih _ (fun x hx => List.mem_filter.mpr
      ⟨hm x (List.mem_cons_of_mem _ hx),Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr (hla x hx),hca x hx⟩⟩)
      hord hcompat,rfl⟩

end E19StarOutsideEnumeration
end
section
/- Enumerate compatible off-star triples in the fixed inside-star coordinates. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarInsideLayouts E19StarOutsidePrefixOrder
open E19StarCanonBase (decode decode_encode)
open E19H3Case5BitPartition (encodeBlock compatible compatible_of_linear)

namespace E19StarInsideEnumeration

private def start : List Nat := [2055,25,97,385,1537]

private def eligible (mask : Nat) : Bool :=
  Nat.beq (decode mask).card 3 && !mask.testBit 0 &&
    start.all fun b => compatible mask b

private def pool : List Nat := (List.range (2^13)).filter eligible

private theorem start_eq :
    (base :: ((List.finRange 5).filter fun i => i != 0).map petal).map encodeBlock = start := by
  decide +kernel

private theorem start_geometry (m : Nat) (hm : m ∈ start) :
    ∃ B ∈ insert base petals, m = encodeBlock B := by
  rw [← start_eq] at hm
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
  refine ⟨B,?_ ,rfl⟩
  simpa only [petals,List.mem_cons,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    bne_iff_ne,mem_insert,mem_image,mem_erase,mem_univ,and_true] using hB

private theorem encode_inj : Function.Injective encodeBlock :=
  fun A B h => (decode_encode A).symm.trans ((congrArg decode h).trans (decode_encode B))

theorem layout_eq (D : Finset Block) : (layout D).map encodeBlock = start ++ masks D := by
  let tail := D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))
  have ht : tail.Nodup := (nodup_toList D).mergeSort
  have hs : tail.Pairwise (fun A B => encodeBlock A ≤ encodeBlock B) := by
    have hh := List.pairwise_mergeSort
      (le := fun A B : Block => decide (encodeBlock A ≤ encodeBlock B))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun A B => Bool.or_eq_true_iff.mpr ((le_total (encodeBlock A) (encodeBlock B)).imp
        decide_eq_true decide_eq_true)) D.toList
    simpa only [tail,decide_eq_true_eq] using hh
  have hlt : (tail.map encodeBlock).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact (ht.and hs).imp (fun ⟨hne,hle⟩ => lt_of_le_of_ne hle (fun he => hne (encode_inj he)))
  have htail : tail.map encodeBlock = masks D := by
    apply hlt.eq_of_mem_iff (sortedLT_sort _)
    intro m
    simp only [tail,List.mem_map,List.mem_mergeSort,mem_toList,mem_sort,mem_image]
  change ((base :: ((List.finRange 5).filter fun i => i != 0).map petal) ++ tail).map encodeBlock = _
  rw [List.map_append,start_eq,htail]

theorem mask_geometry (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (∀ m ∈ masks D, m ∈ pool) ∧
    (masks D).Pairwise (· < ·) ∧ (masks D).Pairwise (fun a b => compatible a b = true) := by
  have hmem (m : Nat) : m ∈ masks D ↔ ∃ A ∈ D, encodeBlock A = m := by
    simp only [masks,mem_sort,mem_image]
  refine ⟨?_,(sortedLT_sort _).pairwise,?_⟩
  · intro m hm
    obtain ⟨A,hA,rfl⟩ := (hmem m).mp hm
    have hc : Nat.beq A.card 3 = true := by rw [(hD A hA).1]; rfl
    have h0 := (hD A hA).2
    have hno : Bool.not ((encodeBlock A).testBit 0) = true := by
      have hn : (0 : Fin 13) ∉ decode (encodeBlock A) := by rwa [decode_encode]
      simp only [decode,mem_filter,mem_univ,true_and] at hn
      cases h : (encodeBlock A).testBit 0 with
      | false => rfl
      | true => exact False.elim (hn h)
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (E19TwelveLayoutKey.mask_bound A),?_⟩
    unfold eligible
    rw [decode_encode]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hc,hno⟩,?_⟩
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨B,hB,rfl⟩ := start_geometry m hm
    exact compatible_of_linear A B (hside A hA B hB)
  · apply (sortedLT_sort (D.image encodeBlock)).pairwise.imp_of_mem
    intro a b ha hb hab
    obtain ⟨A,hA,rfl⟩ := (hmem a).mp ha
    obtain ⟨B,hB,rfl⟩ := (hmem b).mp hb
    exact compatible_of_linear A B (hlin A hA B hB (fun he => hab.ne (congrArg encodeBlock he)))

private def candidates (n : Nat) : List (List Nat) :=
  (E19StarOutsideEnumeration.choose n pool).map (start ++ ·)

theorem complete (D : Finset Block) (n : Nat) (hDcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    (layout D).map encodeBlock ∈ candidates n := by
  obtain ⟨hm,hs,hc⟩ := mask_geometry D hD hside hlin
  have hlen : (masks D).length = n := by
    rw [masks,length_sort,card_image_of_injective _ encode_inj,hDcard]
  have hi := E19StarOutsideEnumeration.mem_choose (masks D) pool hm hs hc
  rw [hlen] at hi
  exact List.mem_map.mpr ⟨masks D,hi,(layout_eq D).symm⟩

private def admissible (L : List Nat) : Bool :=
  (List.finRange 13).all fun v => Nat.ble (L.countP fun m => m.testBit v.val) 5

private theorem fixed_nodup :
    (base :: ((List.finRange 5).filter fun i => i != 0).map petal).Nodup := by decide +kernel

private theorem fixed_has_center (A : Block)
    (hA : A ∈ base :: ((List.finRange 5).filter fun i => i != 0).map petal) : 0 ∈ A := by
  rcases List.mem_cons.mp hA with rfl | hA
  · simp [base,petal]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    simp [petal]

theorem layout_nodup (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) :
    (layout D).Nodup := by
  change ((base :: ((List.finRange 5).filter fun i => i != 0).map petal) ++
    D.toList.mergeSort (fun A B => decide (encodeBlock A ≤ encodeBlock B))).Nodup
  refine List.nodup_append.mpr ⟨fixed_nodup,(nodup_toList D).mergeSort,?_⟩
  intro A hA B hB he
  subst B
  exact (hD A (by simpa using hB)).2 (fixed_has_center A hA)

theorem admissible_of_geometry (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hmax : ∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) :
    admissible ((layout D).map encodeBlock) = true := by
  have hset : (layout D).toFinset = insert base (petals ∪ D) := by
    ext A
    exact List.mem_toFinset.trans (mem_layout D A)
  apply List.all_eq_true.mpr
  intro w _
  apply Nat.ble_eq.mpr
  have hb (A : Block) : (encodeBlock A).testBit w.val = decide (w ∈ A) := by
    have he : (w ∈ decode (encodeBlock A)) ↔ w ∈ A := by rw [decode_encode]
    simp only [decode,mem_filter,mem_univ,true_and] at he
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  rw [List.countP_map]
  simp only [Function.comp_def,hb]
  rw [← (layout_nodup D hD).card_eq_countP,hset]
  exact hmax w

end E19StarInsideEnumeration
end
section
open E19StarOutsideEnumeration
open E19H3Case5BitPartition (compatible)
namespace E19StarOutsidePrefixSearch
private def grow (test : List Nat → Bool) : Nat → List Nat → List Nat → List (List Nat)
  | 0, initial, _ => [initial]
  | n+1, initial, pool =>
      pool.flatMap fun x =>
        let next := initial ++ [x]
        if test next then
          grow test n next (pool.filter fun k => Nat.blt x k && compatible x k)
        else []

theorem grow_complete (test : List Nat → Bool) (n : Nat) (initial pool xs : List Nat)
    (h : xs ∈ choose n pool)
    (hprefix : ∀ k, k ≤ n → test (initial ++ xs.take k) = true) :
    initial ++ xs ∈ grow test n initial pool := by
  induction n generalizing initial pool xs with
  | zero =>
    simp only [E19StarOutsideEnumeration.choose,List.mem_singleton] at h
    subst xs
    simp [grow]
  | succ n ih =>
    obtain ⟨x,hx,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨rest,hrestMem,rfl⟩ := List.mem_map.mp hr
    have hk : test (initial ++ [x]) = true := hprefix 1 (by omega)
    have hc := ih (initial ++ [x]) _ rest hrestMem (by
      intro k hknow
      simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using
        hprefix (k+1) (by omega))
    simp only [grow,List.mem_flatMap]
    exact ⟨x,hx,by
      simpa only [hk,if_true,List.append_assoc,List.singleton_append] using hc⟩

end E19StarOutsidePrefixSearch
end
section
/- Prune equivalent prefixes in the normalized inside-star enumeration. -/

open Finset
open E19StarNormalize E19StarInsideCanon E19StarLayoutOrder E19StarInsideLayouts
open E19StarInsideEnumeration E19StarOutsidePrefixOrder E19StarOutsideMaskMap
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsidePrefixSearch

private def prefixOK (xs : List Nat) : Bool :=
  E19StarInsidePermutations.codes.all fun c =>
    Nat.ble (weight xs) (weight ((xs.map (mapMask c)).toFinset.sort (· ≤ ·)))

theorem prefixOK_of_minimal (D : Finset Block) (k : Nat) (hk : k ≤ (masks D).length)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) : prefixOK ((masks D).take k) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨e,he,hpres⟩ := E19StarInsidePermutations.equivalence c hc
  rw [Nat.ble_eq,← image_eq,← he]
  exact prefix_le D k e hk (hmin e hpres)

private def prunedFrom (n : Nat) (allowed : List Nat) : List (List Nat) :=
  (E19StarOutsidePrefixSearch.grow prefixOK n [] allowed).map (start ++ ·)

private def pruned (n : Nat) : List (List Nat) := prunedFrom n pool

theorem complete_prunedFrom (D : Finset Block) (n : Nat) (hcard : D.card = n)
    (allowed : List Nat) (hm : ∀ m ∈ masks D, m ∈ allowed)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) :
    (layout D).map encodeBlock ∈ prunedFrom n allowed := by
  obtain ⟨_,hs,hc⟩ := mask_geometry D hD hside hlin
  have hinj : Function.Injective encodeBlock := fun A B he =>
    (E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode B))
  have hlen : (masks D).length = n := by
    rw [masks,length_sort,card_image_of_injective _ hinj,hcard]
  have hi := E19StarOutsideEnumeration.mem_choose (masks D) allowed hm hs hc
  rw [hlen] at hi
  apply List.mem_map.mpr
  refine ⟨masks D,?_,(layout_eq D).symm⟩
  simpa only [List.nil_append] using
    E19StarOutsidePrefixSearch.grow_complete prefixOK n [] allowed (masks D) hi
      (fun k hk => by
        rw [List.nil_append]
        exact prefixOK_of_minimal D k (hlen.symm ▸ hk) hmin)

theorem complete_pruned (D : Finset Block) (n : Nat) (hcard : D.card = n)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hmin : ∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
      key D ≤ key (D.image (Finset.image q))) :
    (layout D).map encodeBlock ∈ pruned n :=
  complete_prunedFrom D n hcard pool (mask_geometry D hD hside hlin).1 hD hside hlin hmin

end E19StarInsidePrefixSearch
end
section
/- Check all thirteen color supports in one pass through a completed layout. -/

open E19TwelveExplicit

namespace E19StarColorCheck

private def scan : List (Nat × Nat) → List Nat → Bool
  | [], _ => true
  | (b,c) :: rest, occupied =>
      let before := occupied[c]?.getD 0
      Nat.blt c 13 && (b &&& before == 0) &&
        scan rest (occupied.set c (b ||| before))

private theorem scan_separated (xs : List (Nat × Nat)) (occupied : List Nat)
    (hlen : occupied.length = 13) (h : scan xs occupied = true) (c : Nat) :
    separated xs c (occupied[c]?.getD 0) = true := by
  induction xs generalizing occupied with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,i⟩ := x
    have hh : (Nat.blt i 13 && (b &&& occupied[i]?.getD 0 == 0) &&
        scan xs (occupied.set i (b ||| occupied[i]?.getD 0))) = true := h
    obtain ⟨hboth,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hi,hdis⟩ := Bool.and_eq_true_iff.mp hboth
    have hi' : i < occupied.length := hlen.symm ▸ Nat.blt_eq.mp hi
    have hr := ih _ (by simp [hlen]) ht
    by_cases he : i = c
    · subst c
      have hdis' : b &&& occupied[i]?.getD 0 = 0 := beq_iff_eq.mp hdis
      have hr' : separated xs i (b ||| occupied[i]?.getD 0) = true := by
        simpa only [List.getElem?_set_self hi',Option.getD_some] using hr
      simp [separated,hdis',hr']
    · have hr' : separated xs c (occupied[c]?.getD 0) = true := by
        simpa only [List.getElem?_set_ne he] using hr
      simp [separated,he,hr']

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && scan (E.zip cs) (List.replicate 13 0)

theorem valid_sound (layout : List Nat) (pack : Nat) (h : valid layout pack = true) :
    verify layout pack = true := by
  obtain ⟨hcol,hscan⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcol,List.all_eq_true.mpr ?_⟩
  intro c hc
  have hlt := List.mem_range.mp hc
  have hr := scan_separated _ _ (List.length_replicate ..) hscan c
  simpa only [List.getElem?_replicate_of_lt hlt,Option.getD_some] using hr

end E19StarColorCheck
end
section
/- Compute uncovered pairs from one neighbor mask per point. -/

open E19TwelveExplicit

namespace E19StarCompletionFast

private def pair (i j : Nat) : Nat := (1 <<< i) ||| (1 <<< j)

private def neighbors (i : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => if b.testBit i then b ||| neighbors i rest else neighbors i rest

private def completion (L : List Nat) : List Nat :=
  L ++ (List.range 13).flatMap fun i =>
    let row := neighbors i L
    (((List.range 13).drop (i+1)).filter fun j => !row.testBit j).map (pair i)

private theorem pair_bit (i j n : Nat) : (pair i j).testBit n = true ↔ n = i ∨ n = j := by
  simp only [pair,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,
    Bool.or_eq_true_iff,decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

private theorem covered (i j b : Nat) :
    pair i j &&& b = pair i j ↔ b.testBit i = true ∧ b.testBit j = true := by
  constructor
  · intro h
    have hi := congrArg (fun a : Nat => a.testBit i) h
    have hj := congrArg (fun a : Nat => a.testBit j) h
    rw [Nat.testBit_land,(pair_bit i j i).mpr (Or.inl rfl)] at hi
    rw [Nat.testBit_land,(pair_bit i j j).mpr (Or.inr rfl)] at hj
    simpa only [Bool.true_and] using And.intro hi hj
  · rintro ⟨hi,hj⟩
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_land]
    cases h : (pair i j).testBit n with
    | false => rfl
    | true =>
      rcases (pair_bit i j n).mp h with rfl | rfl
      · simp [hi]
      · simp [hj]

private theorem neighbor_uncovered (L : List Nat) (i j : Nat) :
    (L.all fun b => Nat.land (pair i j) b != pair i j) =
      !(neighbors i L).testBit j := by
  change (L.all fun b => pair i j &&& b != pair i j) = !(neighbors i L).testBit j
  induction L with
  | nil => simp [neighbors]
  | cons b L ih =>
    have hb : (pair i j &&& b != pair i j) = !(b.testBit i && b.testBit j) := by
      rw [bne_eq]
      apply congrArg Bool.not
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,Bool.and_eq_true]
      exact covered i j b
    cases hi : b.testBit i <;>
      simp [List.all_cons,hb,hi,ih,neighbors,Nat.testBit_or,Bool.not_or]

theorem completion_eq (L : List Nat) : E19TwelveExplicit.completion L = completion L := by
  unfold E19TwelveExplicit.completion allPairs completion
  rw [List.filter_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro j _
  exact neighbor_uncovered L i j

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && E19StarColorCheck.scan (E.zip cs) (List.replicate 13 0)

theorem valid_eq (layout : List Nat) (pack : Nat) :
    valid layout pack = E19StarColorCheck.valid layout pack := by
  simp only [valid,E19StarColorCheck.valid,completion_eq]

end E19StarCompletionFast
end
section
/- Store the thirteen color supports in disjoint 13-bit fields. -/

open E19TwelveExplicit

namespace E19StarPackedColorCheck

private def slot (state color : Nat) : Nat := (state >>> (13*color)) &&& (2^13-1)

private def add (state color block : Nat) : Nat := state ||| (block <<< (13*color))

private theorem slot_bit (s c i : Nat) :
    (slot s c).testBit i = (s.testBit (13*c+i) && decide (i < 13)) := by
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]

private theorem shifted_bit (block i j n : Nat) (hb : block < 2^13) (hn : n < 13) :
    (block <<< (13*i)).testBit (13*j+n) = (decide (i = j) && block.testBit n) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : 13*i ≤ 13*j+n := by omega
    have hge : 13 ≤ 13*j+n-13*i := by omega
    have hzero := Nat.testBit_eq_false_of_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) hge))
    simp [hij.ne,hle,hzero]
  · have hd : 13*i+n-13*i = n := by omega
    simp [hd]
  · have hlt : 13*j+n < 13*i := by omega
    simp [hji.ne.symm, Nat.not_le_of_lt hlt]

theorem slot_add (s i j b : Nat) (hb : b < 2^13) :
    slot (add s i b) j = if i = j then b ||| slot s j else slot s j := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [slot_bit,add,Nat.testBit_or]
  by_cases hn : n < 13
  · rw [shifted_bit _ _ _ _ hb hn]
    by_cases he : i = j <;> simp [he,hn,slot_bit,Nat.testBit_or,Bool.or_comm]
  · have hzero := Nat.testBit_eq_false_of_lt
      (hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn)))
    by_cases he : i = j <;> simp [he,hn,slot_bit,Nat.testBit_or,hzero]

private def scan : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (b,c) :: rest, state =>
      Nat.blt b 8192 && (b &&& slot state c == 0) && scan rest (add state c b)

private theorem scan_separated (xs : List (Nat × Nat)) (state : Nat) (c : Nat)
    (h : scan xs state = true) : separated xs c (slot state c) = true := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,i⟩ := x
    have hh : (Nat.blt b 8192 && (b &&& slot state i == 0) &&
        scan xs (add state i b)) = true := h
    obtain ⟨hboth,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hb,hdis⟩ := Bool.and_eq_true_iff.mp hboth
    have hb' : b < 2^13 := Nat.blt_eq.mp hb
    have hr := ih _ ht
    rw [slot_add _ _ _ _ hb'] at hr
    by_cases he : i = c
    · subst c
      have hz : b &&& slot state i = 0 := beq_iff_eq.mp hdis
      have hr' : separated xs i (b ||| slot state i) = true := by simpa using hr
      simp [separated,hz,hr']
    · have hr' : separated xs c (slot state c) = true := by simpa only [if_neg he] using hr
      simp [separated,he,hr']

private def valid (layout : List Nat) (pack : Nat) : Bool :=
  let E := E19StarCompletionFast.completion layout
  let cs := labels E.length pack
  cs.all (fun c => Nat.blt c 13) && scan (E.zip cs) 0

theorem valid_sound (layout : List Nat) (pack : Nat) (h : valid layout pack = true) :
    verify layout pack = true := by
  unfold valid at h
  rw [← E19StarCompletionFast.completion_eq] at h
  obtain ⟨hcol,hscan⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcol,List.all_eq_true.mpr ?_⟩
  intro c _
  have hr := scan_separated _ 0 c hscan
  have hz : slot 0 c = 0 := by simp [slot]
  rwa [hz] at hr

end E19StarPackedColorCheck
end
section
/- Turn checked colorings of the pruned inside-star enumeration into a coloring. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsideCoverage

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible,
      ∃ p, E19StarPackedColorCheck.valid G p = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine E19StarInsideLayouts.color L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax 5
    (fun w _ => hmax w) ?_
  intro D hcardD hD hside hlinD hmaxD _ hmin
  have hm := complete_pruned D (n-5) hcardD hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  obtain ⟨p,hp⟩ := covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩)
  exact ⟨p,E19StarPackedColorCheck.valid_sound _ _ hp⟩

end E19StarInsideCoverage
end
section
/- Index checked inside-star symmetries by packed codes. -/

namespace E19StarInsideCodeIndex

private def packed : Lean.RArray Nat :=
  (.branch 72 (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf 0xcb87a96543210cb9a785634210cb9a785643210cb9a786534210cb9a786543210cb9a875634210cb9a875643210cb9a876534210cb9a876543210cba9785634210cba9785643210cba9786534210cba9786543210cba9875634210cba9875643210cba9876534210) (.leaf 0xcba9658743210cb789a5634210cb789a5643210cb789a6534210cb789a6543210cb78a95634210cb78a95643210cb78a96534210cb78a96543210cb879a5634210cb879a5643210cb879a6534210cb879a6543210cb87a95634210cb87a95643210cb87a96534210)) (.branch 3 (.leaf 0xcb65a98743210cb9a567834210cb9a567843210cb9a568734210cb9a568743210cb9a657834210cb9a657843210cb9a658734210cb9a658743210cba9567834210cba9567843210cba9568734210cba9568743210cba9657834210cba9657843210cba9658734210) (.leaf 0xcb8765a943210cb569a7834210cb569a7843210cb569a8734210cb569a8743210cb56a97834210cb56a97843210cb56a98734210cb56a98743210cb659a7834210cb659a7843210cb659a8734210cb659a8743210cb65a97834210cb65a97843210cb65a98734210))) (.branch 6 (.branch 5 (.leaf 0xcb6587a943210cb78569a34210cb78569a43210cb7856a934210cb7856a943210cb78659a34210cb78659a43210cb7865a934210cb7865a943210cb87569a34210cb87569a43210cb8756a934210cb8756a943210cb87659a34210cb87659a43210cb8765a934210) (.leaf 0xcba9874365210cb56789a34210cb56789a43210cb5678a934210cb5678a943210cb56879a34210cb56879a43210cb5687a934210cb5687a943210cb65789a34210cb65789a43210cb6578a934210cb6578a943210cb65879a34210cb65879a43210cb6587a934210)) (.branch 7 (.leaf 0xcb87a94365210cb9a783456210cb9a783465210cb9a784356210cb9a784365210cb9a873456210cb9a873465210cb9a874356210cb9a874365210cba9783456210cba9783465210cba9784356210cba9784365210cba9873456210cba9873465210cba9874356210) (.branch 8 (.leaf 0xcba9438765210cb789a3456210cb789a3465210cb789a4356210cb789a4365210cb78a93456210cb78a93465210cb78a94356210cb78a94365210cb879a3456210cb879a3465210cb879a4356210cb879a4365210cb87a93456210cb87a93465210cb87a94356210) (.leaf 0xcb43a98765210cb9a347856210cb9a347865210cb9a348756210cb9a348765210cb9a437856210cb9a437865210cb9a438756210cb9a438765210cba9347856210cba9347865210cba9348756210cba9348765210cba9437856210cba9437865210cba9438756210))))) (.branch 13 (.branch 11 (.branch 10 (.leaf 0xcb8743a965210cb349a7856210cb349a7865210cb349a8756210cb349a8765210cb34a97856210cb34a97865210cb34a98756210cb34a98765210cb439a7856210cb439a7865210cb439a8756210cb439a8765210cb43a97856210cb43a97865210cb43a98756210) (.leaf 0xcb4387a965210cb78349a56210cb78349a65210cb7834a956210cb7834a965210cb78439a56210cb78439a65210cb7843a956210cb7843a965210cb87349a56210cb87349a65210cb8734a956210cb8734a965210cb87439a56210cb87439a65210cb8743a956210)) (.branch 12 (.leaf 0xcba9654387210cb34789a56210cb34789a65210cb3478a956210cb3478a965210cb34879a56210cb34879a65210cb3487a956210cb3487a965210cb43789a56210cb43789a65210cb4378a956210cb4378a965210cb43879a56210cb43879a65210cb4387a956210) (.leaf 0xcb65a94387210cb9a563478210cb9a563487210cb9a564378210cb9a564387210cb9a653478210cb9a653487210cb9a654378210cb9a654387210cba9563478210cba9563487210cba9564378210cba9564387210cba9653478210cba9653487210cba9654378210))) (.branch 15 (.branch 14 (.leaf 0xcba9436587210cb569a3478210cb569a3487210cb569a4378210cb569a4387210cb56a93478210cb56a93487210cb56a94378210cb56a94387210cb659a3478210cb659a3487210cb659a4378210cb659a4387210cb65a93478210cb65a93487210cb65a94378210) (.leaf 0xcb43a96587210cb9a345678210cb9a345687210cb9a346578210cb9a346587210cb9a435678210cb9a435687210cb9a436578210cb9a436587210cba9345678210cba9345687210cba9346578210cba9346587210cba9435678210cba9435687210cba9436578210)) (.branch 16 (.leaf 0xcb6543a987210cb349a5678210cb349a5687210cb349a6578210cb349a6587210cb34a95678210cb34a95687210cb34a96578210cb34a96587210cb439a5678210cb439a5687210cb439a6578210cb439a6587210cb43a95678210cb43a95687210cb43a96578210) (.branch 17 (.leaf 0xcb4365a987210cb56349a78210cb56349a87210cb5634a978210cb5634a987210cb56439a78210cb56439a87210cb5643a978210cb5643a987210cb65349a78210cb65349a87210cb6534a978210cb6534a987210cb65439a78210cb65439a87210cb6543a978210) (.leaf 0xcb876543a9210cb34569a78210cb34569a87210cb3456a978210cb3456a987210cb34659a78210cb34659a87210cb3465a978210cb3465a987210cb43569a78210cb43569a87210cb4356a978210cb4356a987210cb43659a78210cb43659a87210cb4365a978210)))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf 0xcb658743a9210cb7856349a210cb785634a9210cb7856439a210cb785643a9210cb7865349a210cb786534a9210cb7865439a210cb786543a9210cb8756349a210cb875634a9210cb8756439a210cb875643a9210cb8765349a210cb876534a9210cb8765439a210) (.leaf 0xcb874365a9210cb5678349a210cb567834a9210cb5678439a210cb567843a9210cb5687349a210cb568734a9210cb5687439a210cb568743a9210cb6578349a210cb657834a9210cb6578439a210cb657843a9210cb6587349a210cb658734a9210cb6587439a210)) (.branch 21 (.leaf 0xcb438765a9210cb7834569a210cb783456a9210cb7834659a210cb783465a9210cb7843569a210cb784356a9210cb7843659a210cb784365a9210cb8734569a210cb873456a9210cb8734659a210cb873465a9210cb8743569a210cb874356a9210cb8743659a210) (.leaf 0xcb654387a9210cb3478569a210cb347856a9210cb3478659a210cb347865a9210cb3487569a210cb348756a9210cb3487659a210cb348765a9210cb4378569a210cb437856a9210cb4378659a210cb437865a9210cb4387569a210cb438756a9210cb4387659a210))) (.branch 24 (.branch 23 (.leaf 0xcb436587a9210cb5634789a210cb563478a9210cb5634879a210cb563487a9210cb5643789a210cb564378a9210cb5643879a210cb564387a9210cb6534789a210cb653478a9210cb6534879a210cb653487a9210cb6543789a210cb654378a9210cb6543879a210) (.leaf 0xc2a9876543b10cb3456789a210cb345678a9210cb3456879a210cb345687a9210cb3465789a210cb346578a9210cb3465879a210cb346587a9210cb4356789a210cb435678a9210cb4356879a210cb435687a9210cb4365789a210cb436578a9210cb4365879a210)) (.branch 25 (.leaf 0xc287a96543b10c29a785634b10c29a785643b10c29a786534b10c29a786543b10c29a875634b10c29a875643b10c29a876534b10c29a876543b10c2a9785634b10c2a9785643b10c2a9786534b10c2a9786543b10c2a9875634b10c2a9875643b10c2a9876534b10) (.branch 26 (.leaf 0xc2a9658743b10c2789a5634b10c2789a5643b10c2789a6534b10c2789a6543b10c278a95634b10c278a95643b10c278a96534b10c278a96543b10c2879a5634b10c2879a5643b10c2879a6534b10c2879a6543b10c287a95634b10c287a95643b10c287a96534b10) (.leaf 0xc265a98743b10c29a567834b10c29a567843b10c29a568734b10c29a568743b10c29a657834b10c29a657843b10c29a658734b10c29a658743b10c2a9567834b10c2a9567843b10c2a9568734b10c2a9568743b10c2a9657834b10c2a9657843b10c2a9658734b10))))) (.branch 31 (.branch 29 (.branch 28 (.leaf 0xc28765a943b10c2569a7834b10c2569a7843b10c2569a8734b10c2569a8743b10c256a97834b10c256a97843b10c256a98734b10c256a98743b10c2659a7834b10c2659a7843b10c2659a8734b10c2659a8743b10c265a97834b10c265a97843b10c265a98734b10) (.leaf 0xc26587a943b10c278569a34b10c278569a43b10c27856a934b10c27856a943b10c278659a34b10c278659a43b10c27865a934b10c27865a943b10c287569a34b10c287569a43b10c28756a934b10c28756a943b10c287659a34b10c287659a43b10c28765a934b10)) (.branch 30 (.leaf 0xc2a9874365b10c256789a34b10c256789a43b10c25678a934b10c25678a943b10c256879a34b10c256879a43b10c25687a934b10c25687a943b10c265789a34b10c265789a43b10c26578a934b10c26578a943b10c265879a34b10c265879a43b10c26587a934b10) (.leaf 0xc287a94365b10c29a783456b10c29a783465b10c29a784356b10c29a784365b10c29a873456b10c29a873465b10c29a874356b10c29a874365b10c2a9783456b10c2a9783465b10c2a9784356b10c2a9784365b10c2a9873456b10c2a9873465b10c2a9874356b10))) (.branch 33 (.branch 32 (.leaf 0xc2a9438765b10c2789a3456b10c2789a3465b10c2789a4356b10c2789a4365b10c278a93456b10c278a93465b10c278a94356b10c278a94365b10c2879a3456b10c2879a3465b10c2879a4356b10c2879a4365b10c287a93456b10c287a93465b10c287a94356b10) (.leaf 0xc243a98765b10c29a347856b10c29a347865b10c29a348756b10c29a348765b10c29a437856b10c29a437865b10c29a438756b10c29a438765b10c2a9347856b10c2a9347865b10c2a9348756b10c2a9348765b10c2a9437856b10c2a9437865b10c2a9438756b10)) (.branch 34 (.leaf 0xc28743a965b10c2349a7856b10c2349a7865b10c2349a8756b10c2349a8765b10c234a97856b10c234a97865b10c234a98756b10c234a98765b10c2439a7856b10c2439a7865b10c2439a8756b10c2439a8765b10c243a97856b10c243a97865b10c243a98756b10) (.branch 35 (.leaf 0xc24387a965b10c278349a56b10c278349a65b10c27834a956b10c27834a965b10c278439a56b10c278439a65b10c27843a956b10c27843a965b10c287349a56b10c287349a65b10c28734a956b10c28734a965b10c287439a56b10c287439a65b10c28743a956b10) (.leaf 0xc2a9654387b10c234789a56b10c234789a65b10c23478a956b10c23478a965b10c234879a56b10c234879a65b10c23487a956b10c23487a965b10c243789a56b10c243789a65b10c24378a956b10c24378a965b10c243879a56b10c243879a65b10c24387a956b10))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf 0xc265a94387b10c29a563478b10c29a563487b10c29a564378b10c29a564387b10c29a653478b10c29a653487b10c29a654378b10c29a654387b10c2a9563478b10c2a9563487b10c2a9564378b10c2a9564387b10c2a9653478b10c2a9653487b10c2a9654378b10) (.leaf 0xc2a9436587b10c2569a3478b10c2569a3487b10c2569a4378b10c2569a4387b10c256a93478b10c256a93487b10c256a94378b10c256a94387b10c2659a3478b10c2659a3487b10c2659a4378b10c2659a4387b10c265a93478b10c265a93487b10c265a94378b10)) (.branch 39 (.leaf 0xc243a96587b10c29a345678b10c29a345687b10c29a346578b10c29a346587b10c29a435678b10c29a435687b10c29a436578b10c29a436587b10c2a9345678b10c2a9345687b10c2a9346578b10c2a9346587b10c2a9435678b10c2a9435687b10c2a9436578b10) (.leaf 0xc26543a987b10c2349a5678b10c2349a5687b10c2349a6578b10c2349a6587b10c234a95678b10c234a95687b10c234a96578b10c234a96587b10c2439a5678b10c2439a5687b10c2439a6578b10c2439a6587b10c243a95678b10c243a95687b10c243a96578b10))) (.branch 42 (.branch 41 (.leaf 0xc24365a987b10c256349a78b10c256349a87b10c25634a978b10c25634a987b10c256439a78b10c256439a87b10c25643a978b10c25643a987b10c265349a78b10c265349a87b10c26534a978b10c26534a987b10c265439a78b10c265439a87b10c26543a978b10) (.leaf 0xc2876543a9b10c234569a78b10c234569a87b10c23456a978b10c23456a987b10c234659a78b10c234659a87b10c23465a978b10c23465a987b10c243569a78b10c243569a87b10c24356a978b10c24356a987b10c243659a78b10c243659a87b10c24365a978b10)) (.branch 43 (.leaf 0xc2658743a9b10c27856349ab10c2785634a9b10c27856439ab10c2785643a9b10c27865349ab10c2786534a9b10c27865439ab10c2786543a9b10c28756349ab10c2875634a9b10c28756439ab10c2875643a9b10c28765349ab10c2876534a9b10c28765439ab10) (.branch 44 (.leaf 0xc2874365a9b10c25678349ab10c2567834a9b10c25678439ab10c2567843a9b10c25687349ab10c2568734a9b10c25687439ab10c2568743a9b10c26578349ab10c2657834a9b10c26578439ab10c2657843a9b10c26587349ab10c2658734a9b10c26587439ab10) (.leaf 0xc2438765a9b10c27834569ab10c2783456a9b10c27834659ab10c2783465a9b10c27843569ab10c2784356a9b10c27843659ab10c2784365a9b10c28734569ab10c2873456a9b10c28734659ab10c2873465a9b10c28743569ab10c2874356a9b10c28743659ab10))))) (.branch 49 (.branch 47 (.branch 46 (.leaf 0xc2654387a9b10c23478569ab10c2347856a9b10c23478659ab10c2347865a9b10c23487569ab10c2348756a9b10c23487659ab10c2348765a9b10c24378569ab10c2437856a9b10c24378659ab10c2437865a9b10c24387569ab10c2438756a9b10c24387659ab10) (.leaf 0xc2436587a9b10c25634789ab10c2563478a9b10c25634879ab10c2563487a9b10c25643789ab10c2564378a9b10c25643879ab10c2564387a9b10c26534789ab10c2653478a9b10c26534879ab10c2653487a9b10c26543789ab10c2654378a9b10c26543879ab10)) (.branch 48 (.leaf 0xcba9876543120c23456789ab10c2345678a9b10c23456879ab10c2345687a9b10c23465789ab10c2346578a9b10c23465879ab10c2346587a9b10c24356789ab10c2435678a9b10c24356879ab10c2435687a9b10c24365789ab10c2436578a9b10c24365879ab10) (.leaf 0xcb87a96543120cb9a785634120cb9a785643120cb9a786534120cb9a786543120cb9a875634120cb9a875643120cb9a876534120cb9a876543120cba9785634120cba9785643120cba9786534120cba9786543120cba9875634120cba9875643120cba9876534120))) (.branch 51 (.branch 50 (.leaf 0xcba9658743120cb789a5634120cb789a5643120cb789a6534120cb789a6543120cb78a95634120cb78a95643120cb78a96534120cb78a96543120cb879a5634120cb879a5643120cb879a6534120cb879a6543120cb87a95634120cb87a95643120cb87a96534120) (.leaf 0xcb65a98743120cb9a567834120cb9a567843120cb9a568734120cb9a568743120cb9a657834120cb9a657843120cb9a658734120cb9a658743120cba9567834120cba9567843120cba9568734120cba9568743120cba9657834120cba9657843120cba9658734120)) (.branch 52 (.leaf 0xcb8765a943120cb569a7834120cb569a7843120cb569a8734120cb569a8743120cb56a97834120cb56a97843120cb56a98734120cb56a98743120cb659a7834120cb659a7843120cb659a8734120cb659a8743120cb65a97834120cb65a97843120cb65a98734120) (.branch 53 (.leaf 0xcb6587a943120cb78569a34120cb78569a43120cb7856a934120cb7856a943120cb78659a34120cb78659a43120cb7865a934120cb7865a943120cb87569a34120cb87569a43120cb8756a934120cb8756a943120cb87659a34120cb87659a43120cb8765a934120) (.leaf 0xcba9874365120cb56789a34120cb56789a43120cb5678a934120cb5678a943120cb56879a34120cb56879a43120cb5687a934120cb5687a943120cb65789a34120cb65789a43120cb6578a934120cb6578a943120cb65879a34120cb65879a43120cb6587a934120)))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf 0xcb87a94365120cb9a783456120cb9a783465120cb9a784356120cb9a784365120cb9a873456120cb9a873465120cb9a874356120cb9a874365120cba9783456120cba9783465120cba9784356120cba9784365120cba9873456120cba9873465120cba9874356120) (.leaf 0xcba9438765120cb789a3456120cb789a3465120cb789a4356120cb789a4365120cb78a93456120cb78a93465120cb78a94356120cb78a94365120cb879a3456120cb879a3465120cb879a4356120cb879a4365120cb87a93456120cb87a93465120cb87a94356120)) (.branch 57 (.leaf 0xcb43a98765120cb9a347856120cb9a347865120cb9a348756120cb9a348765120cb9a437856120cb9a437865120cb9a438756120cb9a438765120cba9347856120cba9347865120cba9348756120cba9348765120cba9437856120cba9437865120cba9438756120) (.leaf 0xcb8743a965120cb349a7856120cb349a7865120cb349a8756120cb349a8765120cb34a97856120cb34a97865120cb34a98756120cb34a98765120cb439a7856120cb439a7865120cb439a8756120cb439a8765120cb43a97856120cb43a97865120cb43a98756120))) (.branch 60 (.branch 59 (.leaf 0xcb4387a965120cb78349a56120cb78349a65120cb7834a956120cb7834a965120cb78439a56120cb78439a65120cb7843a956120cb7843a965120cb87349a56120cb87349a65120cb8734a956120cb8734a965120cb87439a56120cb87439a65120cb8743a956120) (.leaf 0xcba9654387120cb34789a56120cb34789a65120cb3478a956120cb3478a965120cb34879a56120cb34879a65120cb3487a956120cb3487a965120cb43789a56120cb43789a65120cb4378a956120cb4378a965120cb43879a56120cb43879a65120cb4387a956120)) (.branch 61 (.leaf 0xcb65a94387120cb9a563478120cb9a563487120cb9a564378120cb9a564387120cb9a653478120cb9a653487120cb9a654378120cb9a654387120cba9563478120cba9563487120cba9564378120cba9564387120cba9653478120cba9653487120cba9654378120) (.branch 62 (.leaf 0xcba9436587120cb569a3478120cb569a3487120cb569a4378120cb569a4387120cb56a93478120cb56a93487120cb56a94378120cb56a94387120cb659a3478120cb659a3487120cb659a4378120cb659a4387120cb65a93478120cb65a93487120cb65a94378120) (.leaf 0xcb43a96587120cb9a345678120cb9a345687120cb9a346578120cb9a346587120cb9a435678120cb9a435687120cb9a436578120cb9a436587120cba9345678120cba9345687120cba9346578120cba9346587120cba9435678120cba9435687120cba9436578120))))) (.branch 67 (.branch 65 (.branch 64 (.leaf 0xcb6543a987120cb349a5678120cb349a5687120cb349a6578120cb349a6587120cb34a95678120cb34a95687120cb34a96578120cb34a96587120cb439a5678120cb439a5687120cb439a6578120cb439a6587120cb43a95678120cb43a95687120cb43a96578120) (.leaf 0xcb4365a987120cb56349a78120cb56349a87120cb5634a978120cb5634a987120cb56439a78120cb56439a87120cb5643a978120cb5643a987120cb65349a78120cb65349a87120cb6534a978120cb6534a987120cb65439a78120cb65439a87120cb6543a978120)) (.branch 66 (.leaf 0xcb876543a9120cb34569a78120cb34569a87120cb3456a978120cb3456a987120cb34659a78120cb34659a87120cb3465a978120cb3465a987120cb43569a78120cb43569a87120cb4356a978120cb4356a987120cb43659a78120cb43659a87120cb4365a978120) (.leaf 0xcb658743a9120cb7856349a120cb785634a9120cb7856439a120cb785643a9120cb7865349a120cb786534a9120cb7865439a120cb786543a9120cb8756349a120cb875634a9120cb8756439a120cb875643a9120cb8765349a120cb876534a9120cb8765439a120))) (.branch 69 (.branch 68 (.leaf 0xcb874365a9120cb5678349a120cb567834a9120cb5678439a120cb567843a9120cb5687349a120cb568734a9120cb5687439a120cb568743a9120cb6578349a120cb657834a9120cb6578439a120cb657843a9120cb6587349a120cb658734a9120cb6587439a120) (.leaf 0xcb438765a9120cb7834569a120cb783456a9120cb7834659a120cb783465a9120cb7843569a120cb784356a9120cb7843659a120cb784365a9120cb8734569a120cb873456a9120cb8734659a120cb873465a9120cb8743569a120cb874356a9120cb8743659a120)) (.branch 70 (.leaf 0xcb654387a9120cb3478569a120cb347856a9120cb3478659a120cb347865a9120cb3487569a120cb348756a9120cb3487659a120cb348765a9120cb4378569a120cb437856a9120cb4378659a120cb437865a9120cb4387569a120cb438756a9120cb4387659a120) (.branch 71 (.leaf 0xcb436587a9120cb5634789a120cb563478a9120cb5634879a120cb563487a9120cb5643789a120cb564378a9120cb5643879a120cb564387a9120cb6534789a120cb653478a9120cb6534879a120cb653487a9120cb6543789a120cb654378a9120cb6543879a120) (.leaf 0xc1a9876543b20cb3456789a120cb345678a9120cb3456879a120cb345687a9120cb3465789a120cb346578a9120cb3465879a120cb346587a9120cb4356789a120cb435678a9120cb4356879a120cb435687a9120cb4365789a120cb436578a9120cb4365879a120)))))))) (.branch 108 (.branch 90 (.branch 81 (.branch 76 (.branch 74 (.branch 73 (.leaf 0xc187a96543b20c19a785634b20c19a785643b20c19a786534b20c19a786543b20c19a875634b20c19a875643b20c19a876534b20c19a876543b20c1a9785634b20c1a9785643b20c1a9786534b20c1a9786543b20c1a9875634b20c1a9875643b20c1a9876534b20) (.leaf 0xc1a9658743b20c1789a5634b20c1789a5643b20c1789a6534b20c1789a6543b20c178a95634b20c178a95643b20c178a96534b20c178a96543b20c1879a5634b20c1879a5643b20c1879a6534b20c1879a6543b20c187a95634b20c187a95643b20c187a96534b20)) (.branch 75 (.leaf 0xc165a98743b20c19a567834b20c19a567843b20c19a568734b20c19a568743b20c19a657834b20c19a657843b20c19a658734b20c19a658743b20c1a9567834b20c1a9567843b20c1a9568734b20c1a9568743b20c1a9657834b20c1a9657843b20c1a9658734b20) (.leaf 0xc18765a943b20c1569a7834b20c1569a7843b20c1569a8734b20c1569a8743b20c156a97834b20c156a97843b20c156a98734b20c156a98743b20c1659a7834b20c1659a7843b20c1659a8734b20c1659a8743b20c165a97834b20c165a97843b20c165a98734b20))) (.branch 78 (.branch 77 (.leaf 0xc16587a943b20c178569a34b20c178569a43b20c17856a934b20c17856a943b20c178659a34b20c178659a43b20c17865a934b20c17865a943b20c187569a34b20c187569a43b20c18756a934b20c18756a943b20c187659a34b20c187659a43b20c18765a934b20) (.leaf 0xc1a9874365b20c156789a34b20c156789a43b20c15678a934b20c15678a943b20c156879a34b20c156879a43b20c15687a934b20c15687a943b20c165789a34b20c165789a43b20c16578a934b20c16578a943b20c165879a34b20c165879a43b20c16587a934b20)) (.branch 79 (.leaf 0xc187a94365b20c19a783456b20c19a783465b20c19a784356b20c19a784365b20c19a873456b20c19a873465b20c19a874356b20c19a874365b20c1a9783456b20c1a9783465b20c1a9784356b20c1a9784365b20c1a9873456b20c1a9873465b20c1a9874356b20) (.branch 80 (.leaf 0xc1a9438765b20c1789a3456b20c1789a3465b20c1789a4356b20c1789a4365b20c178a93456b20c178a93465b20c178a94356b20c178a94365b20c1879a3456b20c1879a3465b20c1879a4356b20c1879a4365b20c187a93456b20c187a93465b20c187a94356b20) (.leaf 0xc143a98765b20c19a347856b20c19a347865b20c19a348756b20c19a348765b20c19a437856b20c19a437865b20c19a438756b20c19a438765b20c1a9347856b20c1a9347865b20c1a9348756b20c1a9348765b20c1a9437856b20c1a9437865b20c1a9438756b20))))) (.branch 85 (.branch 83 (.branch 82 (.leaf 0xc18743a965b20c1349a7856b20c1349a7865b20c1349a8756b20c1349a8765b20c134a97856b20c134a97865b20c134a98756b20c134a98765b20c1439a7856b20c1439a7865b20c1439a8756b20c1439a8765b20c143a97856b20c143a97865b20c143a98756b20) (.leaf 0xc14387a965b20c178349a56b20c178349a65b20c17834a956b20c17834a965b20c178439a56b20c178439a65b20c17843a956b20c17843a965b20c187349a56b20c187349a65b20c18734a956b20c18734a965b20c187439a56b20c187439a65b20c18743a956b20)) (.branch 84 (.leaf 0xc1a9654387b20c134789a56b20c134789a65b20c13478a956b20c13478a965b20c134879a56b20c134879a65b20c13487a956b20c13487a965b20c143789a56b20c143789a65b20c14378a956b20c14378a965b20c143879a56b20c143879a65b20c14387a956b20) (.leaf 0xc165a94387b20c19a563478b20c19a563487b20c19a564378b20c19a564387b20c19a653478b20c19a653487b20c19a654378b20c19a654387b20c1a9563478b20c1a9563487b20c1a9564378b20c1a9564387b20c1a9653478b20c1a9653487b20c1a9654378b20))) (.branch 87 (.branch 86 (.leaf 0xc1a9436587b20c1569a3478b20c1569a3487b20c1569a4378b20c1569a4387b20c156a93478b20c156a93487b20c156a94378b20c156a94387b20c1659a3478b20c1659a3487b20c1659a4378b20c1659a4387b20c165a93478b20c165a93487b20c165a94378b20) (.leaf 0xc143a96587b20c19a345678b20c19a345687b20c19a346578b20c19a346587b20c19a435678b20c19a435687b20c19a436578b20c19a436587b20c1a9345678b20c1a9345687b20c1a9346578b20c1a9346587b20c1a9435678b20c1a9435687b20c1a9436578b20)) (.branch 88 (.leaf 0xc16543a987b20c1349a5678b20c1349a5687b20c1349a6578b20c1349a6587b20c134a95678b20c134a95687b20c134a96578b20c134a96587b20c1439a5678b20c1439a5687b20c1439a6578b20c1439a6587b20c143a95678b20c143a95687b20c143a96578b20) (.branch 89 (.leaf 0xc14365a987b20c156349a78b20c156349a87b20c15634a978b20c15634a987b20c156439a78b20c156439a87b20c15643a978b20c15643a987b20c165349a78b20c165349a87b20c16534a978b20c16534a987b20c165439a78b20c165439a87b20c16543a978b20) (.leaf 0xc1876543a9b20c134569a78b20c134569a87b20c13456a978b20c13456a987b20c134659a78b20c134659a87b20c13465a978b20c13465a987b20c143569a78b20c143569a87b20c14356a978b20c14356a987b20c143659a78b20c143659a87b20c14365a978b20)))))) (.branch 99 (.branch 94 (.branch 92 (.branch 91 (.leaf 0xc1658743a9b20c17856349ab20c1785634a9b20c17856439ab20c1785643a9b20c17865349ab20c1786534a9b20c17865439ab20c1786543a9b20c18756349ab20c1875634a9b20c18756439ab20c1875643a9b20c18765349ab20c1876534a9b20c18765439ab20) (.leaf 0xc1874365a9b20c15678349ab20c1567834a9b20c15678439ab20c1567843a9b20c15687349ab20c1568734a9b20c15687439ab20c1568743a9b20c16578349ab20c1657834a9b20c16578439ab20c1657843a9b20c16587349ab20c1658734a9b20c16587439ab20)) (.branch 93 (.leaf 0xc1438765a9b20c17834569ab20c1783456a9b20c17834659ab20c1783465a9b20c17843569ab20c1784356a9b20c17843659ab20c1784365a9b20c18734569ab20c1873456a9b20c18734659ab20c1873465a9b20c18743569ab20c1874356a9b20c18743659ab20) (.leaf 0xc1654387a9b20c13478569ab20c1347856a9b20c13478659ab20c1347865a9b20c13487569ab20c1348756a9b20c13487659ab20c1348765a9b20c14378569ab20c1437856a9b20c14378659ab20c1437865a9b20c14387569ab20c1438756a9b20c14387659ab20))) (.branch 96 (.branch 95 (.leaf 0xc1436587a9b20c15634789ab20c1563478a9b20c15634879ab20c1563487a9b20c15643789ab20c1564378a9b20c15643879ab20c1564387a9b20c16534789ab20c1653478a9b20c16534879ab20c1653487a9b20c16543789ab20c1654378a9b20c16543879ab20) (.leaf 0xc2a98765431b0c13456789ab20c1345678a9b20c13456879ab20c1345687a9b20c13465789ab20c1346578a9b20c13465879ab20c1346587a9b20c14356789ab20c1435678a9b20c14356879ab20c1435687a9b20c14365789ab20c1436578a9b20c14365879ab20)) (.branch 97 (.leaf 0xc287a965431b0c29a7856341b0c29a7856431b0c29a7865341b0c29a7865431b0c29a8756341b0c29a8756431b0c29a8765341b0c29a8765431b0c2a97856341b0c2a97856431b0c2a97865341b0c2a97865431b0c2a98756341b0c2a98756431b0c2a98765341b0) (.branch 98 (.leaf 0xc2a96587431b0c2789a56341b0c2789a56431b0c2789a65341b0c2789a65431b0c278a956341b0c278a956431b0c278a965341b0c278a965431b0c2879a56341b0c2879a56431b0c2879a65341b0c2879a65431b0c287a956341b0c287a956431b0c287a965341b0) (.leaf 0xc265a987431b0c29a5678341b0c29a5678431b0c29a5687341b0c29a5687431b0c29a6578341b0c29a6578431b0c29a6587341b0c29a6587431b0c2a95678341b0c2a95678431b0c2a95687341b0c2a95687431b0c2a96578341b0c2a96578431b0c2a96587341b0))))) (.branch 103 (.branch 101 (.branch 100 (.leaf 0xc28765a9431b0c2569a78341b0c2569a78431b0c2569a87341b0c2569a87431b0c256a978341b0c256a978431b0c256a987341b0c256a987431b0c2659a78341b0c2659a78431b0c2659a87341b0c2659a87431b0c265a978341b0c265a978431b0c265a987341b0) (.leaf 0xc26587a9431b0c278569a341b0c278569a431b0c27856a9341b0c27856a9431b0c278659a341b0c278659a431b0c27865a9341b0c27865a9431b0c287569a341b0c287569a431b0c28756a9341b0c28756a9431b0c287659a341b0c287659a431b0c28765a9341b0)) (.branch 102 (.leaf 0xc2a98743651b0c256789a341b0c256789a431b0c25678a9341b0c25678a9431b0c256879a341b0c256879a431b0c25687a9341b0c25687a9431b0c265789a341b0c265789a431b0c26578a9341b0c26578a9431b0c265879a341b0c265879a431b0c26587a9341b0) (.leaf 0xc287a943651b0c29a7834561b0c29a7834651b0c29a7843561b0c29a7843651b0c29a8734561b0c29a8734651b0c29a8743561b0c29a8743651b0c2a97834561b0c2a97834651b0c2a97843561b0c2a97843651b0c2a98734561b0c2a98734651b0c2a98743561b0))) (.branch 105 (.branch 104 (.leaf 0xc2a94387651b0c2789a34561b0c2789a34651b0c2789a43561b0c2789a43651b0c278a934561b0c278a934651b0c278a943561b0c278a943651b0c2879a34561b0c2879a34651b0c2879a43561b0c2879a43651b0c287a934561b0c287a934651b0c287a943561b0) (.leaf 0xc243a987651b0c29a3478561b0c29a3478651b0c29a3487561b0c29a3487651b0c29a4378561b0c29a4378651b0c29a4387561b0c29a4387651b0c2a93478561b0c2a93478651b0c2a93487561b0c2a93487651b0c2a94378561b0c2a94378651b0c2a94387561b0)) (.branch 106 (.leaf 0xc28743a9651b0c2349a78561b0c2349a78651b0c2349a87561b0c2349a87651b0c234a978561b0c234a978651b0c234a987561b0c234a987651b0c2439a78561b0c2439a78651b0c2439a87561b0c2439a87651b0c243a978561b0c243a978651b0c243a987561b0) (.branch 107 (.leaf 0xc24387a9651b0c278349a561b0c278349a651b0c27834a9561b0c27834a9651b0c278439a561b0c278439a651b0c27843a9561b0c27843a9651b0c287349a561b0c287349a651b0c28734a9561b0c28734a9651b0c287439a561b0c287439a651b0c28743a9561b0) (.leaf 0xc2a96543871b0c234789a561b0c234789a651b0c23478a9561b0c23478a9651b0c234879a561b0c234879a651b0c23487a9561b0c23487a9651b0c243789a561b0c243789a651b0c24378a9561b0c24378a9651b0c243879a561b0c243879a651b0c24387a9561b0))))))) (.branch 126 (.branch 117 (.branch 112 (.branch 110 (.branch 109 (.leaf 0xc265a943871b0c29a5634781b0c29a5634871b0c29a5643781b0c29a5643871b0c29a6534781b0c29a6534871b0c29a6543781b0c29a6543871b0c2a95634781b0c2a95634871b0c2a95643781b0c2a95643871b0c2a96534781b0c2a96534871b0c2a96543781b0) (.leaf 0xc2a94365871b0c2569a34781b0c2569a34871b0c2569a43781b0c2569a43871b0c256a934781b0c256a934871b0c256a943781b0c256a943871b0c2659a34781b0c2659a34871b0c2659a43781b0c2659a43871b0c265a934781b0c265a934871b0c265a943781b0)) (.branch 111 (.leaf 0xc243a965871b0c29a3456781b0c29a3456871b0c29a3465781b0c29a3465871b0c29a4356781b0c29a4356871b0c29a4365781b0c29a4365871b0c2a93456781b0c2a93456871b0c2a93465781b0c2a93465871b0c2a94356781b0c2a94356871b0c2a94365781b0) (.leaf 0xc26543a9871b0c2349a56781b0c2349a56871b0c2349a65781b0c2349a65871b0c234a956781b0c234a956871b0c234a965781b0c234a965871b0c2439a56781b0c2439a56871b0c2439a65781b0c2439a65871b0c243a956781b0c243a956871b0c243a965781b0))) (.branch 114 (.branch 113 (.leaf 0xc24365a9871b0c256349a781b0c256349a871b0c25634a9781b0c25634a9871b0c256439a781b0c256439a871b0c25643a9781b0c25643a9871b0c265349a781b0c265349a871b0c26534a9781b0c26534a9871b0c265439a781b0c265439a871b0c26543a9781b0) (.leaf 0xc2876543a91b0c234569a781b0c234569a871b0c23456a9781b0c23456a9871b0c234659a781b0c234659a871b0c23465a9781b0c23465a9871b0c243569a781b0c243569a871b0c24356a9781b0c24356a9871b0c243659a781b0c243659a871b0c24365a9781b0)) (.branch 115 (.leaf 0xc2658743a91b0c27856349a1b0c2785634a91b0c27856439a1b0c2785643a91b0c27865349a1b0c2786534a91b0c27865439a1b0c2786543a91b0c28756349a1b0c2875634a91b0c28756439a1b0c2875643a91b0c28765349a1b0c2876534a91b0c28765439a1b0) (.branch 116 (.leaf 0xc2874365a91b0c25678349a1b0c2567834a91b0c25678439a1b0c2567843a91b0c25687349a1b0c2568734a91b0c25687439a1b0c2568743a91b0c26578349a1b0c2657834a91b0c26578439a1b0c2657843a91b0c26587349a1b0c2658734a91b0c26587439a1b0) (.leaf 0xc2438765a91b0c27834569a1b0c2783456a91b0c27834659a1b0c2783465a91b0c27843569a1b0c2784356a91b0c27843659a1b0c2784365a91b0c28734569a1b0c2873456a91b0c28734659a1b0c2873465a91b0c28743569a1b0c2874356a91b0c28743659a1b0))))) (.branch 121 (.branch 119 (.branch 118 (.leaf 0xc2654387a91b0c23478569a1b0c2347856a91b0c23478659a1b0c2347865a91b0c23487569a1b0c2348756a91b0c23487659a1b0c2348765a91b0c24378569a1b0c2437856a91b0c24378659a1b0c2437865a91b0c24387569a1b0c2438756a91b0c24387659a1b0) (.leaf 0xc2436587a91b0c25634789a1b0c2563478a91b0c25634879a1b0c2563487a91b0c25643789a1b0c2564378a91b0c25643879a1b0c2564387a91b0c26534789a1b0c2653478a91b0c26534879a1b0c2653487a91b0c26543789a1b0c2654378a91b0c26543879a1b0)) (.branch 120 (.leaf 0xc1a98765432b0c23456789a1b0c2345678a91b0c23456879a1b0c2345687a91b0c23465789a1b0c2346578a91b0c23465879a1b0c2346587a91b0c24356789a1b0c2435678a91b0c24356879a1b0c2435687a91b0c24365789a1b0c2436578a91b0c24365879a1b0) (.leaf 0xc187a965432b0c19a7856342b0c19a7856432b0c19a7865342b0c19a7865432b0c19a8756342b0c19a8756432b0c19a8765342b0c19a8765432b0c1a97856342b0c1a97856432b0c1a97865342b0c1a97865432b0c1a98756342b0c1a98756432b0c1a98765342b0))) (.branch 123 (.branch 122 (.leaf 0xc1a96587432b0c1789a56342b0c1789a56432b0c1789a65342b0c1789a65432b0c178a956342b0c178a956432b0c178a965342b0c178a965432b0c1879a56342b0c1879a56432b0c1879a65342b0c1879a65432b0c187a956342b0c187a956432b0c187a965342b0) (.leaf 0xc165a987432b0c19a5678342b0c19a5678432b0c19a5687342b0c19a5687432b0c19a6578342b0c19a6578432b0c19a6587342b0c19a6587432b0c1a95678342b0c1a95678432b0c1a95687342b0c1a95687432b0c1a96578342b0c1a96578432b0c1a96587342b0)) (.branch 124 (.leaf 0xc18765a9432b0c1569a78342b0c1569a78432b0c1569a87342b0c1569a87432b0c156a978342b0c156a978432b0c156a987342b0c156a987432b0c1659a78342b0c1659a78432b0c1659a87342b0c1659a87432b0c165a978342b0c165a978432b0c165a987342b0) (.branch 125 (.leaf 0xc16587a9432b0c178569a342b0c178569a432b0c17856a9342b0c17856a9432b0c178659a342b0c178659a432b0c17865a9342b0c17865a9432b0c187569a342b0c187569a432b0c18756a9342b0c18756a9432b0c187659a342b0c187659a432b0c18765a9342b0) (.leaf 0xc1a98743652b0c156789a342b0c156789a432b0c15678a9342b0c15678a9432b0c156879a342b0c156879a432b0c15687a9342b0c15687a9432b0c165789a342b0c165789a432b0c16578a9342b0c16578a9432b0c165879a342b0c165879a432b0c16587a9342b0)))))) (.branch 135 (.branch 130 (.branch 128 (.branch 127 (.leaf 0xc187a943652b0c19a7834562b0c19a7834652b0c19a7843562b0c19a7843652b0c19a8734562b0c19a8734652b0c19a8743562b0c19a8743652b0c1a97834562b0c1a97834652b0c1a97843562b0c1a97843652b0c1a98734562b0c1a98734652b0c1a98743562b0) (.leaf 0xc1a94387652b0c1789a34562b0c1789a34652b0c1789a43562b0c1789a43652b0c178a934562b0c178a934652b0c178a943562b0c178a943652b0c1879a34562b0c1879a34652b0c1879a43562b0c1879a43652b0c187a934562b0c187a934652b0c187a943562b0)) (.branch 129 (.leaf 0xc143a987652b0c19a3478562b0c19a3478652b0c19a3487562b0c19a3487652b0c19a4378562b0c19a4378652b0c19a4387562b0c19a4387652b0c1a93478562b0c1a93478652b0c1a93487562b0c1a93487652b0c1a94378562b0c1a94378652b0c1a94387562b0) (.leaf 0xc18743a9652b0c1349a78562b0c1349a78652b0c1349a87562b0c1349a87652b0c134a978562b0c134a978652b0c134a987562b0c134a987652b0c1439a78562b0c1439a78652b0c1439a87562b0c1439a87652b0c143a978562b0c143a978652b0c143a987562b0))) (.branch 132 (.branch 131 (.leaf 0xc14387a9652b0c178349a562b0c178349a652b0c17834a9562b0c17834a9652b0c178439a562b0c178439a652b0c17843a9562b0c17843a9652b0c187349a562b0c187349a652b0c18734a9562b0c18734a9652b0c187439a562b0c187439a652b0c18743a9562b0) (.leaf 0xc1a96543872b0c134789a562b0c134789a652b0c13478a9562b0c13478a9652b0c134879a562b0c134879a652b0c13487a9562b0c13487a9652b0c143789a562b0c143789a652b0c14378a9562b0c14378a9652b0c143879a562b0c143879a652b0c14387a9562b0)) (.branch 133 (.leaf 0xc165a943872b0c19a5634782b0c19a5634872b0c19a5643782b0c19a5643872b0c19a6534782b0c19a6534872b0c19a6543782b0c19a6543872b0c1a95634782b0c1a95634872b0c1a95643782b0c1a95643872b0c1a96534782b0c1a96534872b0c1a96543782b0) (.branch 134 (.leaf 0xc1a94365872b0c1569a34782b0c1569a34872b0c1569a43782b0c1569a43872b0c156a934782b0c156a934872b0c156a943782b0c156a943872b0c1659a34782b0c1659a34872b0c1659a43782b0c1659a43872b0c165a934782b0c165a934872b0c165a943782b0) (.leaf 0xc143a965872b0c19a3456782b0c19a3456872b0c19a3465782b0c19a3465872b0c19a4356782b0c19a4356872b0c19a4365782b0c19a4365872b0c1a93456782b0c1a93456872b0c1a93465782b0c1a93465872b0c1a94356782b0c1a94356872b0c1a94365782b0))))) (.branch 139 (.branch 137 (.branch 136 (.leaf 0xc16543a9872b0c1349a56782b0c1349a56872b0c1349a65782b0c1349a65872b0c134a956782b0c134a956872b0c134a965782b0c134a965872b0c1439a56782b0c1439a56872b0c1439a65782b0c1439a65872b0c143a956782b0c143a956872b0c143a965782b0) (.leaf 0xc14365a9872b0c156349a782b0c156349a872b0c15634a9782b0c15634a9872b0c156439a782b0c156439a872b0c15643a9782b0c15643a9872b0c165349a782b0c165349a872b0c16534a9782b0c16534a9872b0c165439a782b0c165439a872b0c16543a9782b0)) (.branch 138 (.leaf 0xc1876543a92b0c134569a782b0c134569a872b0c13456a9782b0c13456a9872b0c134659a782b0c134659a872b0c13465a9782b0c13465a9872b0c143569a782b0c143569a872b0c14356a9782b0c14356a9872b0c143659a782b0c143659a872b0c14365a9782b0) (.leaf 0xc1658743a92b0c17856349a2b0c1785634a92b0c17856439a2b0c1785643a92b0c17865349a2b0c1786534a92b0c17865439a2b0c1786543a92b0c18756349a2b0c1875634a92b0c18756439a2b0c1875643a92b0c18765349a2b0c1876534a92b0c18765439a2b0))) (.branch 141 (.branch 140 (.leaf 0xc1874365a92b0c15678349a2b0c1567834a92b0c15678439a2b0c1567843a92b0c15687349a2b0c1568734a92b0c15687439a2b0c1568743a92b0c16578349a2b0c1657834a92b0c16578439a2b0c1657843a92b0c16587349a2b0c1658734a92b0c16587439a2b0) (.leaf 0xc1438765a92b0c17834569a2b0c1783456a92b0c17834659a2b0c1783465a92b0c17843569a2b0c1784356a92b0c17843659a2b0c1784365a92b0c18734569a2b0c1873456a92b0c18734659a2b0c1873465a92b0c18743569a2b0c1874356a92b0c18743659a2b0)) (.branch 142 (.leaf 0xc1654387a92b0c13478569a2b0c1347856a92b0c13478659a2b0c1347865a92b0c13487569a2b0c1348756a92b0c13487659a2b0c1348765a92b0c14378569a2b0c1437856a92b0c14378659a2b0c1437865a92b0c14387569a2b0c1438756a92b0c14387659a2b0) (.branch 143 (.leaf 0xc1436587a92b0c15634789a2b0c1563478a92b0c15634879a2b0c1563487a92b0c15643789a2b0c1564378a92b0c15643879a2b0c1564387a92b0c16534789a2b0c1653478a92b0c16534879a2b0c1653487a92b0c16543789a2b0c1654378a92b0c16543879a2b0) (.leaf 0xc13456789a2b0c1345678a92b0c13456879a2b0c1345687a92b0c13465789a2b0c1346578a92b0c13465879a2b0c1346587a92b0c14356789a2b0c1435678a92b0c14356879a2b0c1435687a92b0c14365789a2b0c1436578a92b0c14365879a2b0)))))))))

private def codeAt (i : Nat) : Nat :=
  ((packed.get (i / 16)) >>> (52 * (i % 16))) % (2^52)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem sameCodes : (List.range 2303).map codeAt = E19StarInsidePermutations.codes := by
  decide +kernel

theorem code_mem (i : Nat) (hi : i < 2303) : codeAt i ∈ E19StarInsidePermutations.codes := by
  rw [← sameCodes]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end E19StarInsideCodeIndex
end
section
/- Check inside-star coverage using one symmetry witness for each rejected prefix. -/

open Finset
open E19StarInsideEnumeration E19StarInsidePrefixSearch E19StarOutsidePrefixSearch
open E19StarLayoutOrder E19StarOutsideMaskMap
open E19H3Case5BitPartition (compatible)
open E19H3SmallTables E19H3SmallCases

namespace E19StarInsideCertificateTree

private inductive Certificate where
  | skip : Nat → Certificate
  | color : Nat → Certificate
  | branch : List Certificate → Certificate

private def sortedMasks (xs : List Nat) : List Nat := xs.dedup.insertionSort (· ≤ ·)

private theorem sortedMasks_eq (xs : List Nat) :
    sortedMasks xs = xs.toFinset.sort (· ≤ ·) := by
  have hp : (sortedMasks xs).Perm xs.dedup := List.perm_insertionSort _ _
  have hnd : (sortedMasks xs).Nodup := hp.nodup_iff.mpr (List.nodup_dedup _)
  have hs : (sortedMasks xs).SortedLT :=
    (List.pairwise_insertionSort _ _).sortedLE.sortedLT_of_nodup hnd
  exact hs.eq_of_mem_iff (sortedLT_sort _) (fun m => by
    rw [hp.mem_iff,List.mem_dedup,mem_sort,List.mem_toFinset])

private def smaller (xs : List Nat) (code : Nat) : Bool :=
  Nat.blt (weight (sortedMasks (xs.map (mapMask code)))) (weight xs)

private def skipValid (xs : List Nat) (i : Nat) : Bool :=
  Nat.blt i 2303 && smaller xs (E19StarInsideCodeIndex.codeAt i)

private theorem skip_ne_prefix (xs : List Nat) (i : Nat)
    (hskip : skipValid xs i = true) (hmin : prefixOK xs = true) : False := by
  obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp hskip
  have hc := E19StarInsideCodeIndex.code_mem i (Nat.blt_eq.mp hi)
  have hle := Nat.ble_eq.mp (List.all_eq_true.mp hmin _ hc)
  unfold smaller at hs
  rw [sortedMasks_eq] at hs
  exact (Nat.not_lt_of_ge hle) (Nat.blt_eq.mp hs)

private def checkWith (accept : List Nat → Nat → Bool) (n : Nat) :
    List Nat → List Nat → Certificate → Bool :=
  Nat.rec
    (fun initial _ cert =>
      match cert with
      | .skip i => skipValid initial i
      | .color p => !admissible (start ++ initial) || accept (start ++ initial) p
      | .branch _ => false)
    (fun _ previous initial pool cert =>
      match cert with
      | .skip i => skipValid initial i
      | .color _ => false
      | .branch proofs =>
        zipAll (fun m c => previous (initial ++ [m])
          (pool.filter fun k => Nat.blt m k && compatible m k) c) pool proofs)
    n

theorem soundWith (accept : List Nat → Nat → Bool) (n : Nat) (initial pool : List Nat)
    (cert : Certificate) (hcert : checkWith accept n initial pool cert = true)
    (hmin : prefixOK initial = true)
    (G : List Nat) (hG : G ∈ grow prefixOK n initial pool)
    (hadm : admissible (start ++ G) = true) :
    ∃ pack, accept (start ++ G) pack = true := by
  induction n generalizing initial pool cert G with
  | zero =>
    cases cert with
    | skip i => exact False.elim (skip_ne_prefix initial i hcert hmin)
    | color p =>
      have he : G = initial := List.mem_singleton.mp hG
      subst G
      have h : (!admissible (start ++ initial) || accept (start ++ initial) p) = true := hcert
      exact ⟨p,by simpa only [hadm,Bool.not_true,Bool.false_or] using h⟩
    | branch _ => contradiction
  | succ n ih =>
    cases cert with
    | skip i => exact False.elim (skip_ne_prefix initial i hcert hmin)
    | color _ => contradiction
    | branch proofs =>
      obtain ⟨m,hm,hG⟩ := List.mem_flatMap.mp hG
      by_cases hh : prefixOK (initial ++ [m]) = true
      · simp only [hh,if_true] at hG
        have hc : zipAll (fun m c => checkWith accept n (initial ++ [m])
            (pool.filter fun k => Nat.blt m k && compatible m k) c) pool proofs = true := hcert
        obtain ⟨c,hc⟩ := zipAll_exists _ _ _ hc hm
        exact ih _ _ c hc hh G hG hadm
      · simp [hh] at hG

private abbrev check := checkWith E19StarPackedColorCheck.valid

theorem sound (n : Nat) (initial pool : List Nat) (cert : Certificate)
    (hcert : check n initial pool cert = true)
    (hmin : prefixOK initial = true)
    (G : List Nat) (hG : G ∈ grow prefixOK n initial pool)
    (hadm : admissible (start ++ G) = true) :
    ∃ pack, E19StarPackedColorCheck.valid (start ++ G) pack = true :=
  soundWith E19StarPackedColorCheck.valid n initial pool cert hcert hmin G hG hadm

theorem cover_step (n : Nat) (initial pool : List Nat)
    (next : ∀ m ∈ pool, prefixOK (initial ++ [m]) = true →
      ∀ G ∈ grow prefixOK n (initial ++ [m])
        (pool.filter fun k => Nat.blt m k && compatible m k),
          admissible (start ++ G) = true →
          ∃ p, E19StarPackedColorCheck.valid (start ++ G) p = true) :
    ∀ G ∈ grow prefixOK (n+1) initial pool, admissible (start ++ G) = true →
      ∃ p, E19StarPackedColorCheck.valid (start ++ G) p = true := by
  intro G hG hadm
  obtain ⟨m,hm,hchild⟩ := List.mem_flatMap.mp hG
  by_cases h : prefixOK (initial ++ [m]) = true
  · simp only [h,if_true] at hchild
    exact next m hm h G hchild hadm
  · simp [h] at hchild

theorem coverage (n : Nat) (allowed : List Nat) (cert : Certificate)
    (hcert : check n [] allowed cert = true) :
    ∀ G ∈ (prunedFrom n allowed).filter admissible, ∃ pack, E19StarPackedColorCheck.valid G pack = true := by
  have hempty : prefixOK [] = true := by
    apply List.all_eq_true.mpr
    intro c _
    rfl
  intro G hG
  obtain ⟨hmem,hadm⟩ := List.mem_filter.mp hG
  obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hmem
  exact sound n [] allowed cert hcert hempty tail htail hadm

end E19StarInsideCertificateTree
end
section
/- Limit the inside-star search to layouts whose unused star point has degree zero. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19StarOutsidePrefixOrder
open E19StarCanonBase (decode decode_encode)
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsideZeroCoverage

private def pool0 : List Nat := pool.filter (fun m => !m.testBit 12)

theorem covered_pool0 (D : Finset Block)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert E19StarInsideCanon.base E19StarInsideCanon.petals,
      (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hDzero : ∀ A ∈ D, (12 : Fin 13) ∉ A) (m : Nat) (hm : m ∈ masks D) : m ∈ pool0 := by
  refine List.mem_filter.mpr ⟨(mask_geometry D hD hside hlin).1 m hm,?_⟩
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp hm)
  have h : (12 : Fin 13) ∉ decode (encodeBlock A) := by rw [decode_encode]; exact hDzero A hA
  simp only [decode,mem_filter,mem_univ,true_and] at h
  cases hb : (encodeBlock A).testBit 12 with
  | false => rfl
  | true => exact False.elim (h hb)

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = 11)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (hzero : ∃ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id ∧
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card = 0)
    (covered : ∀ G ∈ (prunedFrom 6 pool0).filter admissible,
      ∃ p, E19StarPackedColorCheck.valid G p = true) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let S := ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id
  let U : Finset (Fin 13) := univ \ S
  have hU : U.card = 1 := by simp [U,card_sdiff_of_subset (subset_univ S),S,hS12]
  obtain ⟨u,hu,hd⟩ := hzero
  have hfree (w : Fin 13) (hw : w ∉ S) :
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 0 := by
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w,hw⟩
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u,hu⟩
    have hh : w = u := card_le_one.mp hU.le w hwU u huU
    simp [hh,hd]
  refine E19StarInsideLayouts.color L hsize hlin b hb hb4 hb3 v hvb 11 hcard hS5 hS12 hmax 0 hfree ?_
  intro D hcardD hD hside hlinD hmaxD hfreeD hmin
  have hDzero (A : Block) (hA : A ∈ D) : (12 : Fin 13) ∉ A := by
    intro hx
    have hp : 0 < ((insert E19StarInsideCanon.base (E19StarInsideCanon.petals ∪ D)).filter
        fun B => (12 : Fin 13) ∈ B).card := card_pos.mpr ⟨A,mem_filter.mpr
      ⟨mem_insert_of_mem (mem_union_right _ hA),hx⟩⟩
    exact Nat.not_lt_of_ge hfreeD hp
  have hpool := covered_pool0 D hD hside hlinD hDzero
  have hm := complete_prunedFrom D 6 hcardD pool0 hpool hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  obtain ⟨p,hp⟩ := covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩)
  exact ⟨p,E19StarPackedColorCheck.valid_sound _ _ hp⟩

end E19StarInsideZeroCoverage
end
section
/- Complete a large-block coloring using pair sums on the unused pairs. -/

open Finset

namespace E19StarPairAvailability

private abbrev Block := Finset (Fin 13)

private def large (L : Finset Block) : Finset Block := L.filter (fun B => 3 ≤ B.card)

private theorem two_member (A : Block) (hA : A.card = 2) (x : Fin 13) (hx : x ∈ A) :
    ∃ y, x ≠ y ∧ A = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hA
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨b,hab,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨a,hab.symm,by rw [Finset.pair_comm]⟩

theorem extend (L : Finset Block) (label : Fin 13 → ZMod 13)
    (hinj : Function.Injective label)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (color : ↑(large L) → ZMod 13)
    (hproper : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → color A ≠ color B)
    (havailable : ∀ A x, x ∈ A.1 → ∃ y, label x + label y = color A ∧
      (y = x ∨ ∃ D ∈ large L, x ∈ D ∧ y ∈ D)) :
    ∃ C : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B := by
  classical
  let c (A : ↑L) : ZMod 13 :=
    if h : A.1 ∈ large L then color ⟨A.1,h⟩ else ∑ x ∈ A.1, label x
  have hc (A : ↑L) (ha : A.1 ∈ large L) : c A = color ⟨A.1,ha⟩ := dif_pos ha
  have hc2 (A : ↑L) (ha : A.1 ∉ large L) (x : Fin 13) (hx : x ∈ A.1) :
      ∃ y, x ≠ y ∧ A.1 = {x,y} ∧ c A = label x + label y := by
    have hnot : ¬ 3 ≤ A.1.card := fun h => ha (mem_filter.mpr ⟨A.2,h⟩)
    have hcard := hsize A.1 A.2
    obtain ⟨y,hxy,he⟩ := two_member A.1 (by omega) x hx
    refine ⟨y,hxy,he,?_⟩
    change (if h : A.1 ∈ large L then color ⟨A.1,h⟩ else ∑ t ∈ A.1, label t) = _
    rw [dif_neg ha,he,sum_pair hxy]
  have cross (A B : ↑L) (ha : A.1 ∈ large L) (hb : B.1 ∉ large L)
      (x : Fin 13) (hx : x ∈ A.1) (hy : x ∈ B.1) : c A ≠ c B := by
    obtain ⟨y,hxy,hB,hcb⟩ := hc2 B hb x hy
    obtain ⟨z,hz,hcovered⟩ := havailable ⟨A.1,ha⟩ x hx
    intro he
    rw [hc A ha,hcb] at he
    have hzy : z = y := hinj (add_left_cancel (hz.trans he))
    subst z
    rcases hcovered with he | ⟨D,hD,hxD,hyD⟩
    · exact hxy he.symm
    · have hDB : B.1 ≠ D := fun h => hb (h.symm ▸ hD)
      have hi := hlin B.1 B.2 D (mem_filter.mp hD).1 hDB
      have hs : B.1 ⊆ D := by
        rw [hB]
        exact insert_subset hxD (singleton_subset_iff.mpr hyD)
      rw [inter_eq_left.mpr hs,hB,card_pair hxy] at hi
      omega
  refine ⟨fun A => ⟨(c A).val,ZMod.val_lt _⟩,?_⟩
  intro A B hne hI he
  have heq : c A = c B := ZMod.val_injective 13 (congrArg Fin.val he)
  obtain ⟨x,hx⟩ := hI
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  by_cases ha : A.1 ∈ large L
  · by_cases hb : B.1 ∈ large L
    · exact hproper ⟨A.1,ha⟩ ⟨B.1,hb⟩
        (fun h => hne (Subtype.ext (congrArg (fun X : ↑(large L) => X.1) h))) ⟨x,hx⟩
        ((hc A ha).symm.trans (heq.trans (hc B hb)))
    · exact cross A B ha hb x hxA hxB heq
  · by_cases hb : B.1 ∈ large L
    · exact cross B A hb ha x hxB hxA heq.symm
    · obtain ⟨y,_,hA,hcA⟩ := hc2 A ha x hxA
      obtain ⟨z,_,hB,hcB⟩ := hc2 B hb x hxB
      rw [hcA,hcB] at heq
      have hyz := hinj (add_left_cancel heq)
      exact hne (Subtype.ext (hA.trans (hyz ▸ hB.symm)))

end E19StarPairAvailability
end
section
/- Check compact color certificates for the large blocks of a star layout. -/

open Finset
open E19StarPairAvailability
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarPairAvailabilityCert

private def digit (p i : Nat) : Nat := (p >>> (4*i)) % 16

private def permOK (f g : Nat) : Bool :=
  (List.range 13).all fun i =>
    Nat.blt (digit f i) 13 && Nat.blt (digit g i) 13 &&
      (digit g (digit f i) == i) && (digit f (digit g i) == i)

private def partner (f g c i : Nat) : Nat := digit g ((c + 13 - digit f i) % 13)

private def rows (L : List Nat) (pack : Nat) : List (Nat × Nat) :=
  L.zipIdx.map fun (b,i) => (b,digit pack i)

private def agree (A B : Nat × Nat) : Prop :=
  A.1 = B.1 ∨ A.2 ≠ B.2 ∨ A.1 &&& B.1 = 0

private instance : DecidableRel agree := fun x y => by
  unfold agree
  infer_instance

private instance : Std.Symm agree := ⟨fun a b h => by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Nat.land_comm a.1 b.1 ▸ h))⟩

private def available (L : List Nat) (f g : Nat) (R : Nat × Nat) : Bool :=
  Nat.blt R.2 13 && (List.range 13).all fun i =>
    !R.1.testBit i || (partner f g R.2 i == i) ||
      (E19StarCompletionFast.neighbors i L).testBit (partner f g R.2 i)

private def check (L : List Nat) (f g c : Nat) : Bool :=
  permOK f g && decide ((rows L c).Pairwise agree) && (rows L c).all (available L f g)

private theorem perm_parts (f g : Nat) (h : permOK f g = true)
    {i : Nat} (hi : i < 13) :
    digit f i < 13 ∧ digit g i < 13 ∧ digit g (digit f i) = i ∧ digit f (digit g i) = i := by
  have ht := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa [Bool.and_eq_true, Nat.blt_eq, and_assoc] using ht

private theorem bit_neighbors (i j : Nat) (L : List Nat) :
    (E19StarCompletionFast.neighbors i L).testBit j = true ↔
      ∃ b ∈ L, b.testBit i = true ∧ b.testBit j = true := by
  induction L with
  | nil => simp [E19StarCompletionFast.neighbors]
  | cons b L ih =>
    cases h : b.testBit i <;>
      simp [E19StarCompletionFast.neighbors, h, Nat.testBit_or, ih, List.mem_cons,
        or_and_right, exists_or]

private theorem rows_first (L : List Nat) (p : Nat) : (rows L p).map Prod.fst = L := by
  simp [rows, List.map_map, Function.comp_def]

private theorem bit_mem (A : Block) (i : Fin 13) : (encodeBlock A).testBit i.val = true ↔ i ∈ A := by
  have h : i ∈ E19StarCanonBase.decode (encodeBlock A) ↔ i ∈ A := by
    rw [E19StarCanonBase.decode_encode]
  simpa only [E19StarCanonBase.decode,mem_filter,mem_univ,true_and] using h

private theorem partner_add (f g c i : Nat) (h : permOK f g = true)
    (hi : i < 13) (hc : c < 13) :
    partner f g c i < 13 ∧
      (digit f i : ZMod 13) + (digit f (partner f g c i) : ZMod 13) = (c : ZMod 13) := by
  let x := (c + 13 - digit f i) % 13
  have hx : x < 13 := Nat.mod_lt _ (by decide)
  obtain ⟨_,hg,_,hf⟩ := perm_parts f g h hx
  refine ⟨hg,?_⟩
  change (digit f i : ZMod 13) + (digit f (digit g x) : ZMod 13) = (c : ZMod 13)
  rw [hf, ← Nat.cast_add]
  apply ZMod.val_injective 13
  simp only [ZMod.val_natCast]
  have hi' := (perm_parts f g h hi).1
  dsimp [x]
  omega

private theorem proper_rows {L : List Nat} {p : Nat} (h : (rows L p).Pairwise agree)
    {a b : Nat × Nat} (ha : a ∈ rows L p) (hb : b ∈ rows L p) (hne : a.1 ≠ b.1)
    (i : Nat) (hi : a.1.testBit i = true) (hj : b.1.testBit i = true) : a.2 ≠ b.2 := by
  rcases h.forall ha hb (fun hEq => hne (congrArg Prod.fst hEq)) with e | e | e
  · exact False.elim (hne e)
  · exact e
  · have ht := congrArg (fun n : Nat => n.testBit i) e
    simp [hi,hj] at ht

theorem sound (L : Finset Block) (B : List Block) (f g c : Nat)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ A' ∈ L, A ≠ A' → (A ∩ A').card ≤ 1)
    (hB : ∀ A, A ∈ B ↔ A ∈ large L)
    (h : check (B.map encodeBlock) f g c = true) :
    ∃ C : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → C A ≠ C A' := by
  classical
  let masks := B.map encodeBlock
  have h' : check masks f g c = true := h
  obtain ⟨hab,hr⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨hf,hpair⟩ := Bool.and_eq_true_iff.mp hab
  have hp := of_decide_eq_true hpair
  have hrow (A : ↑(large L)) : ∃ n, (encodeBlock A.1,n) ∈ rows masks c := by
    have hA : encodeBlock A.1 ∈ masks := List.mem_map.mpr ⟨A.1,(hB _).2 A.2,rfl⟩
    rw [← rows_first masks c] at hA
    obtain ⟨⟨a,n⟩,ha,he⟩ := List.mem_map.mp hA
    exact ⟨n,he ▸ ha⟩
  let color (A : ↑(large L)) : Nat := (hrow A).choose
  have hmem (A : ↑(large L)) : (encodeBlock A.1,color A) ∈ rows masks c := (hrow A).choose_spec
  have havailable' (A : ↑(large L)) :
      available masks f g (encodeBlock A.1,color A) = true := List.all_eq_true.mp hr _ (hmem A)
  have hc (A : ↑(large L)) : color A < 13 :=
    Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (havailable' A)).1
  have hencode (A A' : Block) (hne : A ≠ A') : encodeBlock A ≠ encodeBlock A' := by
    intro he
    exact hne ((E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode A')))
  refine extend L (fun i => digit f i.val) ?_ hsize hlin (fun A => color A) ?_ ?_
  · intro a b he
    have he' := congrArg ZMod.val he
    simp only [ZMod.val_natCast] at he'
    rw [Nat.mod_eq_of_lt (perm_parts f g hf a.isLt).1,
      Nat.mod_eq_of_lt (perm_parts f g hf b.isLt).1] at he'
    exact Fin.ext ((perm_parts f g hf a.isLt).2.2.1.symm.trans
      ((congrArg (digit g) he').trans (perm_parts f g hf b.isLt).2.2.1))
  · intro A A' hne hI he
    obtain ⟨i,h⟩ := hI
    obtain ⟨hi,hi'⟩ := mem_inter.mp h
    have hb := (bit_mem A.1 i).2 hi
    have hb' := (bit_mem A'.1 i).2 hi'
    have hn : A.1 ≠ A'.1 := fun h => hne (Subtype.ext h)
    change (color A : ZMod 13) = (color A' : ZMod 13) at he
    have hcol := congrArg ZMod.val he
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hc A),Nat.mod_eq_of_lt (hc A')] at hcol
    exact proper_rows hp (hmem A) (hmem A') (hencode _ _ hn) i.val hb hb' hcol
  · intro A x hx
    let j := partner f g (color A) x.val
    obtain ⟨hj,hsum⟩ := partner_add f g (color A) x hf x.isLt (hc A)
    refine ⟨⟨j,hj⟩,hsum,?_⟩
    have hb := (bit_mem A.1 x).2 hx
    have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (havailable' A)).2 x.val
      (List.mem_range.mpr x.isLt)
    simp only [hb,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at ha
    rcases ha with he | he
    · exact Or.inl (Fin.ext he)
    · obtain ⟨b,hb,hi,hj'⟩ := (bit_neighbors x.val j masks).mp he
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hb
      exact Or.inr ⟨D,(hB D).mp hD,(bit_mem D x).1 hi,(bit_mem D ⟨j,hj⟩).1 hj'⟩

theorem transport (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ A' ∈ L, A ≠ A' → (A ∩ A').card ≤ 1)
    (B : List Block)
    (hB : ∀ b, b ∈ B ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = b)
    (f g c : Nat) (h : check (B.map encodeBlock) f g c = true) :
    ∃ C : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → C A ≠ C A' := by
  let M := L.image (Finset.image e)
  have hcard (A : Block) : (A.image e).card = A.card := card_image_of_injective _ e.injective
  have hMsize : ∀ A ∈ M, 2 ≤ A.card := by
    intro A hA
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    simpa only [hcard] using hsize D hD
  have hMlin : ∀ A ∈ M, ∀ A' ∈ M, A ≠ A' → (A ∩ A').card ≤ 1 := by
    intro A hA A' hA' hne
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    obtain ⟨D',hD',rfl⟩ := mem_image.mp hA'
    rw [← image_inter _ _ e.injective, hcard]
    exact hlin D hD D' hD' (fun he => hne (congrArg (Finset.image e) he))
  have hMlarge (b : Block) : b ∈ B ↔ b ∈ large M := by
    rw [hB,large,mem_filter]
    constructor
    · rintro ⟨A,hA,hbig,rfl⟩
      exact ⟨mem_image.mpr ⟨A,hA,rfl⟩,hcard A ▸ hbig⟩
    · rintro ⟨hM,hbig⟩
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hM
      exact ⟨A,hA,by simpa only [hcard] using hbig,rfl⟩
  obtain ⟨C,hC⟩ := sound M B f g c hMsize hMlin hMlarge h
  let E (A : ↑L) : ↑M := ⟨A.1.image e,mem_image.mpr ⟨A.1,A.2,rfl⟩⟩
  refine ⟨C ∘ E,?_⟩
  intro A A' hne hI
  apply hC
  · intro he
    exact hne (Subtype.ext (image_injective e.injective (congrArg Subtype.val he)))
  · change (A.1.image e ∩ A'.1.image e).Nonempty
    rw [← image_inter _ _ e.injective]
    exact hI.image e

end E19StarPairAvailabilityCert
end
section
/- Transfer pair-sum or explicit colorings from the finite inside-star layouts. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19StarInsideZeroCoverage
open E19H3Case5BitPartition (encodeBlock)

namespace E19StarInsidePairCoverage

private def Good (G : List Nat) : Prop :=
  (∃ p, E19StarPackedColorCheck.valid G p = true) ∨
    ∃ f g c, E19StarPairAvailabilityCert.check G f g c = true

private theorem transport (L : Finset Block) (e : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (B : List Block) (he : ∀ A, A ∈ B ↔ ∃ D ∈ L, 3 ≤ D.card ∧ D.image e = A)
    (h : Good (B.map encodeBlock)) :
    ∃ c : ↑L → Fin 13, ∀ A A', A ≠ A' → (A.1 ∩ A'.1).Nonempty → c A ≠ c A' := by
  rcases h with ⟨p,hp⟩ | ⟨f,g,c,hc⟩
  · exact E19StarColorTransport.color L e hsize hlin B he p
      (E19StarPackedColorCheck.valid_sound _ _ hp)
  · exact E19StarPairAvailabilityCert.transport L e hsize hlin B he f g c hc

theorem color (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible, Good G) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax 5 (fun w _ => hmax w) ?_
  intro D hDcard hD hside hlinD hmaxD _ hmin e he
  have hm := complete_pruned D (n-5) hDcard hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  exact transport L e hsize hlin (layout D) he (covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩))

theorem colorZero (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = 11)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (hzero : ∃ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id ∧
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card = 0)
    (covered : ∀ G ∈ (prunedFrom 6 pool0).filter admissible, Good G) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let S := ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id
  let U : Finset (Fin 13) := univ \ S
  have hU : U.card = 1 := by simp [U,card_sdiff_of_subset (subset_univ S),S,hS12]
  obtain ⟨u,hu,hd⟩ := hzero
  have hfree (w : Fin 13) (hw : w ∉ S) :
      ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 0 := by
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w,hw⟩
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u,hu⟩
    have hh : w = u := card_le_one.mp hU.le w hwU u huU
    simp [hh,hd]
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb 11 hcard hS5 hS12 hmax 0 hfree ?_
  intro D hDcard hD hside hlinD hmaxD hfreeD hmin e he
  have hDzero (A : Block) (hA : A ∈ D) : (12 : Fin 13) ∉ A := by
    intro hx
    have hp : 0 < ((insert E19StarInsideCanon.base (E19StarInsideCanon.petals ∪ D)).filter
        fun B => (12 : Fin 13) ∈ B).card := card_pos.mpr ⟨A,mem_filter.mpr
      ⟨mem_insert_of_mem (mem_union_right _ hA),hx⟩⟩
    exact Nat.not_lt_of_ge hfreeD hp
  have hpool := covered_pool0 D hD hside hlinD hDzero
  have hm := complete_prunedFrom D 6 hDcard pool0 hpool hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  exact transport L e hsize hlin (layout D) he (covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩))

end E19StarInsidePairCoverage
end
section
/- Preserve the degree of the point outside the support of an inside star. -/

open Finset
open scoped Classical
open E19StarNormalize E19StarInsideCanon E19StarInsideLayouts
open E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19H3Case5BitPartition (encodeBlock)
open E19StarCanonBase (decode decode_encode)
open E19StarInsidePairCoverage (Good)

namespace E19StarInsideLayoutCount

private theorem preserves_symm {e : Fin 13 ≃ Fin 13}
    (he : E19StarInsidePermutations.preserves e) : E19StarInsidePermutations.preserves e.symm := by
  obtain ⟨h0,hP,hB⟩ := he
  refine ⟨?_,?_,?_⟩
  · exact (congrArg e.symm h0.symm).trans (e.symm_apply_apply 0)
  · have hf : (Finset.image e.symm ∘ Finset.image e : Block → Block) = id := by
      funext A
      simp [image_image,Function.comp_def]
    conv_lhs => rw [← hP]
    rw [image_image,hf,image_id]
  · conv_lhs => rw [← hB]
    simp [image_image,Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem colorWith (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (P : Nat → Prop)
    (hfree : ∀ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id →
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card))
    (lookup : ∀ (D : Finset Block), D.card = n - 5 →
      (∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) →
      (∀ A ∈ D, ∀ B ∈ insert base petals, (A ∩ B).card ≤ 1) →
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ w : Fin 13, ((insert base (petals ∪ D)).filter fun A => w ∈ A).card ≤ 5) →
      P (((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card) →
      (∀ q : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves q →
        E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image q))) →
      ∀ e : Fin 13 ≃ Fin 13,
        (∀ B, B ∈ layout D ↔ ∃ A ∈ L, 3 ≤ A.card ∧ A.image e = B) →
        ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let L3 := L.filter fun A => 3 ≤ A.card
  let S := L3.filter fun A => v ∈ A
  let R := L3 \ S
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hbS : b ∈ S := mem_filter.mpr ⟨hbL3,hvb⟩
  have hSL3 : S ⊆ L3 := filter_subset _ _
  have hSL : S ⊆ L := hSL3.trans (filter_subset _ _)
  have hRL : R ⊆ L := sdiff_subset.trans (filter_subset _ _)
  have hS3 (A : Block) (hA : A ∈ S) (hne : A ≠ b) : A.card = 3 ∧ v ∈ A :=
    ⟨(hb3 A (hSL hA) hne).antisymm (mem_filter.mp (hSL3 hA)).2,(mem_filter.mp hA).2⟩
  have hR3 (A : Block) (hA : A ∈ R) : A.card = 3 ∧ v ∉ A := by
    obtain ⟨hA3,hnS⟩ := mem_sdiff.mp hA
    have hne : A ≠ b := fun he => hnS (he ▸ hbS)
    exact ⟨(hb3 A (hRL hA) hne).antisymm (mem_filter.mp hA3).2,
      fun h => hnS (mem_filter.mpr ⟨hA3,h⟩)⟩
  obtain ⟨e0,he00,he0b,he0S⟩ := canonical S v hS5 hS12 b hbS hb4 hvb hS3
    (fun A hA B hB => hlin A (hSL hA) B (hSL hB))
  obtain ⟨q,hq,hmin⟩ := E19StarInsidePermutations.minimal (R.image (Finset.image e0.symm))
  let e := q.symm.trans e0
  obtain ⟨hq0,hqP,hqB⟩ := preserves_symm hq
  have he0 : e 0 = v := by
    change e0 (q.symm 0) = v
    rw [hq0,he00]
  have heSym : (Finset.image e : Block → Block) =
      Finset.image e0 ∘ Finset.image q.symm := by
    funext A
    change A.image (fun a => e0 (q.symm a)) = (A.image q.symm).image e0
    rw [image_image]
    rfl
  have heS : petals.image (Finset.image e) = S.erase b := by
    rw [heSym,← image_image,hqP,he0S]
  have heb : base.image e = b := by rw [heSym,Function.comp_apply,hqB,he0b]
  let norm := (Finset.image e.symm : Block → Block)
  let D := R.image norm
  have heD : D = (R.image (Finset.image e0.symm)).image (Finset.image q) := by
    unfold D
    rw [image_image]
    congr 1
    funext A
    change A.image (fun a => q (e0.symm a)) = (Finset.image q ∘ Finset.image e0.symm) A
    rw [Function.comp_apply,image_image]
    rfl
  let F := (Finset.image e : Block → Block)
  have hinv (A : Block) : F (norm A) = A := by simp [F,norm,image_image]
  have hnormF (A : Block) : norm (F A) = A := by simp [F,norm,image_image]
  have hF : Function.Injective F := image_injective e.injective
  have hnorm : Function.Injective norm := image_injective e.symm.injective
  have hDcard : D.card = n-5 := by
    rw [show D.card = R.card from card_image_of_injective _ hnorm,show R = L3 \ S from rfl,
      card_sdiff_of_subset hSL3,hcard,hS5]
  have hDF : D.image F = R := by
    rw [show D = R.image norm from rfl,image_image]
    have he : F ∘ norm = id := funext hinv
    rw [he,image_id]
  have hDFmem (A : Block) (hA : A ∈ D) : F A ∈ R := hDF ▸ mem_image_of_mem F hA
  have hD3 (A : Block) (hA : A ∈ D) : A.card = 3 ∧ 0 ∉ A := by
    obtain ⟨ha,hnot⟩ := hR3 (F A) (hDFmem A hA)
    have hc : (F A).card = A.card := card_image_of_injective _ e.injective
    exact ⟨hc.symm.trans ha,fun hv => hnot (he0 ▸ mem_image_of_mem e hv)⟩
  have hside (A B : Block) : (A ∩ B).card = (F A ∩ F B).card := by
    change _ = (A.image e ∩ B.image e).card
    rw [← image_inter _ _ e.injective,card_image_of_injective _ e.injective]
  have hDb (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ insert base petals) :
      (A ∩ B).card ≤ 1 := by
    have hBS : F B ∈ S := by
      rcases mem_insert.mp hB with rfl | hB
      · exact show base.image e ∈ S from heb.symm ▸ hbS
      · exact (mem_erase.mp (heS ▸ mem_image_of_mem F hB)).2
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hSL hBS)
      (fun he => (mem_sdiff.mp (hDFmem A hA)).2 (he.symm ▸ hBS))
  have hDD (A : Block) (hA : A ∈ D) (B : Block) (hB : B ∈ D) (he : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    rw [hside]
    exact hlin _ (hRL (hDFmem A hA)) _ (hRL (hDFmem B hB)) (fun h => he (hF h))
  have hwhole : (insert base (petals ∪ D)).image F = L3 := by
    rw [image_insert,image_union,hDF,show F base = b from heb,show petals.image F = S.erase b from heS]
    rw [← insert_union,insert_erase hbS,union_sdiff_of_subset hSL3]
  have hdegree (w : Fin 13) :
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card =
        (L3.filter fun A => e w ∈ A).card := by
    let Z := insert base (petals ∪ D)
    have hw (A : Block) : w ∈ A ↔ e w ∈ F A := by simp [F]
    have he : (Z.filter fun A => w ∈ A).image F = L3.filter (fun A => e w ∈ A) := by
      rw [← hwhole]
      ext B
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨A,⟨hA,hwA⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(hw A).mp hwA⟩
      · rintro ⟨⟨A,hA,rfl⟩,hwA⟩
        exact ⟨A,⟨hA,(hw A).mpr hwA⟩,rfl⟩
    rw [← show ((Z.filter fun A => w ∈ A).image F).card =
      ((insert base (petals ∪ D)).filter fun A => w ∈ A).card from card_image_of_injective _ hF,he]
  have hout : e 12 ∉ S.biUnion id := by
    rintro hw
    obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
    by_cases hAb : A = b
    · subst A
      have he : e 12 ∈ base.image e := heb.symm ▸ hwA
      exact (by decide : (12 : Fin 13) ∉ base) (by simpa using he)
    · have hA' : A ∈ petals.image F := heS.symm ▸ mem_erase.mpr ⟨hAb,hA⟩
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      have hb12 : ∀ k : Fin 5, (12 : Fin 13) ∉ petal k := by decide +kernel
      exact hb12 i (by simpa [F] using hwA)
  refine lookup D hDcard hD3 hDb hDD
    (fun w => (hdegree w).trans_le (hmax (e w))) ((hdegree 12).symm ▸ hfree (e 12) hout)
    (fun r hr => by simpa only [heD] using hmin r hr) e.symm ?_
  intro A
  rw [mem_layout]
  constructor
  · intro hA
    have hFA : F A ∈ L3 := hwhole ▸ mem_image_of_mem F hA
    exact ⟨F A,(mem_filter.mp hFA).1,(mem_filter.mp hFA).2,hnormF A⟩
  · rintro ⟨B,hB,hB3,rfl⟩
    have hB3' : B ∈ L3 := mem_filter.mpr ⟨hB,hB3⟩
    rw [← hwhole] at hB3'
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB3'
    have he : (F C).image e.symm = C := hnormF C
    rwa [he]

private def freeDegree (G : List Nat) : Nat := G.countP (fun m => m.testBit 12)

theorem freeDegree_eq (D : Finset Block) (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A) :
    freeDegree ((layout D).map encodeBlock) =
      ((insert base (petals ∪ D)).filter fun A => (12 : Fin 13) ∈ A).card := by
  have hset : (layout D).toFinset = insert base (petals ∪ D) := by
    ext A
    exact List.mem_toFinset.trans (mem_layout D A)
  have hb (A : Block) : (encodeBlock A).testBit 12 = decide ((12 : Fin 13) ∈ A) := by
    have he : ((12 : Fin 13) ∈ decode (encodeBlock A)) ↔ (12 : Fin 13) ∈ A := by rw [decode_encode]
    simp only [decode,mem_filter,mem_univ,true_and] at he
    exact Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm)
  unfold freeDegree
  rw [List.countP_map]
  simp only [Function.comp_def,hb]
  rw [← (layout_nodup D hD).card_eq_countP,hset]

theorem colorWithFreeDegree (L : Finset Block)
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Block) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ A ∈ L, A ≠ b → A.card ≤ 3)
    (v : Fin 13) (hvb : v ∈ b) (n : Nat)
    (hcard : (L.filter fun A => 3 ≤ A.card).card = n)
    (hS5 : ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).card = 5)
    (hS12 : (((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id).card = 12)
    (hmax : ∀ w : Fin 13, ((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card ≤ 5)
    (P : Nat → Prop)
    (hfree : ∃ w : Fin 13, w ∉ ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id ∧
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card))
    (covered : ∀ G ∈ (pruned (n-5)).filter admissible, P (freeDegree G) → Good G) :
    ∃ c : ↑L → Fin 13, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let S := ((L.filter fun A => 3 ≤ A.card).filter fun A => v ∈ A).biUnion id
  let U : Finset (Fin 13) := univ \ S
  have hU : U.card = 1 := by simp [U,card_sdiff_of_subset (subset_univ S),S,hS12]
  obtain ⟨u,hu,hd⟩ := hfree
  have hdegree (w : Fin 13) (hw : w ∉ S) :
      P (((L.filter fun A => 3 ≤ A.card).filter fun A => w ∈ A).card) := by
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w,hw⟩
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u,hu⟩
    have hh : w = u := card_le_one.mp hU.le w hwU u huU
    simpa [hh] using hd
  refine colorWith L hsize hlin b hb hb4 hb3 v hvb n hcard hS5 hS12 hmax P hdegree ?_
  intro D hDcard hD hside hlinD hmaxD hfreeD hmin e he
  have hm := complete_pruned D (n-5) hDcard hD hside hlinD hmin
  have hvalid := admissible_of_geometry D hD hmaxD
  have hd' : P (freeDegree ((layout D).map encodeBlock)) := by rwa [freeDegree_eq D hD]
  rcases covered _ (List.mem_filter.mpr ⟨hm,hvalid⟩) hd' with ⟨p,hp⟩ | ⟨f,g,c,hc⟩
  · exact E19StarColorTransport.color L e hsize hlin (layout D) he p
      (E19StarPackedColorCheck.valid_sound _ _ hp)
  · exact E19StarPairAvailabilityCert.transport L e hsize hlin (layout D) he f g c hc

end E19StarInsideLayoutCount
end
section
/- Cache the thirteen neighborhood masks for a compact pair-sum check. -/

open E19StarPairAvailabilityCert
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityFast

private def clip (L : List Nat) (i : Nat) : Nat := E19StarCompletionFast.neighbors i L &&& 8191

private def matrix (L : List Nat) : Nat :=
  (List.range 13).foldl (fun s i => add s i (clip L i)) 0

private theorem slot_fold (L : List Nat) (is : List Nat) (s n : Nat) :
    slot (is.foldl (fun s i => add s i (clip L i)) s) n =
      if n ∈ is then clip L n ||| slot s n else slot s n := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    have hb : clip L i < 2^13 := Nat.and_lt_two_pow _ (by decide : (8191 : Nat) < 2^13)
    rw [List.foldl_cons,ih,slot_add _ _ _ _ hb]
    by_cases h : i = n
    · subst n
      by_cases hi : i ∈ is <;> simp [hi]
    · have hn : n ≠ i := fun he => h he.symm
      simp [h,hn]

private theorem bit_matrix (L : List Nat) (i j : Nat) (hi : i < 13) (hj : j < 13) :
    (slot (matrix L) i).testBit j = (E19StarCompletionFast.neighbors i L).testBit j := by
  have hm : i ∈ List.range 13 := List.mem_range.mpr hi
  rw [matrix,slot_fold,if_pos hm]
  have hz : slot 0 i = 0 := by simp [slot]
  rw [hz,Nat.or_zero,clip,Nat.testBit_land]
  have hb : (8191 : Nat).testBit j = true := by
    change (2^13-1 : Nat).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  simp [hb]

private def availableCached (M f g : Nat) (R : Nat × Nat) : Bool :=
  Nat.blt R.2 13 && (List.range 13).all fun i =>
    let j := partner f g R.2 i
    !R.1.testBit i || (j == i) || (slot M i).testBit j

-- Match on the numeral before it is reused by every row of the certificate.
private def useMatrix (m : Nat) (check : Nat → Bool) : Bool :=
  match m with
  | 0 => check 0
  | n+1 => check (n+1)

private theorem useMatrix_eq (m : Nat) (check : Nat → Bool) :
    useMatrix m check = check m := by cases m <;> rfl

private def checkRows (L : List Nat) (f g c : Nat) : Bool :=
  decide ((rows L c).Pairwise agree) &&
    useMatrix (matrix L) (fun M => (rows L c).all (availableCached M f g))

private theorem available_eq (L : List Nat) (f g : Nat) (h : permOK f g = true)
    (R : Nat × Nat) : availableCached (matrix L) f g R = available L f g R := by
  unfold availableCached available
  congr 1
  have hbit (i : Nat) (hi : i ∈ List.range 13) :
      (slot (matrix L) i).testBit (partner f g R.2 i) =
        (E19StarCompletionFast.neighbors i L).testBit (partner f g R.2 i) := by
    have hpos : (R.2 + 13 - digit f i) % 13 < 13 := Nat.mod_lt _ (by decide)
    have hpart := List.all_eq_true.mp h _ (List.mem_range.mpr hpos)
    have hj : partner f g R.2 i < 13 :=
      Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hpart).1).1).2
    exact bit_matrix _ _ _ (List.mem_range.mp hi) hj
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hh i hi => hbit i hi ▸ hh i hi,fun hh i hi => (hbit i hi).symm ▸ hh i hi⟩

theorem check_eq (L : List Nat) (f g c : Nat) (h : permOK f g = true) :
    check L f g c = checkRows L f g c := by
  unfold check checkRows
  simp only [h,Bool.true_and,useMatrix_eq]
  congr 1
  exact List.all_congr rfl (fun row => (available_eq L f g h row).symm)

end E19StarPairAvailabilityFast
end
section
/- Check availability by comparing two packed masks of point pairs. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityMask

private def requireAt (f g : Nat) (R : Nat × Nat) (state i : Nat) : Nat :=
  let j := partner f g R.2 i
  if R.1.testBit i && !(j == i) then add state i (1 <<< j) else state

private def required (f g : Nat) (R : Nat × Nat) : Nat :=
  (List.range 13).foldl (requireAt f g R) 0

private theorem retains (f g : Nat) (R : Nat × Nat) (xs : List Nat) (s n : Nat)
    (hs : s.testBit n = true) :
    (xs.foldl (requireAt f g R) s).testBit n = true := by
  induction xs generalizing s with
  | nil => exact hs
  | cons i xs ih =>
    apply ih
    unfold requireAt
    dsimp only
    split
    · simp [add,hs]
    · exact hs

private theorem sets (f g : Nat) (R : Nat × Nat) (xs : List Nat) (s i : Nat)
    (hi : i ∈ xs) (hb : R.1.testBit i = true) (hne : partner f g R.2 i ≠ i) :
    (xs.foldl (requireAt f g R) s).testBit (13*i + partner f g R.2 i) = true := by
  induction xs generalizing s with
  | nil => simp at hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [List.foldl_cons]
      apply retains
      have hle : 13*i ≤ 13*i + partner f g R.2 i := Nat.le_add_right _ _
      have hpart : (partner f g R.2 i == i) = false := beq_eq_false_iff_ne.mpr hne
      simp [requireAt,hb,hpart,add,Nat.testBit_shiftLeft,hle]
    · exact ih _ hi

private theorem slot_bit (M i j : Nat) (hj : j < 13) :
    (slot M i).testBit j = M.testBit (13*i+j) := by
  have hb : (2^13-1 : Nat).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,hb,Bool.and_true]

private def requiredAll (f g : Nat) (rs : List (Nat × Nat)) : Nat :=
  rs.foldl (fun s r => s ||| required f g r) 0

private theorem or_fold_bit (xs : List (Nat × Nat)) (f g s n : Nat)
    (h : s.testBit n = true ∨ ∃ r ∈ xs, (required f g r).testBit n = true) :
    (xs.foldl (fun t r => t ||| required f g r) s).testBit n = true := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons r xs ih =>
    apply ih
    rcases h with hs | ⟨r',hr',hn⟩
    · exact Or.inl (by simp [hs])
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact Or.inl (by simp [hn])
      · exact Or.inr ⟨r',hr',hn⟩

private def packedCheck (L : List Nat) (f g c : Nat) : Bool :=
  let rs := rows L c
  decide (rs.Pairwise agree) && rs.all (fun R => Nat.blt R.2 13) &&
    useMatrix (requiredAll f g rs) (fun need => (need &&& matrix L) == need)

private theorem partner_lt (f g c i : Nat) (hf : permOK f g = true) : partner f g c i < 13 := by
  let j := (c+13-digit f i)%13
  have hj : j ∈ List.range 13 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hf j hj
  exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem packed_sound (L : List Nat) (f g c : Nat) (hf : permOK f g = true)
    (h : packedCheck L f g c = true) : check L f g c = true := by
  rw [check_eq _ _ _ _ hf, checkRows]
  have useMatrix_eq (n : Nat) (f : Nat → Bool) : useMatrix n f = f n := by
    cases n <;> rfl
  unfold packedCheck at h
  simp only [useMatrix_eq] at h ⊢
  obtain ⟨hrows,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hcolors⟩ := Bool.and_eq_true_iff.mp hrows
  have hcontain := beq_iff_eq.mp hmask
  refine Bool.and_eq_true_iff.mpr ⟨hp, List.all_eq_true.mpr ?_⟩
  intro R hR
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hcolors R hR, List.all_eq_true.mpr ?_⟩
  intro i _
  let j := partner f g R.2 i
  by_cases hnot : R.1.testBit i = true
  · by_cases he : j = i
    · simp [hnot,show partner f g R.2 i = i from he]
    · have req := sets f g R (List.range 13) 0 i ‹i ∈ List.range 13› hnot he
      have hall := or_fold_bit (rows L c) f g 0 (13*i+j) (Or.inr ⟨R,hR,req⟩)
      have hb := congrArg (fun m : Nat => m.testBit (13*i+j)) hcontain
      change ((requiredAll f g (rows L c)) &&& matrix L).testBit (13*i+j) =
        (requiredAll f g (rows L c)).testBit (13*i+j) at hb
      simp only [Nat.testBit_land,show (requiredAll f g (rows L c)).testBit (13*i+j) = true from hall,
        Bool.true_and] at hb
      have hx := (slot_bit (matrix L) i j (partner_lt f g R.2 i hf)).trans hb
      simp [hnot, show (slot (matrix L) i).testBit (partner f g R.2 i) = true from hx]
  · simp [hnot]

end E19StarPairAvailabilityMask
end
section
/- Use one bit-mask comparison per layout for large-block color availability. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarPairAvailabilityTable

private def rowMask (b : Nat) : Nat :=
  (List.range 13).foldl (fun s i => if b.testBit i then add s i 8191 else s) 0

private def partnerMask (f g c : Nat) : Nat :=
  (List.range 13).foldl (fun s i =>
    let j := partner f g c i
    if j == i then s else add s i (1 <<< j)) 0

private theorem slot_bit (M i j : Nat) (hj : j < 13) :
    (slot M i).testBit j = M.testBit (13*i+j) := by
  simp only [slot, Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true]

private theorem rowMask_bit (b i j : Nat) (hi : i < 13) (hj : j < 13)
    (hb : b.testBit i = true) : (rowMask b).testBit (13*i+j) = true := by
  have fold_bit (xs : List Nat) (state : Nat)
      (h : (slot state i).testBit j = true ∨ i ∈ xs) :
      (slot (xs.foldl (fun s k => if b.testBit k then add s k 8191 else s) state) i).testBit j = true := by
    induction xs generalizing state with
    | nil => simpa using h
    | cons k xs ih =>
      apply ih
      by_cases he : k = i
      · subst k
        have hlim : (8191 : Nat) < 2^13 := by decide
        have hbit : (8191 : Nat).testBit j = true := by
          change (2^13-1 : Nat).testBit j = true
          simp only [Nat.testBit_two_pow_sub_one, decide_eq_true hj]
        exact Or.inl (by simp [hb,slot_add _ _ _ _ hlim,hbit])
      · simp only [List.mem_cons,Ne.symm he,false_or] at h
        rcases h with h | h
        · have hlim : (8191 : Nat) < 2^13 := by decide
          exact Or.inl (by by_cases bk : b.testBit k <;> simp [bk,slot_add _ _ _ _ hlim,he,h])
        · exact Or.inr h
  rw [← slot_bit _ _ _ hj]
  exact fold_bit _ _ (Or.inr (List.mem_range.mpr hi))

private theorem partnerMask_bit (f g c i j : Nat) (hi : i < 13) (hj : j < 13)
    (he : j = partner f g c i) (hne : j ≠ i) :
    (partnerMask f g c).testBit (13*i+j) = true := by
  have fold_bit (xs : List Nat) (s : Nat)
      (h : s.testBit (13*i+j) = true ∨ i ∈ xs) :
      (xs.foldl (fun s k => let p := partner f g c k
        if p == k then s else add s k (1 <<< p)) s).testBit (13*i+j) = true := by
    induction xs generalizing s with
    | nil => simpa using h
    | cons k xs ih =>
      simp only [List.foldl_cons]
      apply ih
      by_cases hk : k = i
      · subst k
        have hle : 13*i ≤ 13*i+j := Nat.le_add_right _ _
        exact Or.inl (by simp [← he,hne,add,Nat.testBit_shiftLeft,hle])
      · simp only [List.mem_cons,Ne.symm hk,false_or] at h
        rcases h with h | h
        · exact Or.inl (by split <;> simp [add,h])
        · exact Or.inr h
  exact fold_bit _ _ (Or.inr (List.mem_range.mpr hi))

private def required (R P : Nat → Nat) (rs : List (Nat × Nat)) : Nat :=
  rs.foldl (fun s (b,c) => s ||| (R b &&& P c)) 0

private theorem or_fold_bit (xs : List (Nat × Nat)) (M P : Nat → Nat) (s n : Nat)
    (h : s.testBit n = true ∨ ∃ R ∈ xs, (M R.1 &&& P R.2).testBit n = true) :
    (xs.foldl (fun t (b,c) => t ||| (M b &&& P c)) s).testBit n = true := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons R xs ih =>
    cases R with
    | mk b c =>
      apply ih
      rcases h with hs | ⟨R',hr',hn⟩
      · exact Or.inl (by simp [hs])
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact Or.inl (by simp [Nat.testBit_or,hn])
        · exact Or.inr ⟨R',hr',hn⟩

private def verify (M P : Nat → Nat) (L : List Nat) (c : Nat) : Bool :=
  let rs := rows L c
  decide (rs.Pairwise agree) && rs.all (fun R => Nat.blt R.2 13) &&
    useMatrix (required M P rs) (fun need => (need &&& matrix L) == need)

private theorem partner_lt (f g c i : Nat) (hf : permOK f g = true) : partner f g c i < 13 := by
  let j := (c+13-digit f i)%13
  have hj : j ∈ List.range 13 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hf j hj
  exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem sound (M P : Nat → Nat) (L : List Nat) (f g c : Nat) (hf : permOK f g = true)
    (hM : ∀ b, M b = rowMask b)
    (hP : ∀ i < 13, P i = partnerMask f g i)
    (h : verify M P L c = true) : check L f g c = true := by
  rw [check_eq _ _ _ _ hf,checkRows]
  have useMatrix_eq (n : Nat) (f : Nat → Bool) : useMatrix n f = f n := by
    cases n <;> rfl
  unfold verify at h
  simp only [useMatrix_eq] at h ⊢
  obtain ⟨hrows,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hcolors⟩ := Bool.and_eq_true_iff.mp hrows
  have hcontain := beq_iff_eq.mp hmask
  refine Bool.and_eq_true_iff.mpr ⟨hp,List.all_eq_true.mpr ?_⟩
  intro R hR
  have hbound := List.all_eq_true.mp hcolors R hR
  refine Bool.and_eq_true_iff.mpr ⟨hbound,List.all_eq_true.mpr ?_⟩
  intro i hi
  let j := partner f g R.2 i
  by_cases hbit : R.1.testBit i = true
  · by_cases he : j = i
    · simp [hbit,show partner f g R.2 i = i from he]
    · have hi' := List.mem_range.mp hi
      have hj := partner_lt f g R.2 i hf
      have hr := rowMask_bit R.1 i j hi' hj hbit
      have hx := partnerMask_bit f g R.2 i j hi' hj rfl he
      have hterms : (M R.1 &&& P R.2).testBit (13*i+j) = true := by
        rw [hM, hP _ (Nat.blt_eq.mp hbound),Nat.testBit_land,hr,hx]
        rfl
      have hn := or_fold_bit (rows L c) M P 0 (13*i+j) (Or.inr ⟨R,hR,hterms⟩)
      have hsubset := congrArg (fun m : Nat => m.testBit (13*i+j)) hcontain
      simp only [Nat.testBit_land,
        show (required M P (rows L c)).testBit (13*i+j) = true from hn,Bool.true_and] at hsubset
      have hs := (slot_bit (matrix L) i j hj).trans hsubset
      simp [hbit,show (slot (matrix L) i).testBit (partner f g R.2 i) = true from hs]
  · simp [hbit]

end E19StarPairAvailabilityTable
end
section
/- Check the available point relabelings for larger star layouts. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast

namespace E19StarPointMaps128

private def maps : List (Nat × Nat) := [
  (0xcba9876543210, 0xcba9876543210),
  (0x6108bc4a57932, 0x785293c4610ba),
  (0x4850276c9b3a1, 0x5314b76ac2809),
  (0x58047ba6c1932, 0x4762b85c9103a),
  (0x8b43c75012a69, 0x8b20c716a9345),
  (0x5a3091c76b842, 0x63b8254c1a079),
  (0x90845c1a23b67, 0x725ca0189346b),
  (0x2a798036c4b51, 0x42b98a5136c07),
  (0x5316a8920b4c7, 0x1386709c2b5a4),
  (0x52a08194736cb, 0x10a6842c53b79),
  (0x1842306957cab, 0x2015b364a89c7),
  (0x1620b3c497a58, 0x682403b157ac9),
  (0x3175c2a98640b, 0x80654a392c7b1),
  (0x472b5ac360189, 0x69701b48c5a23),
  (0xa6432810795cb, 0x10c374b2a9865),
  (0x7640cb1325a89, 0x87201cb3a5469),
  (0x516c04a7293b8, 0x916305ac724b8),
  (0xcb89027a36451, 0xcb59a63124708),
  (0x910c7b2a48536, 0x975c3802416ba),
  (0x23ac98b506417, 0x96a870352bc14),
  (0x75041362ba89c, 0x4312c6b9758a),
  (0x31a684cb90527, 0x65a480927c1b3),
  (0x3847650b1ac29, 0x2530b987ac146),
  (0x1460c8392ab75, 0x823571a0b64c9),
  (0x4709ca5863b21, 0x82795b46c310a),
  (0x5a09c7312b684, 0x83b9172c0645a),
  (0xb2a3705146c98, 0x2ca1083649b57),
  (0x8407163a2c59b, 0x3051c972b648a),
  (0x1c5746a89230b, 0xb064597a823c1),
  (0x196820a54b7c3, 0x136b92a5408c7),
  (0xc43a5b6028791, 0xc7913268ba405),
  (0xc0b26845a1397, 0xca4170856293b),
  (0x1950a68c3427b, 0x508b617a342c9),
  (0x293c08ab45617, 0x956b70234ac18),
  (0x9340cba786125, 0x876c4530ab129),
  (0x9b04512876c3a, 0x2b0c54389167a),
  (0x21054abc87639, 0x5670432981cba),
  (0x4720a96b1c853, 0x35872b61c0a49),
  (0x2cb35064a8791, 0xba41326859c07),
  (0x5ac41726809b3, 0xa1b2475c90683),
  (0x735a4bc960821, 0x67952c4a8b103),
  (0xc1795384a602b, 0xc0496a38571b2),
  (0x35b8409a7621c, 0xa56943b8c217),
  (0x73c024b1956a8, 0xa6140c237b859),
  (0x13048a9b5c672, 0x357681249b0ca),
  (0x13598726ac04b, 0x3049875a1b6c2),
  (0xcb138a2570496, 0xcb718405296a3),
  (0x50bc4a7163289, 0x9a70164c8325b),
  (0xbc8a759341260, 0xbc96a81745230),
  (0x59b436c802a71, 0x6a2b517c98304),
  (0x42b7036518c9a, 0x2a013965c7b48),
  (0xb318c64702a95, 0x8c2195706b3a4),
  (0xa59c127038b46, 0x92ca360b14785),
  (0x6374029a581bc, 0x1563ac49b728),
  (0x3289b715a06c4, 0x1849a7250cb63),
  (0x73419c685ba20, 0x73285c64ab190),
  (0x852903a6c41b7, 0x4169c05b37a28),
  (0x1a58c9236b704, 0x83b7924a056c1),
  (0x1064b9735c82a, 0x380726a4951cb),
  (0x14ba638209c57, 0x2a936081b75c4),
  (0x489ca37b60251, 0x958ab641c7203),
  (0x1c69b8527430a, 0xb80974a6325c1),
  (0x7468cb03a1259, 0x87409ca1b5236),
  (0x49850b1ac7263, 0x475ba319c0268),
  (0x837106cb9245a, 0x6504ca712b398),
  (0x4205a7391cb68, 0x32850719c6b4a),
  (0x769854a1b32c, 0x3598ba76214c),
  (0x1b97c42856a30, 0x8b2a5934716c0),
  (0x8c512b496a073, 0xb735c14a60892),
  (0x91548273ab6c0, 0x134c862a957b0),
  (0x5a34c7196b28, 0x72a4063b8915c),
  (0xb945238ac0716, 0x4c5b6209a7813),
  (0x863470b159ac2, 0x1623c8b49a057),
  (0xa4c65b7830291, 0xa7c15698b4203),
  (0x5b6381c04a297, 0x6b3180ac49275),
  (0x471b58c2630a9, 0x69107b48c35a2),
  (0x168b754c39a02, 0x5923a8b7640c1),
  (0x65493702b8a1c, 0x42937cba8516),
  (0x214b5793a86c0, 0x19463728a5cb0),
  (0x62893b7a4c105, 0x3759a6c048b21),
  (0x9a85cb0736142, 0x87bca53914026),
  (0x35ca04928761b, 0xa096432b7c518),
  (0x82c05a19436b7, 0xa175c02843b69),
  (0x6b7391c0a5482, 0x6b481ac329075),
  (0xab90c76183425, 0x8bca476023159),
  (0x5824160bca793, 0x4531b27c90a86),
  (0x7a5014c3b9286, 0x64b31c0a75289),
  (0x7549b18a30c26, 0x28596c0ba4173),
  (0x60ba9843c5712, 0x4a9872c36501b),
  (0x2819c5763a4b, 0x7028a54613b9c),
  (0x25b91a604387c, 0xa79216b43c85),
  (0xb61243a70c598, 0x3c6105b2879a4),
  (0x4c87519036a2b, 0xb026a938c4175),
  (0xb74835106c2a9, 0x3c109b47a8265),
  (0x6c72043ba5891, 0xb5412ac376908),
  (0x518c3204a697b, 0x9042a13c587b6),
  (0x241b37ac05968, 0x59620713b8ca4),
  (0xa91b6c0853724, 0x79cb5284031a6),
  (0x90258a74b136c, 0x47c861952a3b),
  (0xa125b7c86439, 0x57b04638219ac),
  (0xb691a45c37028, 0x5c8a03b674192),
  (0x452c7086a39b1, 0x9142685bc3a07),
  (0x7b5492c630a18, 0x6b280c5a94713),
  (0xb947350ca8126, 0x5c4b3907a8126),
  (0xc145a726098b3, 0xc1832759a06b4),
  (0xac0632815b749, 0xb3c062941875a),
  (0xc96ba81537420, 0xc98b73a524160),
  (0x63a804571c9b2, 0x31a295c67b048),
  (0xc5a31470896b2, 0xc1a3462b79085),
  (0x1a936742b5c80, 0x24ba1783695c0),
  (0x1c645b827903a, 0xb70364a8915c2),
  (0x872c43b51690a, 0x9602cb3587a41),
  (0x69bc3850a7241, 0x9a4b73c618205),
  (0x2a48365c7109b, 0x50b19476a8c32),
  (0x932b156a874c0, 0x195c43672ba80),
  (0x5a69c27018b34, 0x82b936ac01745),
  (0x541872ac69b30, 0x5263984cb17a0),
  (0x9608ac275b431, 0x738c95b42160a),
  (0x7b096c45321a8, 0x7b190c856432a),
  (0x46810a9c57b32, 0x5276a3b4c1098),
  (0xc039b471652a8, 0xc81906437a25b),
  (0xa63b59c81472, 0x58b641a72903c),
  (0xb5416830a9c27, 0x2c43708ba6195),
  (0x6b81572340ca9, 0x2b10a7c845693),
  (0x5128c90637ba4, 0x8217935c04ab6),
  (0x6891b2ca45703, 0x685ab2c340791),
  (0x2153c69a7408b, 0x8056147a39cb2),
  (0x7c9a146b28530, 0xb59a3c6271480)]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
theorem maps_ok : ∀ i : Fin 128, permOK maps[i.val]!.1 maps[i.val]!.2 = true := by decide +kernel

private def accept (L : List Nat) (id : Nat) : Bool :=
  let (f,g) := maps[id%128]!
  checkRows L f g (id/128)

theorem good (L : List Nat) (id : Nat) (h : accept L id = true) :
    ∃ f g c, check L f g c = true := by
  let i := id % 128
  let fg := maps[i]!
  refine ⟨fg.1,fg.2,id/128,?_⟩
  rw [check_eq _ _ _ _ (maps_ok ⟨i,Nat.mod_lt _ (by decide)⟩)]
  exact h

end E19StarPointMaps128
end
section
/- Use certified lookup tables for the pair masks shared across layouts. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityTable
open E19StarPackedColorCheck (add)

/- Certify the two smaller tables used to expand a point support into rows. -/

open E19StarPairAvailabilityTable (rowMask)
open E19StarPackedColorCheck (slot add slot_add)

namespace E19StarRowCache

private def rowLow : Lean.RArray Nat :=
  (.branch 64 (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x0) (.leaf 0x1fff)) (.branch 3 (.leaf 0x3ffe000) (.leaf 0x3ffffff))) (.branch 6 (.branch 5 (.leaf 0x7ffc000000) (.leaf 0x7ffc001fff)) (.branch 7 (.leaf 0x7fffffe000) (.leaf 0x7fffffffff)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0xfff8000000000) (.leaf 0xfff8000001fff)) (.branch 11 (.leaf 0xfff8003ffe000) (.leaf 0xfff8003ffffff))) (.branch 14 (.branch 13 (.leaf 0xffffffc000000) (.leaf 0xffffffc001fff)) (.branch 15 (.leaf 0xfffffffffe000) (.leaf 0xfffffffffffff))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 0x1fff0000000000000) (.leaf 0x1fff0000000001fff)) (.branch 19 (.leaf 0x1fff0000003ffe000) (.leaf 0x1fff0000003ffffff))) (.branch 22 (.branch 21 (.leaf 0x1fff0007ffc000000) (.leaf 0x1fff0007ffc001fff)) (.branch 23 (.leaf 0x1fff0007fffffe000) (.leaf 0x1fff0007fffffffff)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 0x1ffffff8000000000) (.leaf 0x1ffffff8000001fff)) (.branch 27 (.leaf 0x1ffffff8003ffe000) (.leaf 0x1ffffff8003ffffff))) (.branch 30 (.branch 29 (.leaf 0x1fffffffffc000000) (.leaf 0x1fffffffffc001fff)) (.branch 31 (.leaf 0x1ffffffffffffe000) (.leaf 0x1ffffffffffffffff)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 0x3ffe0000000000000000) (.leaf 0x3ffe0000000000001fff)) (.branch 35 (.leaf 0x3ffe0000000003ffe000) (.leaf 0x3ffe0000000003ffffff))) (.branch 38 (.branch 37 (.leaf 0x3ffe0000007ffc000000) (.leaf 0x3ffe0000007ffc001fff)) (.branch 39 (.leaf 0x3ffe0000007fffffe000) (.leaf 0x3ffe0000007fffffffff)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 0x3ffe000fff8000000000) (.leaf 0x3ffe000fff8000001fff)) (.branch 43 (.leaf 0x3ffe000fff8003ffe000) (.leaf 0x3ffe000fff8003ffffff))) (.branch 46 (.branch 45 (.leaf 0x3ffe000ffffffc000000) (.leaf 0x3ffe000ffffffc001fff)) (.branch 47 (.leaf 0x3ffe000fffffffffe000) (.leaf 0x3ffe000fffffffffffff))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 0x3ffffff0000000000000) (.leaf 0x3ffffff0000000001fff)) (.branch 51 (.leaf 0x3ffffff0000003ffe000) (.leaf 0x3ffffff0000003ffffff))) (.branch 54 (.branch 53 (.leaf 0x3ffffff0007ffc000000) (.leaf 0x3ffffff0007ffc001fff)) (.branch 55 (.leaf 0x3ffffff0007fffffe000) (.leaf 0x3ffffff0007fffffffff)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 0x3fffffffff8000000000) (.leaf 0x3fffffffff8000001fff)) (.branch 59 (.leaf 0x3fffffffff8003ffe000) (.leaf 0x3fffffffff8003ffffff))) (.branch 62 (.branch 61 (.leaf 0x3ffffffffffffc000000) (.leaf 0x3ffffffffffffc001fff)) (.branch 63 (.leaf 0x3fffffffffffffffe000) (.leaf 0x3fffffffffffffffffff))))))) (.branch 96 (.branch 80 (.branch 72 (.branch 68 (.branch 66 (.branch 65 (.leaf 0x7ffc0000000000000000000) (.leaf 0x7ffc0000000000000001fff)) (.branch 67 (.leaf 0x7ffc0000000000003ffe000) (.leaf 0x7ffc0000000000003ffffff))) (.branch 70 (.branch 69 (.leaf 0x7ffc0000000007ffc000000) (.leaf 0x7ffc0000000007ffc001fff)) (.branch 71 (.leaf 0x7ffc0000000007fffffe000) (.leaf 0x7ffc0000000007fffffffff)))) (.branch 76 (.branch 74 (.branch 73 (.leaf 0x7ffc000000fff8000000000) (.leaf 0x7ffc000000fff8000001fff)) (.branch 75 (.leaf 0x7ffc000000fff8003ffe000) (.leaf 0x7ffc000000fff8003ffffff))) (.branch 78 (.branch 77 (.leaf 0x7ffc000000ffffffc000000) (.leaf 0x7ffc000000ffffffc001fff)) (.branch 79 (.leaf 0x7ffc000000fffffffffe000) (.leaf 0x7ffc000000fffffffffffff))))) (.branch 88 (.branch 84 (.branch 82 (.branch 81 (.leaf 0x7ffc001fff0000000000000) (.leaf 0x7ffc001fff0000000001fff)) (.branch 83 (.leaf 0x7ffc001fff0000003ffe000) (.leaf 0x7ffc001fff0000003ffffff))) (.branch 86 (.branch 85 (.leaf 0x7ffc001fff0007ffc000000) (.leaf 0x7ffc001fff0007ffc001fff)) (.branch 87 (.leaf 0x7ffc001fff0007fffffe000) (.leaf 0x7ffc001fff0007fffffffff)))) (.branch 92 (.branch 90 (.branch 89 (.leaf 0x7ffc001ffffff8000000000) (.leaf 0x7ffc001ffffff8000001fff)) (.branch 91 (.leaf 0x7ffc001ffffff8003ffe000) (.leaf 0x7ffc001ffffff8003ffffff))) (.branch 94 (.branch 93 (.leaf 0x7ffc001fffffffffc000000) (.leaf 0x7ffc001fffffffffc001fff)) (.branch 95 (.leaf 0x7ffc001ffffffffffffe000) (.leaf 0x7ffc001ffffffffffffffff)))))) (.branch 112 (.branch 104 (.branch 100 (.branch 98 (.branch 97 (.leaf 0x7fffffe0000000000000000) (.leaf 0x7fffffe0000000000001fff)) (.branch 99 (.leaf 0x7fffffe0000000003ffe000) (.leaf 0x7fffffe0000000003ffffff))) (.branch 102 (.branch 101 (.leaf 0x7fffffe0000007ffc000000) (.leaf 0x7fffffe0000007ffc001fff)) (.branch 103 (.leaf 0x7fffffe0000007fffffe000) (.leaf 0x7fffffe0000007fffffffff)))) (.branch 108 (.branch 106 (.branch 105 (.leaf 0x7fffffe000fff8000000000) (.leaf 0x7fffffe000fff8000001fff)) (.branch 107 (.leaf 0x7fffffe000fff8003ffe000) (.leaf 0x7fffffe000fff8003ffffff))) (.branch 110 (.branch 109 (.leaf 0x7fffffe000ffffffc000000) (.leaf 0x7fffffe000ffffffc001fff)) (.branch 111 (.leaf 0x7fffffe000fffffffffe000) (.leaf 0x7fffffe000fffffffffffff))))) (.branch 120 (.branch 116 (.branch 114 (.branch 113 (.leaf 0x7fffffffff0000000000000) (.leaf 0x7fffffffff0000000001fff)) (.branch 115 (.leaf 0x7fffffffff0000003ffe000) (.leaf 0x7fffffffff0000003ffffff))) (.branch 118 (.branch 117 (.leaf 0x7fffffffff0007ffc000000) (.leaf 0x7fffffffff0007ffc001fff)) (.branch 119 (.leaf 0x7fffffffff0007fffffe000) (.leaf 0x7fffffffff0007fffffffff)))) (.branch 124 (.branch 122 (.branch 121 (.leaf 0x7ffffffffffff8000000000) (.leaf 0x7ffffffffffff8000001fff)) (.branch 123 (.leaf 0x7ffffffffffff8003ffe000) (.leaf 0x7ffffffffffff8003ffffff))) (.branch 126 (.branch 125 (.leaf 0x7fffffffffffffffc000000) (.leaf 0x7fffffffffffffffc001fff)) (.branch 127 (.leaf 0x7ffffffffffffffffffe000) (.leaf 0x7ffffffffffffffffffffff))))))))

private def rowHigh : Lean.RArray Nat :=
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x0) (.leaf 0xfff80000000000000000000000)) (.branch 3 (.leaf 0x1fff00000000000000000000000000) (.leaf 0x1ffffff80000000000000000000000))) (.branch 6 (.branch 5 (.leaf 0x3ffe00000000000000000000000000000) (.leaf 0x3ffe000fff80000000000000000000000)) (.branch 7 (.leaf 0x3ffffff00000000000000000000000000) (.leaf 0x3fffffffff80000000000000000000000)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0x7ffc00000000000000000000000000000000) (.leaf 0x7ffc000000fff80000000000000000000000)) (.branch 11 (.leaf 0x7ffc001fff00000000000000000000000000) (.leaf 0x7ffc001ffffff80000000000000000000000))) (.branch 14 (.branch 13 (.leaf 0x7fffffe00000000000000000000000000000) (.leaf 0x7fffffe000fff80000000000000000000000)) (.branch 15 (.leaf 0x7fffffffff00000000000000000000000000) (.leaf 0x7ffffffffffff80000000000000000000000))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf 0xfff800000000000000000000000000000000000) (.leaf 0xfff8000000000fff80000000000000000000000)) (.branch 19 (.leaf 0xfff8000001fff00000000000000000000000000) (.leaf 0xfff8000001ffffff80000000000000000000000))) (.branch 22 (.branch 21 (.leaf 0xfff8003ffe00000000000000000000000000000) (.leaf 0xfff8003ffe000fff80000000000000000000000)) (.branch 23 (.leaf 0xfff8003ffffff00000000000000000000000000) (.leaf 0xfff8003fffffffff80000000000000000000000)))) (.branch 28 (.branch 26 (.branch 25 (.leaf 0xffffffc00000000000000000000000000000000) (.leaf 0xffffffc000000fff80000000000000000000000)) (.branch 27 (.leaf 0xffffffc001fff00000000000000000000000000) (.leaf 0xffffffc001ffffff80000000000000000000000))) (.branch 30 (.branch 29 (.leaf 0xfffffffffe00000000000000000000000000000) (.leaf 0xfffffffffe000fff80000000000000000000000)) (.branch 31 (.leaf 0xfffffffffffff00000000000000000000000000) (.leaf 0xffffffffffffffff80000000000000000000000)))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf 0x1fff000000000000000000000000000000000000000) (.leaf 0x1fff0000000000000fff80000000000000000000000)) (.branch 35 (.leaf 0x1fff0000000001fff00000000000000000000000000) (.leaf 0x1fff0000000001ffffff80000000000000000000000))) (.branch 38 (.branch 37 (.leaf 0x1fff0000003ffe00000000000000000000000000000) (.leaf 0x1fff0000003ffe000fff80000000000000000000000)) (.branch 39 (.leaf 0x1fff0000003ffffff00000000000000000000000000) (.leaf 0x1fff0000003fffffffff80000000000000000000000)))) (.branch 44 (.branch 42 (.branch 41 (.leaf 0x1fff0007ffc00000000000000000000000000000000) (.leaf 0x1fff0007ffc000000fff80000000000000000000000)) (.branch 43 (.leaf 0x1fff0007ffc001fff00000000000000000000000000) (.leaf 0x1fff0007ffc001ffffff80000000000000000000000))) (.branch 46 (.branch 45 (.leaf 0x1fff0007fffffe00000000000000000000000000000) (.leaf 0x1fff0007fffffe000fff80000000000000000000000)) (.branch 47 (.leaf 0x1fff0007fffffffff00000000000000000000000000) (.leaf 0x1fff0007ffffffffffff80000000000000000000000))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf 0x1ffffff800000000000000000000000000000000000) (.leaf 0x1ffffff8000000000fff80000000000000000000000)) (.branch 51 (.leaf 0x1ffffff8000001fff00000000000000000000000000) (.leaf 0x1ffffff8000001ffffff80000000000000000000000))) (.branch 54 (.branch 53 (.leaf 0x1ffffff8003ffe00000000000000000000000000000) (.leaf 0x1ffffff8003ffe000fff80000000000000000000000)) (.branch 55 (.leaf 0x1ffffff8003ffffff00000000000000000000000000) (.leaf 0x1ffffff8003fffffffff80000000000000000000000)))) (.branch 60 (.branch 58 (.branch 57 (.leaf 0x1fffffffffc00000000000000000000000000000000) (.leaf 0x1fffffffffc000000fff80000000000000000000000)) (.branch 59 (.leaf 0x1fffffffffc001fff00000000000000000000000000) (.leaf 0x1fffffffffc001ffffff80000000000000000000000))) (.branch 62 (.branch 61 (.leaf 0x1ffffffffffffe00000000000000000000000000000) (.leaf 0x1ffffffffffffe000fff80000000000000000000000)) (.branch 63 (.leaf 0x1ffffffffffffffff00000000000000000000000000) (.leaf 0x1fffffffffffffffffff80000000000000000000000)))))))


private def get (m : Nat) : Nat := rowLow.get (m%128) ||| rowHigh.get ((m/128)%64)

set_option maxHeartbeats 2000000 in
private theorem low_correct : ∀ i : Fin 128, rowLow.get i.val = rowMask i.val := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem high_correct : ∀ i : Fin 64, rowHigh.get i.val = rowMask (i.val <<< 7) := by decide +kernel

private theorem row_slot (b i : Nat) :
    slot (rowMask b) i = if i < 13 ∧ b.testBit i = true then 8191 else 0 := by
  have fold (is : List Nat) (s : Nat) :
      slot (is.foldl (fun s j => if b.testBit j then add s j 8191 else s) s) i =
        if i ∈ is ∧ b.testBit i = true then 8191 ||| slot s i else slot s i := by
    induction is generalizing s with
    | nil => simp
    | cons j is ih =>
      change slot (List.foldl _ (if b.testBit j then add s j 8191 else s) is) i = _
      rw [ih]
      rcases eq_or_ne j i with rfl | he
      · by_cases hm : j ∈ is <;> cases hb : b.testBit j <;>
          simp [hm,hb,slot_add _ _ _ _ (by decide : (8191 : Nat) < 2^13)]
      · cases hb : b.testBit j <;>
          simp [hb,he,Ne.symm he,slot_add _ _ _ _ (by decide : (8191 : Nat) < 2^13)]
  rw [rowMask,fold]
  simp [List.mem_range,slot]

private theorem split_bits (m i : Nat) (hi : i < 13) :
    ((m%128).testBit i || (((m/128)%64) <<< 7).testBit i) = m.testBit i := by
  have hlo : (m%128).testBit i = (decide (i < 7) && m.testBit i) := by
    change (m % 2^7).testBit i = _
    rw [Nat.testBit_mod_two_pow]
  rw [hlo,Nat.testBit_shiftLeft]
  by_cases h : i < 7
  · simp [h, Nat.not_le_of_lt h]
  · have h7 : 7 ≤ i := by omega
    have hj : i - 7 < 6 := by omega
    have he : (m/128%64).testBit (i-7) = m.testBit i := by
      change ((m / 2^7) % 2^6).testBit (i-7) = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow]
      rw [show i-7+7 = i by omega]
    simp [h,h7,he]

theorem correct (m : Nat) : get m = rowMask m := by
  have hslot (i : Nat) : slot (get m) i = slot (rowMask m) i := by
    unfold get
    rw [(low_correct ⟨m%128,Nat.mod_lt _ (by decide)⟩),
      (high_correct ⟨m/128%64,Nat.mod_lt _ (by decide)⟩)]
    have ho (a b : Nat) : slot (a ||| b) i = slot a i ||| slot b i := by
      rw [slot,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]
      rfl
    rw [ho,row_slot,row_slot,row_slot]
    by_cases hi : i < 13
    · have hs := split_bits m i hi
      rw [← hs]
      simp only [Fin.val_mk,hi,true_and]
      cases (m%128).testBit i <;> cases (((m/128)%64) <<< 7).testBit i <;> decide
    · simp [hi]
  apply Nat.eq_of_testBit_eq
  intro k
  have he : 13*(k/13) + k%13 = k := by omega
  have hk : k%13 < 13 := Nat.mod_lt _ (by decide)
  simpa only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hk,Bool.and_true,he] using
      congrArg (fun n : Nat => n.testBit (k%13)) (hslot (k/13))

end E19StarRowCache

namespace E19StarPairMaskCache

private def partners : Lean.RArray Nat :=
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0x1001001001001001000001001001001001001000000000400400400400400400400400400400400400200200000100100100100100000100100100100100080000080000040040040040040040040040040040020020020020000010010010010000010010010010008008000008008000004004004004004004004004002002002002002002000001001001000001001001000800800800000800800800000400400400400400400200200200200200200200200000100100000100100080080080080000080080080080000040040040040020020020020020020020020020020000010000010008008008008008000008008008008008000004004002002002002002002002002002002002002000000) (.leaf 0x80020008080020008000020080080008008020008008020000220000000108008000100002200002010000802000082002010002000000004800004080000420000220000000200080200080001200400001000100408008000200020000200002400020002100040040000100800020800004000000900020004000810000210000800800010001002200010002000001001000400080080011000400080080010000000040041000010100009000008100001008001008010000000100004004000008010010100008000100104004000010000001004010000410000800804010000401000400400400400000400101001000080000080400100008040000002000140000100042008000100040100)) (.branch 3 (.leaf 0x800800020004000220000004000040008040200008040001008000800840008000000800801000001001010020000000120000090000040004040080100004080000180000401001000020008400000020008100000010000110000400008400020020001100001008000200802000802000800002800004004200000002004000100010204000040200040000900000000810000020021001000008008010010000008008020020002000080082000000001002080080002000041000040100000010004000804000500004010004000400800020100002080080100001000201020000202000000004040008000404000040004008000040044000400010200200000000802002000030000800008008020) (.leaf 0x100100004100100000400040004000400008008040010000810010010010000110000000100002800002000000204001000080204001000200008008080200040000800240000020000080008080800200008020000220020000000080200200002004080004200002000080402000022000010000008400008010020080000201000200008041000004200040200004000008008000408000020100100400004004020000000040040100020800800040010040010100000120000100000400000004010002400004004010000042004000040100200001040200040100000200080000200081000008020004010000000210020000024008000200020800800000000802000080082000080080800080080))) (.branch 6 (.branch 5 (.leaf 0x400008400000202002002002008000020020000200100008010100000010000048000020004020040004002020000204020004000000020006000020200004002000002000080080082000006000080080080004002000200000800010080802000080001200001010008000044004008000080010080001010000001040020020000080000200200010001010080000101000100080800080020004800010010080020080004000000010010080020040002040080020000002010010000000100200020200000500020000400400040040400200800800080080200000400400000400400008008004200002200001000000080400401002004000080040004000400801000140000001004000800100400) (.leaf 0x200008400080400004080200000004000080088000080200008008000a000000002800080080002008000004000204000200200008200000808000100800100040400080400400004400000480000004040000404000044000008040010040010000140008000000100008000004020004004000820004004000804008000200200000008200200002002008000080080008008400004000c00000000200800200800204000200800040010020000400420040010000080080400400000004004040040001000040041004004000000040040200200004000080400004000020400004020004080020000200402020002000008000008400008200008000420020000000020200200020020000c000200008)) (.branch 7 (.leaf 0x8040080080000140000100200208000100000100008001001000100100000400408001001000100100010004001000100000090004001000002080100002100100002004004000202000200002002000002002008020020000000088000004008002080008002004000200041000080081000004000080080200004040000800040040080100002100800080000040040002000001000100101000002100100001001000082000084001004001000080080002000200002000080080200008020000080002080002000202020002000208000008020001002008001000008020001002008001000200040001008200001040008001000040041000000200000040200040002002000100040100040002002) (.leaf 0x8008000008080008008080000008008000048000041000004011000020001020000200010001000204000400100040000c001000400004001004001000008008000108000200002200010010100000200000202000200020004020080080000a000200000200008040000100001000040081000010001080010040100001000204000104000010040000040100200010000080080801000020001000002800004004000120002000100002002000200200004000400800204000800200400008080400400000010010080000400400040048000200004100010100200001010001000080084000000020008000000804000100204020008000200800100004020008001000200020008000011004000200010)))) (.branch 12 (.branch 10 (.branch 9 (.leaf 0x1020002000002000220002000022000200021000100020020100020020000400400040040002000002000000204000200400404000400400004200004200000820004020000044000080004080000800040004080080000040400080080008400080080000008040001000104004000000008011000000810100008000810000010000080100010100002080010002000080080200200020008100100000200200000120008000100022002000010001020020000000410000420001000040040040100100000000240040040000040040200400004000020400000220000800800080084000200080008008020000820080000088008000800080000080080000800280080000100100000100100800200) (.leaf 0x10200200000402000080202010000200000400080002010010000100410010000100100402000000100000020020020020000800800020020020020000800804001000101001001001004001000004004100000000800200042002000080008000080800200008040040040000000100010010002008100008010010002002000400400020006000400400000800020000804004000080804000800020000020000280000100100200020000040040040004040040040004000060000040008200008008000200002000202008008000208001000401000400004000000400084000040400040080080002010020000820080010000000010802000010100000802000100000100800800042000040100800)) (.branch 11 (.leaf 0x1200200000402000200002000080080200401000001040001002040000040202000201000001000040008040004040000200044008000000200001040001100100000800200800200800200800200001001000000804000000800104000800008100800008000200202000102000102000022000001100020100000001000400022002000000080080001400000800801020008000028000400400010002000010000102020000101000100200001000200000500000400100400100401000000009000040040000400800080808000400080000010001040001040002002000090001000081000100040001001000300040000400400001001000200004008008000200200000208008000204000200200) (.leaf 0x100000001008100000808000020800011000010020002000802010010000040000082000082000800040004004000100201000101004004000100200000100000208000400400008000020008400400020008200000820020000020040010040000040800040010020040040000040080080080002080080080000040002000084000204000004000008200001008001080004000400400400008010400400400000010000088000080800800000040800800000840000100200200800102000012000080001080004004000400410001000000000020200200008008008008020000020020020020400001020400010010020000100040000100041000040004040000040000240000200204000200002002))) (.branch 14 (.branch 13 (.leaf 0x200008800800002020020200000400000402008000080100008008000008100008080008008000010011000041000000000402000240002000080080200400010010040001008040008000090010001000080000200200200200002000400042000020400000020040002002000408000808000000010802002000400010000040010040010000080200200004004080004004010000400080080110000080000080100400080080080080001002002000001000020020000800800800800102000400010022000010400000010020100010004000000100204000004200004100004000104000100020020000080100100002080001001002020020000400800020020800000c0000082002000080000080) (.leaf 0x2080020000880020000200020000200802000020400400000200800800100000020800800100020200004004000202000000102004004000100001200001020040040000020000400400040040001001001001000000200401000201000004200400001200001004001000202000012000000005000002200002004010010000810000010010002800000002002010010002000082000102000010002008100008010080002000000080400000020040400040000820080000800020020200004008100100004200000804000808000004000800004008800020020002002000048000004000040100000020008000300020008000040040040040200001008080080000201000101008000000100201000)) (.branch 15 (.leaf 0x100000020001100020000040040041000040040040020001002008000408020000012000401000000010008080080000802002000088000800080000000800800420000220000200400400020200020200400000000108000000088000100040100040001080001100000001004004000020009000010010000420008000400200401000001000002004400000a00004000802001000020200400401000200001000200001020000200100008080080000004080080100004000080088004004000004020020000020020000400400024000020010010001001008002000008002010010001001000800080800000400480001001000000040040400400200008002200000100200080008002000200080100) (.leaf 0x800000082002000200200002004800004080002020000220000800000800008002000a000080020008008080080000202002000018000008000200008010002002000400040080000012002000400080010040004000800000040010024000010800010020040010010001000410000010005000400004004000010004004004000104004000004008000100008000104000101001000200021001000200004004020000100100000040400800800008400008008000008040000020020008010200020200002002020002002010000008000008002080008008080000008008000080088002000000002002010002002010002002000012002000010800800000400004000804000080800010080010400)))))

private def fastRow (m : Nat) : Nat := E19StarRowCache.get m

private def fastPartner (label c : Nat) : Nat := (partners.get label >>> (169*c)) % (2^169)

theorem row_correct (m : Nat) : fastRow m = rowMask m := E19StarRowCache.correct m

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem partner_correct : ∀ (i : Fin 16) (c : Fin 13),
    fastPartner i.val c.val = partnerMask E19StarPointMaps128.maps[i.val]!.1
      E19StarPointMaps128.maps[i.val]!.2 c.val := by decide +kernel

private def accept (L : List Nat) (packed : Nat) : Bool :=
  verify fastRow (fastPartner (packed%16)) L (packed/128)

theorem good (L : List Nat) (packed : Nat) (h : accept L packed = true) :
    ∃ f g c, check L f g c = true := by
  let ix : Fin 16 := ⟨packed % 16,Nat.mod_lt _ (by decide)⟩
  let fg := E19StarPointMaps128.maps[ix.val]!
  refine ⟨fg.1,fg.2,packed/128,?_⟩
  exact sound fastRow (fastPartner ix.val) L fg.1 fg.2 (packed/128)
    (E19StarPointMaps128.maps_ok ⟨ix.val, ix.isLt.trans_le (by decide)⟩) row_correct
    (fun c hc => partner_correct ix ⟨c,hc⟩) h

end E19StarPairMaskCache

section

/- Check pair colors with one pass over the blocks and packed neighbor masks. -/

open E19StarPairAvailabilityCert E19StarPairAvailabilityFast
open E19StarPairAvailabilityTable E19StarPairMaskCache
open E19StarPackedColorCheck (slot add slot_add scan)

namespace E19StarPairMaskScan

private theorem slot_or (a b i : Nat) : slot (a ||| b) i = slot a i ||| slot b i := by
  rw [slot, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rfl

private theorem slot_and (a b i : Nat) : slot (a &&& b) i = slot a i &&& slot b i := by
  let mask := 2^13 - 1
  change ((a &&& b) >>> (13*i)) &&& mask =
    ((a >>> (13*i)) &&& mask) &&& ((b >>> (13*i)) &&& mask)
  rw [Nat.shiftRight_and_distrib]
  conv_lhs => rw [← Nat.and_self mask]
  ac_rfl

private theorem slot_bit (s i j : Nat) (hj : j < 13) :
    (slot s i).testBit j = s.testBit (13*i+j) := by
  simp only [slot,Nat.testBit_land,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj,Bool.and_true]

private theorem slots_injective {a b : Nat} (h : ∀ i, slot a i = slot b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have he : 13 * (k / 13) + k % 13 = k := by omega
  simpa only [slot_bit _ _ _ (Nat.mod_lt k (by decide : 0 < 13)),he] using
    congrArg (fun m : Nat => m.testBit (k%13)) (h (k/13))

private def tile : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b => b + 8192 * tile n b

private theorem tile_mul (n b : Nat) : tile n b = b * tile n 1 := by
  induction n with
  | zero => simp [tile]
  | succ n ih => simp only [tile,ih,Nat.mul_add,Nat.mul_one]; ac_rfl

private theorem slot_tile (n b i : Nat) (hb : b < 8192) (hi : i < n) :
    slot (tile n b) i = b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change (b + 8192 * tile n b) &&& (2^13-1) = b
      rw [Nat.and_two_pow_sub_one_eq_mod]
      change (b + 8192 * tile n b) % 8192 = b
      omega
    | succ i =>
      have hdiv : 2^(13*(i+1)) = 8192 * 2^(13*i) := by
        rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
      simp only [slot,tile,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,hdiv,
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 8192),
        Nat.div_eq_of_lt hb,Nat.zero_add]
      simpa only [slot,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod] using
        ih i (by omega)

private def broadcast (b : Nat) : Nat := b * tile 13 1

private theorem slot_broadcast (b i : Nat) (hb : b < 8192) (hi : i < 13) :
    slot (broadcast b) i = b := by
  rw [broadcast,← tile_mul]
  exact slot_tile _ _ _ hb hi

private theorem fold_slots (f : Nat → Nat) (hf : ∀ i, f i < 8192)
    (is : List Nat) (s i : Nat) :
    slot (is.foldl (fun s j => add s j (f j)) s) i =
      if i ∈ is then f i ||| slot s i else slot s i := by
  induction is generalizing s with
  | nil => simp
  | cons j is ih =>
    rw [List.foldl_cons,ih,slot_add _ _ _ _ (hf j)]
    by_cases he : j = i
    · subst j
      by_cases hi : i ∈ is <;> simp [hi]
    · simp [he,Ne.symm he]

private theorem slot_row (b i : Nat) :
    slot (fastRow b) i = if i < 13 ∧ b.testBit i = true then 8191 else 0 := by
  let f (j : Nat) := if b.testBit j then 8191 else 0
  have he : (fun (s j : Nat) => if b.testBit j then add s j 8191 else s) =
      fun s j => add s j (f j) := by
    funext s j
    cases hj : b.testBit j <;> simp [f,hj,add]
  have hf (j : Nat) : f j < 8192 := by unfold f; split <;> decide
  rw [row_correct,rowMask,he,fold_slots f hf]
  by_cases hi : i < 13 <;> cases hb : b.testBit i <;>
    simp [f,List.mem_range,hi,hb,slot]

private def aggregate (L : List Nat) : Nat :=
  L.foldr (fun b s => (fastRow b &&& broadcast (b%8192)) ||| s) 0

private theorem slot_aggregate (L : List Nat) (i : Nat) :
    slot (aggregate L) i = if i < 13 then clip L i else 0 := by
  induction L with
  | nil => simp [aggregate,slot,clip,E19StarCompletionFast.neighbors]
  | cons b L ih =>
    change slot ((fastRow b &&& broadcast (b%8192)) ||| aggregate L) i = _
    rw [slot_or,slot_and,slot_row,ih]
    by_cases hi : i < 13
    · rw [slot_broadcast _ _ (Nat.mod_lt _ (by decide)) hi]
      have hm : b % 8192 = b &&& 8191 := (Nat.and_two_pow_sub_one_eq_mod b 13).symm
      cases hb : b.testBit i <;>
        simp only [hi,hb,true_and,if_true,Bool.false_eq_true,if_false,hm,clip,E19StarCompletionFast.neighbors,
          Nat.and_or_distrib_right,Nat.zero_and,Nat.zero_or]
      rw [show 8191 &&& (b &&& 8191) = b &&& (8191 &&& 8191) by ac_rfl, Nat.and_self, Nat.or_comm]
    · simp [hi]

private theorem aggregate_eq (L : List Nat) : aggregate L = matrix L := by
  apply slots_injective
  intro i
  rw [slot_aggregate,matrix,fold_slots (clip L)
    (fun _ => Nat.and_lt_two_pow _ (by decide : 8191 < 2^13))]
  simp [List.mem_range,slot]

private theorem scan_pairs (xs : List (Nat × Nat)) (state : Nat) (h : scan xs state = true) :
    xs.Pairwise agree ∧ ∀ R ∈ xs, R.1 &&& slot state R.2 = 0 := by
  induction xs generalizing state with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨b,c⟩ := a
    obtain ⟨⟨hb,hsep⟩,ht⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨hp,hrest⟩ := ih _ ht
    have hbound := Nat.blt_eq.mp hb
    have hn (a : Nat × Nat) (ha : a ∈ xs) := hrest a ha
    refine ⟨List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
    · intro a ha
      by_cases he : c = a.2
      · have hh := hn a ha
        rw [slot_add _ _ _ _ hbound,if_pos he,Nat.and_or_distrib_left] at hh
        exact Or.inr (Or.inr (Nat.land_comm _ _ ▸ (Nat.or_eq_zero_iff.mp hh).1))
      · exact Or.inr (Or.inl he)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact beq_iff_eq.mp hsep
      · have hh := hn a ha
        rw [slot_add _ _ _ _ hbound] at hh
        split at hh
        · exact (Nat.or_eq_zero_iff.mp (by rwa [← Nat.and_or_distrib_left])).2
        · exact hh

private def accept (L : List Nat) (packed : Nat) : Bool :=
  let rs := rows L (packed/128)
  scan rs 0 && rs.all (fun R => Nat.blt R.2 13) &&
    useMatrix (required fastRow (fastPartner (packed%16)) rs)
      (fun need => (need &&& aggregate L) == need)

theorem good (L : List Nat) (packed : Nat) (h : accept L packed = true) :
    ∃ f g c, check L f g c = true := by
  apply E19StarPairMaskCache.good L packed
  unfold accept at h
  obtain ⟨hrows,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hscan,hcols⟩ := Bool.and_eq_true_iff.mp hrows
  rw [aggregate_eq] at hmask
  unfold E19StarPairMaskCache.accept E19StarPairAvailabilityTable.verify
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (scan_pairs _ _ hscan).1,hcols⟩,hmask⟩

end E19StarPairMaskScan

end
end
section
/- Enumerate the inside eleven-block layouts with five triples through the free point. -/

open Finset
open E19StarNormalize E19StarInsideLayouts E19StarInsideEnumeration E19StarInsidePrefixSearch
open E19StarOutsidePrefixOrder E19StarOutsidePrefixSearch
open E19StarInsideLayoutCount (freeDegree freeDegree_eq)
open E19H3Case5BitPartition (encodeBlock compatible)

namespace E19StarInsideFiveLayouts

private def firstPool : List Nat := pool.filter fun m => !m.testBit 12

private def tailPool (m : Nat) : List Nat :=
  pool.filter fun k => (Nat.blt m k && compatible m k) && k.testBit 12

private theorem bit_twelve (m : Nat) (hm : m < 8192) :
    m.testBit 12 = true ↔ 4096 ≤ m := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change m / 4096 % 2 = 1 ↔ 4096 ≤ m
  omega

theorem cover {D : Finset Block}
    (hcard : D.card = 6)
    (hD : ∀ A ∈ D, A.card = 3 ∧ 0 ∉ A)
    (hside : ∀ A ∈ D, ∀ B ∈ insert E19StarInsideCanon.base E19StarInsideCanon.petals,
      (A ∩ B).card ≤ 1)
    (hlin : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1)
    (hdegree : freeDegree ((layout D).map encodeBlock) = 5)
    (hmin : ∀ e : Fin 13 ≃ Fin 13, E19StarInsidePermutations.preserves e →
      E19StarLayoutOrder.key D ≤ E19StarLayoutOrder.key (D.image (Finset.image e))) :
    ∃ m ∈ firstPool, prefixOK [m] = true ∧
      ∃ G ∈ grow prefixOK 5 [m] (tailPool m), (layout D).map encodeBlock = start ++ G := by
  obtain ⟨hp,hs,hc⟩ := mask_geometry D hD hside hlin
  have hinj : Function.Injective encodeBlock := fun A B he =>
    (E19StarCanonBase.decode_encode A).symm.trans
      ((congrArg E19StarCanonBase.decode he).trans (E19StarCanonBase.decode_encode B))
  have hlen : (masks D).length = 6 := by
    rw [masks,length_sort,card_image_of_injective _ hinj,hcard]
  have hbound (m : Nat) (hm : m ∈ masks D) : m < 8192 :=
    List.mem_range.mp (List.mem_filter.mp (hp m hm)).1
  rw [layout_eq,freeDegree,List.countP_append] at hdegree
  have hz : start.countP (fun m => m.testBit 12) = 0 := by decide
  rw [hz,zero_add] at hdegree
  cases hm : masks D with
  | nil => simp [hm] at hlen
  | cons m ms =>
    rw [hm] at hs hc hp hdegree hlen
    have hlen' : ms.length = 5 := by simpa using hlen
    obtain ⟨hord,hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hcompat,hc'⟩ := List.pairwise_cons.mp hc
    have hzero : m.testBit 12 = false := by
      by_contra hn
      have hn' : m.testBit 12 = true := by simpa using hn
      have hm' := (bit_twelve m (hbound m (hm ▸ List.mem_cons_self ..))).mp hn'
      have hall (k : Nat) (hk : k ∈ ms) : k.testBit 12 = true := by
        apply (bit_twelve k (hbound k (hm ▸ List.mem_cons_of_mem _ hk))).mpr
        exact hm'.trans (hord k hk).le
      have hlt : (m :: ms).countP (fun k => k.testBit 12) < (m :: ms).length := by
        rw [hdegree,hlen]
        decide
      obtain ⟨k,hk,hkn⟩ := List.countP_lt_length_iff.mp hlt
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [hn'] at hkn
      · simp [hall k hk] at hkn
    have hfull : ms.countP (fun k => k.testBit 12) = 5 := by
      simpa [List.countP_cons,hzero] using hdegree
    have hhigh (k : Nat) (hk : k ∈ ms) : k.testBit 12 = true := by
      by_contra hn
      have hh : k.testBit 12 = false := by simpa using hn
      have hlt : ms.countP (fun a => a.testBit 12) < ms.length :=
        List.countP_lt_length_iff.mpr ⟨k,hk,hh⟩
      omega
    have hpool (k : Nat) (hk : k ∈ ms) : k ∈ tailPool m := by
      exact List.mem_filter.mpr ⟨hp k (List.mem_cons_of_mem _ hk),
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr (hord k hk),hcompat k hk⟩,
          hhigh k hk⟩⟩
    have hchoose := E19StarOutsideEnumeration.mem_choose ms (tailPool m) hpool hs' hc'
    rw [hlen'] at hchoose
    have hpref (k : Nat) (hk : k ≤ 5) : prefixOK ([m] ++ ms.take k) = true := by
      simpa only [hm,List.take_succ_cons,List.singleton_append] using
        prefixOK_of_minimal D (k+1) (by rw [hm,hlen]; omega) hmin
    refine ⟨m,List.mem_filter.mpr ⟨hp m (by simp),by simp [hzero]⟩,?_,
      [m] ++ ms,grow_complete _ 5 [m] _ ms hchoose hpref,?_⟩
    · simpa using hpref 0 (by decide)
    · simp only [layout_eq,hm,List.singleton_append]

end E19StarInsideFiveLayouts
end

open Finset
open E19StarInsideCertificateTree E19StarInsideFiveLayouts E19StarInsidePrefixSearch
open E19StarInsideEnumeration E19StarInsideLayouts E19StarInsideLayoutCount
open E19StarInsidePairCoverage (Good)
open E19H3Case5BitPartition (encodeBlock)
open E19H3SmallTables E19H3SmallCases

namespace E19StarInsideDegreeFive

private def part0 : Certificate :=
  .branch [.branch [.branch [.branch [.branch [.color 0x38b192312b800, .skip 7], .branch [.color
  0x39329a312b800, .color 0xe35049d0a305, .color 0x41329a312b800], .branch [.skip 7, .color 0x5a3192312b800,
  .color 0x423192315a800], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .branch [.skip 3,
  .skip 15, .branch [.skip 7, .color 0x520192312b800, .color 0x4c0193312a000], .skip 7, .skip 7, .branch [],
  .branch [], .branch [], .skip 7], .skip 3, .skip 3, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch
  [.color 0x53b1922933800, .color 0x5b9a933129800], .branch [], .branch [], .branch [], .skip 15], .skip 3,
  .skip 7, .skip 7, .skip 7, .skip 3, .branch [], .branch [], .branch [], .skip 3, .skip 15, .skip 7], .branch
  [.branch [.branch [.color 0x29b4123129800, .color 0x31bc123129800, .skip 15], .skip 3, .skip 7, .skip 3,
  .branch [], .skip 3, .skip 15, .skip 7], .branch [.branch [.color 0x38922b33a9800, .skip 7], .branch [.color
  0x290c1b312a000, .color 0x310a1b312b800, .color 0x490c1a312b800], .branch [.skip 7, .color 0x5c0a133129800,
  .color 0x4a0c124131800], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .branch [.skip 3,
  .skip 15, .branch [.skip 7, .color 0x1364c13901b04], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .skip
  3, .skip 3, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.color 0x5a9a133129a00], .branch [],
  .branch [], .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 3, .branch [], .branch [], .skip 3, .skip 15,
  .skip 7], .branch [.branch [.branch [.color 0x385b123129800, .skip 7], .branch [.color 0x28bb123129800, .color
  0x30db923129800, .color 0x40db123129800], .branch [.skip 7, .skip 479, .color 0x4c5b933129800], .skip 7, .skip
  7, .skip 479, .branch [], .branch [], .skip 7], .branch [.skip 3, .skip 15, .branch [.skip 7, .color
  0x12339a312b800, .color 0x423392312b800], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7],
  .skip 3, .skip 3, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.color 0x12b39b492a000, .skip 479],
  .branch [], .skip 479, .branch [], .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 3, .branch [], .skip
  479, .branch [], .skip 3, .skip 15, .skip 7], .branch [.branch [.branch [.color 0x380d123129800, .skip 7],
  .branch [.color 0x4185613b01c04, .color 0x30952333a9800, .color 0x40b5123129800], .branch [.skip 7, .color
  0x1a0d123129800, .color 0x4c0d133129800], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7],
  .branch [.skip 3, .skip 15, .branch [.skip 7, .color 0x59cd222e0583], .skip 7, .skip 7, .branch [], .branch
  [], .skip 7], .skip 3, .skip 3, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.color
  0x5a9d12312b980], .branch [], .branch [], .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 3, .branch [],
  .branch [], .skip 3, .skip 15, .skip 7], .branch [.branch [.branch [.color 0x18bb123129800, .color
  0x20bb123129800, .color 0x48bb124131800], .branch [.skip 7, .color 0x51389b312a000, .color 0x41389b312a000],
  .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .branch [.branch [.color 0x1c00923129800,
  .color 0x2400923129800, .color 0x4840924131800], .branch [.skip 7, .color 0x12809b315a000, .color
  0x4b0093412a000], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .branch [.branch [.color
  0x100b1a312b800, .skip 479, .color 0x40091b33aa000], .branch [.skip 7, .color 0x140b1a312b800, .color
  0x4c092b33aa000], .skip 7, .skip 7, .branch [], .skip 479, .branch [], .skip 7], .branch [.branch [.color
  0x21009b312a000, .color 0x31009a4933800], .branch [.color 0x5180923129800, .color 0x3180933129800], .branch
  [.color 0x538091a932000, .color 0x5a80933129800], .branch [], .branch [], .branch [], .branch []], .branch
  [.skip 7, .branch [.color 0x11c0a33129800, .color 0x3818e13b29c04], .branch [.color 0x138b1a2933800, .color
  0x228b12312b800], .branch [], .branch [], .branch [], .branch []], .branch [.skip 7, .skip 7, .branch [.color
  0x12b09b492a000, .skip 479], .branch [], .skip 479, .branch [], .branch []], .branch [.skip 7, .skip 7, .skip
  7, .branch [], .branch [], .branch [], .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .branch [], .branch
  [], .branch [], .branch [], .branch [], .skip 7], .branch [.skip 3, .branch [.skip 15, .branch [.skip 7,
  .color 0x1431e43c01304], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .branch [.skip 15, .branch [.skip
  7, .color 0x40d5a86230c86], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .skip 15, .branch [.skip 7,
  .branch [.color 0x3819413c29b04], .branch [.color 0x5a8b933129a00], .branch [], .branch [], .branch []],
  .branch [.skip 7, .skip 7, .branch [.color 0x53ad924933980], .branch [], .branch [], .branch []], .branch
  [.skip 7, .skip 7, .skip 7, .branch [], .branch [], .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .branch
  [], .branch [], .branch [], .branch [], .skip 7], .branch [.skip 3, .skip 3, .branch [.skip 15, .skip 15,
  .skip 7, .skip 7, .branch [], .branch [], .skip 7], .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch
  [.color 0x2289d224e0583], .branch [], .branch [], .branch []], .branch [.skip 7, .skip 7, .skip 7, .branch [],
  .branch [], .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .branch [], .branch [], .branch [], .branch [],
  .skip 7], .branch [.skip 3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip
  7, .branch [], .skip 479, .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .branch [], .skip 479, .branch [],
  .branch [], .skip 7], .skip 3, .skip 3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .skip 15, .branch
  [.skip 7, .skip 7, .skip 7, .skip 7, .branch [.branch [], .branch [], .branch []], .branch [], .branch [],
  .branch [], .branch [], .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 3, .branch [],
  .branch [], .branch [], .branch [], .skip 3, .skip 15, .skip 7], .branch [.skip 95, .branch [.branch [.branch
  [.color 0x38341a312b800, .skip 7], .branch [.color 0x28b41a312b800, .color 0x30d41a312b800, .color
  0x48b41a312b800], .branch [.skip 7, .skip 383, .color 0x49438284d3d82], .skip 7, .skip 7, .skip 383, .branch
  [], .branch [], .skip 7], .branch [.skip 3, .skip 15, .branch [.skip 7, .skip 383, .color 0x4a341a312b800],
  .skip 7, .skip 7, .skip 383, .branch [], .branch [], .skip 7], .skip 3, .skip 3, .skip 15, .skip 15, .branch
  [.skip 7, .skip 7, .branch [.skip 383, .skip 383], .skip 383, .skip 383, .branch [], .skip 15], .skip 3, .skip
  7, .skip 7, .skip 7, .skip 3, .skip 383, .skip 383, .branch [], .skip 3, .skip 15, .skip 7], .branch [.branch
  [.branch [.color 0x380b1a312b800, .skip 7], .branch [.color 0x2c0b1a312b800, .color 0x531b91bb05404, .skip
  407], .branch [.skip 7, .skip 383, .color 0x540c9b312a000], .skip 7, .skip 7, .skip 383, .branch [], .branch
  [], .skip 7], .branch [.skip 3, .skip 15, .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip
  383, .skip 7], .skip 3, .skip 3, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.skip 383], .skip
  383, .skip 383, .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 3, .skip 383, .skip 383, .skip 3, .skip
  15, .skip 7], .branch [.branch [.branch [.color 0x1c38aa3129800, .skip 383, .color 0x50c49a4133800], .branch
  [.skip 7, .skip 383, .color 0x41389b312a000], .skip 7, .skip 7, .skip 383, .skip 383, .branch [], .skip 7],
  .branch [.branch [.color 0x1c00aa3129800, .skip 383, .skip 407], .branch [.skip 7, .skip 383, .color
  0x4a809a4133800], .skip 7, .skip 7, .skip 383, .skip 383, .branch [], .skip 7], .branch [.branch [.color
  0x140caa3129800, .skip 383, .skip 407], .branch [.skip 7, .skip 383, .skip 407], .skip 7, .skip 7, .skip 383,
  .skip 383, .branch [], .skip 7], .branch [.branch [.skip 383, .color 0x3540994932000], .branch [.skip 383,
  .color 0x31c0ab3129800], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .branch [], .skip 407], .branch
  [.skip 7, .branch [.skip 383, .color 0x31c0aa3129800], .branch [.skip 383, .skip 383], .skip 383, .skip 383,
  .branch [], .skip 407], .branch [.skip 7, .skip 7, .branch [.skip 383, .skip 383], .skip 383, .skip 383,
  .branch [], .skip 407], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .branch []],
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .branch [], .branch [], .skip 7], .branch
  [.skip 3, .branch [.skip 15, .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7],
  .branch [.skip 15, .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7], .skip 15,
  .branch [.skip 7, .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip
  7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip
  383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383,
  .skip 7], .branch [.skip 3, .skip 3, .branch [.skip 15, .skip 15, .skip 7, .skip 7, .skip 383, .skip 383,
  .skip 7], .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip
  383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip
  7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .branch [.skip 3, .skip 3, .skip 3, .skip 15, .skip
  15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 3, .skip 3, .skip 3, .skip 3, .skip 15,
  .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 7, .branch [.skip 383, .skip 383,
  .skip 383], .skip 383, .skip 383, .skip 383, .skip 383, .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip
  7, .skip 7, .skip 3, .skip 383, .skip 383, .skip 383, .skip 383, .skip 3, .skip 15, .skip 7], .branch [.skip
  95, .branch [.branch [.branch [.color 0x380b1a312b800, .skip 7], .branch [.color 0x2c0b1a312b800, .color
  0x5303993b05404, .color 0x4c0b1a312b800], .branch [.skip 7, .skip 479, .color 0x540c9b312a000], .skip 7, .skip
  7, .skip 479, .branch [], .branch [], .skip 7], .branch [.skip 3, .skip 15, .branch [.skip 7, .color
  0x495a048353d82], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .skip 3, .skip 3, .skip 15, .skip 15,
  .branch [.skip 7, .skip 7, .branch [.skip 479], .skip 479, .branch [], .skip 15], .skip 3, .skip 7, .skip 7,
  .skip 7, .skip 3, .skip 479, .branch [], .skip 3, .skip 15, .skip 7], .branch [.branch [.branch [.color
  0x18bb223129800, .color 0x20c11b33aa000, .color 0x48bb224131800], .branch [.skip 7, .skip 479, .color
  0x41389b312a000], .skip 7, .skip 7, .skip 479, .branch [], .branch [], .skip 7], .branch [.branch [.color
  0x1c00a23129800, .skip 479, .color 0x4b00a24131800], .branch [.skip 7, .skip 383, .color 0x4a80a24131800],
  .skip 7, .skip 7, .skip 383, .skip 479, .branch [], .skip 7], .branch [.branch [.color 0x140b223129800, .skip
  479, .color 0x4c093333a9800], .branch [.skip 7, .skip 383, .color 0x4a8b1a4133800], .skip 7, .skip 7, .skip
  383, .skip 479, .branch [], .skip 7], .branch [.branch [.color 0x5940a23129800, .color 0x3540994932000],
  .branch [.skip 479, .color 0x2351581520e01], .branch [.skip 479, .color 0x5ac09b312a000], .skip 479, .branch
  [], .branch [], .branch []], .branch [.skip 7, .branch [.skip 383, .color 0x31c0a23129800], .branch [.skip
  383, .skip 479], .skip 383, .skip 479, .branch [], .branch []], .branch [.skip 7, .skip 7, .branch [.skip 383,
  .skip 479], .skip 383, .skip 479, .branch [], .branch []], .branch [.skip 7, .skip 7, .skip 7, .skip 383,
  .skip 479, .branch [], .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 479, .branch [],
  .branch [], .branch [], .skip 7], .branch [.skip 3, .branch [.skip 15, .branch [.skip 7, .color
  0x4b1c0280d3d82], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .branch [.skip 15, .branch [.skip 7,
  .color 0x4a18e4298203], .skip 7, .skip 7, .skip 479, .branch [], .skip 7], .skip 15, .branch [.skip 7, .branch
  [.color 0x15498e2298583], .branch [.color 0x5a8d1b312ba00], .branch [], .branch [], .branch []], .branch
  [.skip 7, .skip 7, .branch [.skip 479], .skip 479, .branch [], .branch []], .branch [.skip 7, .skip 7, .skip
  7, .skip 479, .branch [], .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 479, .branch [], .branch [],
  .branch [], .skip 7], .branch [.skip 3, .skip 3, .branch [.skip 15, .skip 15, .skip 7, .skip 7, .skip 383,
  .branch [], .skip 7], .skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .branch
  [], .branch []], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 479, .branch []], .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 479, .branch [], .branch [], .skip 7], .branch [.skip 3, .skip 3, .skip 3,
  .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 479, .branch []], .skip 7,
  .skip 7, .skip 7, .skip 7, .skip 383, .skip 479, .branch [], .branch [], .skip 7], .skip 3, .skip 3, .skip 3,
  .skip 3, .skip 15, .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 7, .branch [.skip
  383, .skip 479, .branch []], .skip 383, .skip 479, .branch [], .branch [], .skip 15], .skip 3, .skip 7, .skip
  7, .skip 7, .skip 7, .skip 7, .skip 3, .skip 383, .skip 479, .branch [], .branch [], .skip 3, .skip 15, .skip
  7], .skip 95, .branch [.skip 95, .skip 95, .branch [.branch [.branch [.color 0x398b423129800, .skip 7],
  .branch [.color 0x2d8b423129800, .skip 383, .color 0x4d8b423129800], .branch [.skip 7, .skip 383], .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 7], .branch [.skip 3, .skip 15, .branch [.skip 7, .color
  0x49520404d3d82], .skip 7, .skip 7, .branch [], .branch [], .skip 7], .skip 3, .skip 3, .skip 15, .skip 15,
  .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 15], .skip 3, .skip 7, .skip 7, .skip 7, .skip 3,
  .skip 383, .skip 3, .skip 15, .skip 7], .branch [.branch [.branch [.color 0x1c10ca33a9800, .skip 383, .color
  0x4b18c24131800], .branch [.skip 7, .skip 383, .color 0x4a98c24131800], .skip 7, .skip 7, .skip 383, .skip
  383, .branch [], .skip 7], .branch [.branch [.color 0x1db8c23129800, .skip 383, .color 0x4db8c24131800],
  .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7], .branch [.branch [.color
  0x58b423129800, .skip 383, .color 0x4d8b423129800], .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383,
  .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .branch [.skip
  383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7, .branch [.skip 383], .branch
  [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383,
  .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .branch [.skip 3, .branch [.skip 15,
  .branch [.skip 7, .color 0x4b054484d3d82], .skip 7, .skip 7, .skip 383, .branch [], .skip 7], .branch [.skip
  15, .branch [.skip 7, .skip 407], .skip 7, .skip 7, .skip 383, .branch [], .skip 7], .skip 15, .branch [.skip
  7, .branch [.color 0x1522daac98203], .branch [.skip 383], .skip 383, .branch [], .skip 407], .branch [.skip 7,
  .skip 7, .branch [.skip 383], .skip 383, .branch [], .skip 407], .branch [.skip 7, .skip 7, .skip 7, .skip
  383, .skip 383, .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .branch [], .branch [],
  .skip 7], .branch [.skip 3, .skip 3, .branch [.skip 15, .skip 15, .skip 7, .skip 7, .skip 383, .skip 7], .skip
  15, .skip 15, .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip
  7, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7],
  .branch [.skip 3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip
  383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7], .skip 3, .skip
  3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 7,
  .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .skip 15], .skip 3, .skip 7, .skip 7, .skip
  7, .skip 7, .skip 7, .skip 3, .skip 383, .skip 383, .skip 383, .skip 3, .skip 15, .skip 7], .skip 95, .skip
  95, .skip 95, .branch [.branch [.branch [.branch [.color 0x42b8523b01404, .skip 383, .color 0x4c10d333a9800],
  .skip 95, .skip 7, .skip 7, .skip 383, .skip 95, .branch [], .skip 7], .branch [.branch [.color
  0x3c15260a9404, .skip 383, .color 0x4598d3312a000], .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383,
  .skip 383, .skip 7], .skip 95, .branch [.branch [.skip 383, .skip 383], .skip 95, .branch [.skip 383, .skip
  95], .skip 383, .skip 95, .skip 383, .branch []], .branch [.skip 7, .branch [.skip 383], .branch [.skip 383],
  .skip 383, .skip 383, .skip 383], .skip 95, .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 95, .skip
  383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 95, .skip 383, .skip 383, .skip 7], .branch [.skip
  3, .branch [.skip 15, .branch [.skip 7, .color 0x4e053c84d1582], .skip 7, .skip 7, .skip 383, .branch [],
  .skip 7], .skip 95, .skip 15, .branch [.skip 7, .branch [.color 0x200ad2150ce01], .branch [.skip 383], .skip
  383, .branch [], .skip 407], .skip 95, .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 95, .branch []],
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 95, .branch [], .branch [], .skip 7], .branch [.skip 3,
  .skip 3, .branch [.skip 15, .skip 15, .skip 7, .skip 7, .skip 383, .skip 7], .skip 15, .skip 15, .branch
  [.skip 7, .skip 7, .branch [], .skip 383, .skip 111], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip
  383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7], .skip 95, .skip 3, .skip
  3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 7,
  .branch [.skip 383, .skip 95], .skip 383, .skip 95, .skip 383, .skip 15], .skip 3, .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 3, .skip 383, .skip 95, .skip 383, .skip 3, .skip 15, .skip 7], .branch [.branch
  [.branch [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip 103], .branch [.skip 383, .skip 383],
  .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7, .skip 103, .branch [.skip 383, .skip 103],
  .skip 383, .skip 383, .skip 383, .branch []], .skip 95, .skip 95, .skip 7, .skip 7, .skip 7, .skip 7, .skip
  383, .skip 383, .skip 95, .skip 95, .branch [], .skip 7], .branch [.branch [.branch [.skip 383, .skip 383],
  .branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []],
  .branch [.skip 7, .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip
  7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip
  383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383,
  .skip 7], .branch [.branch [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .branch [.skip
  383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7, .branch [.skip 383], .branch
  [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383,
  .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 95, .skip 95, .branch [.branch
  [.skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383, .skip 383], .skip 95,
  .skip 95, .branch [.skip 383, .skip 383, .skip 95, .skip 95], .skip 383, .skip 383, .skip 95, .skip 95, .skip
  383, .branch []], .branch [.skip 7, .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 103,
  .skip 383], .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383], .skip 383,
  .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 103, .branch [.skip 383, .skip
  103, .skip 383], .branch [.skip 383, .skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .skip 383, .skip
  383], .skip 95, .skip 95, .branch [.skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip
  95, .skip 95, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip
  95, .skip 95, .skip 383, .skip 383, .skip 7], .branch [.skip 3, .branch [.skip 15, .branch [.skip 7, .branch
  [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .branch []], .branch [.skip 7, .skip 7, .branch [.skip
  383], .skip 383, .skip 383, .branch []], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .branch
  []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .branch [], .skip 7], .branch [.skip
  15, .branch [.skip 7, .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 407], .branch
  [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 503], .branch [.skip 7, .skip 7, .skip 7,
  .skip 383, .skip 383, .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383,
  .branch [], .skip 7], .skip 95, .skip 95, .skip 15, .branch [.skip 7, .branch [.skip 383, .skip 383, .branch
  []], .branch [.skip 383, .skip 103, .branch []], .branch [.skip 383, .skip 383, .branch []], .branch [.skip
  383, .skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .branch [], .skip 407], .branch [.skip 7, .skip
  7, .skip 103, .branch [.skip 383, .skip 103, .branch []], .branch [.skip 383, .skip 383, .skip 383], .skip
  383, .skip 383, .skip 383, .branch [], .skip 407], .skip 95, .skip 95, .branch [.skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 95, .skip 95, .branch []], .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 95, .skip 95, .branch [], .branch [], .skip 7], .branch [.skip
  3, .skip 3, .branch [.skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 383], .branch
  [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383,
  .skip 383, .skip 7], .branch [.skip 15, .skip 15, .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip
  383], .skip 99, .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 99, .skip 383, .skip 7], .branch [.skip
  15, .skip 15, .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip
  7, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7], .skip
  15, .skip 15, .branch [.skip 7, .skip 7, .skip 119, .branch [.skip 383, .skip 383], .branch [.skip 383, .skip
  383], .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 111, .branch
  [.skip 383, .skip 111], .skip 383, .skip 111, .skip 383, .skip 111], .branch [.skip 7, .skip 7, .skip 7, .skip
  7, .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7,
  .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .branch [.skip 3, .skip 3,
  .skip 3, .skip 99, .branch [.skip 15, .skip 15, .skip 15, .skip 99, .skip 7, .skip 7, .skip 7, .skip 7, .skip
  383, .skip 99, .skip 383, .skip 7], .skip 15, .skip 15, .skip 15, .skip 111, .branch [.skip 7, .skip 7, .skip
  7, .skip 7, .branch [.skip 383, .skip 111], .skip 383, .skip 111, .skip 383, .skip 111], .branch [.skip 7,
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 95, .skip
  95, .skip 3, .skip 3, .skip 3, .skip 3, .skip 3, .skip 3, .skip 15, .skip 15, .skip 15, .skip 15, .skip 15,
  .skip 15, .branch [.skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .branch [.skip 383, .skip 383, .skip
  95, .skip 95], .skip 383, .skip 383, .skip 95, .skip 95, .skip 383, .skip 15], .skip 3, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 3, .skip 383, .skip 383, .skip 95, .skip 95, .skip 383,
  .skip 3, .skip 15, .skip 7]

private def part1 : Certificate :=
  .branch [.branch [.branch [.branch [.color 0x3c0195312a000, .skip 7], .branch [.color 0x288195312a000, .color
  0x308195312a000, .color 0x408195312a000], .branch [.skip 7, .color 0x5a0195312a000, .color 0x4c0195312a000],
  .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .skip 31, .branch [.branch [.color
  0x3c0a123129800, .color 0x2c0995312a000, .color 0x4c0995312a000], .skip 31, .skip 7, .skip 7, .branch [],
  .skip 31, .branch [], .skip 7], .branch [.branch [.color 0x298a153129800, .color 0x1540b22298583], .branch
  [.color 0x250992312b800, .skip 39], .branch [.color 0x228995312a000, .color 0x2c0b22498583], .branch [],
  .branch [], .branch [], .branch []], .branch [.skip 7, .skip 39, .branch [.color 0x5a921d312b800, .skip 39],
  .branch [], .branch [], .branch [], .branch []], .skip 31, .skip 31, .skip 7, .skip 7, .skip 7, .skip 7,
  .branch [], .branch [], .skip 31, .skip 31, .branch [], .skip 7], .branch [.branch [.branch [.color
  0x48b842bb51582, .color 0x31d213b129800, .color 0x41d213b129800], .branch [.skip 7, .color 0x2c5213b129800,
  .color 0x4c5213b129800], .skip 7, .skip 7, .branch [], .branch [], .branch [], .skip 7], .branch [.branch
  [.color 0x38da13b129800, .skip 7], .branch [.color 0x295a1bb12a000, .color 0x315a1bb12a000, .color
  0x4b5a13c129800], .branch [.skip 7, .skip 1631, .color 0x4c5a13b159800], .skip 7, .skip 7, .skip 1631, .branch
  [], .branch [], .skip 7], .skip 863, .branch [.branch [.color 0x39421d312a000, .skip 415, .color
  0x413a1bb12a000], .branch [.skip 7, .skip 1631, .color 0x41ba13b159800], .skip 7, .skip 7, .skip 1631, .skip
  415, .branch [], .skip 7], .skip 863, .branch [.branch [.color 0x298213b129800, .color 0x23564884a6501],
  .branch [.skip 1631, .color 0x350213b159800], .branch [.skip 1631, .skip 415], .skip 1631, .branch [], .branch
  [], .branch []], .skip 863, .branch [.skip 7, .skip 7, .branch [.skip 383, .skip 863], .skip 383, .skip 863,
  .branch [], .branch []], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 863, .skip 415, .branch []],
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 863, .branch [], .branch [], .branch [], .skip 7],
  .branch [.branch [.branch [.color 0x29c2153129800, .color 0x31c2153129800, .color 0x49c2153129800], .branch
  [.skip 7, .skip 415, .color 0x5244953129800], .skip 7, .skip 7, .skip 415, .branch [], .branch [], .skip 7],
  .skip 31, .branch [.branch [.color 0x3982153129800, .skip 7], .branch [.color 0x2d82153129800, .skip 383,
  .color 0x4582153129800], .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7],
  .branch [.branch [.color 0x391c253129800, .skip 383, .color 0x41521d312b800], .branch [.skip 7, .skip 383,
  .color 0x41d2153159800], .skip 7, .skip 7, .skip 383, .skip 383, .branch [], .skip 7], .branch [.branch
  [.color 0x3d8c123129800, .skip 383, .color 0x458a153129800], .branch [.skip 7, .skip 383], .skip 7, .skip 7,
  .skip 383, .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383],
  .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7, .branch [.skip
  383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383],
  .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip
  7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .branch [.skip 31, .branch
  [.branch [.color 0x389c12312b800, .skip 415, .color 0x489c15312a000], .branch [.skip 7, .skip 383, .color
  0x4b1c15412a000], .skip 7, .skip 7, .skip 383, .skip 415, .branch [], .skip 7], .branch [.branch [.color
  0x301bc2c8d3d82, .skip 415, .color 0x42e1513c80a09], .branch [.skip 7, .skip 383, .color 0x4b0415412a000],
  .skip 7, .skip 7, .skip 383, .skip 415, .branch [], .skip 7], .branch [.branch [.skip 415, .color
  0x1b03c2a353d82], .branch [.skip 383, .skip 415], .branch [.skip 383, .skip 415], .skip 383, .skip 415,
  .branch [], .branch []], .branch [.skip 7, .branch [.skip 383, .color 0x338c12312b800], .branch [.skip 383,
  .skip 415], .skip 383, .skip 415, .branch [], .branch []], .branch [.skip 7, .skip 7, .branch [.skip 383,
  .skip 383], .skip 383, .skip 383, .skip 415, .branch []], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip
  383, .skip 415, .branch []], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 415, .branch [],
  .branch [], .skip 7], .branch [.skip 31, .skip 31, .branch [.branch [.color 0x5a64b0029a583, .skip 383, .color
  0x4585153129800], .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7], .branch
  [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .skip 383,
  .skip 383, .skip 383, .branch []], .branch [.skip 7, .branch [.skip 383], .branch [.skip 383], .skip 383,
  .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 383],
  .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 31, .skip 31, .branch [.skip 31, .skip 31, .branch
  [.branch [.color 0xdc0153129800, .skip 383, .color 0x4dc015312a000], .branch [.skip 7, .skip 383], .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383], .branch [.skip 383, .skip
  383], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7, .branch
  [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip
  383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383],
  .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 31, .skip 31,
  .skip 31, .branch [.branch [.branch [.skip 383, .skip 31], .branch [.skip 383, .skip 383], .skip 31, .skip
  383, .skip 383, .skip 31, .branch []], .branch [.skip 7, .branch [.skip 383], .skip 31, .skip 383, .skip 31,
  .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 383], .skip 31, .skip
  7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 31, .skip 383, .skip 7], .branch [.branch [.skip
  383, .skip 383, .skip 31, .skip 31], .branch [.skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 383,
  .skip 383, .skip 383, .skip 383], .skip 31, .skip 31, .skip 383, .skip 383, .skip 383, .skip 31, .skip 31,
  .branch []], .branch [.skip 7, .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip
  383], .skip 31, .skip 31, .skip 383, .skip 383, .skip 31, .skip 31, .skip 383], .branch [.skip 7, .skip 7,
  .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 39], .branch [.skip 383, .skip
  383, .skip 383], .skip 383, .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7,
  .skip 39, .branch [.skip 383, .skip 383, .skip 39], .skip 383, .skip 383, .skip 383, .skip 383, .skip 383],
  .skip 31, .skip 31, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383,
  .skip 31, .skip 31, .skip 383, .skip 7]

private def part2 : Certificate :=
  .branch [part1, .skip 767, .branch [.skip 95, .branch [.branch [.branch [.color 0x20dc1d312b800, .skip 415,
  .color 0x48dc1d312b800], .branch [.skip 7, .skip 383, .color 0x4b5c1d412b800], .skip 7, .skip 7, .skip 383,
  .skip 415, .branch [], .skip 7], .skip 863, .branch [.branch [.skip 415, .color 0x43da9ce301384], .branch
  [.skip 383, .skip 415], .branch [.skip 383, .skip 415], .skip 383, .skip 415, .branch [], .branch []], .skip
  863, .branch [.skip 7, .skip 7, .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 415, .branch []],
  .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 415, .branch []], .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 415, .branch [], .branch [], .skip 7], .branch [.skip 31, .skip 31,
  .branch [.branch [.color 0x25831d312b800, .skip 383, .color 0x45849d312b800], .branch [.skip 7, .skip 383],
  .skip 7, .skip 7, .skip 383, .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383], .branch [.skip 383,
  .skip 383], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383, .branch []], .branch [.skip 7,
  .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .branch
  [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip
  383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 31,
  .branch [.skip 31, .skip 31, .branch [.branch [.color 0x3dc3283129800, .skip 383, .color 0x4dc01d312b800],
  .branch [.skip 7, .skip 383], .skip 7, .skip 7, .skip 383, .skip 383, .skip 7], .branch [.branch [.skip 383,
  .skip 383], .branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip 383,
  .branch []], .branch [.skip 7, .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383],
  .branch [.skip 7, .skip 7, .branch [.skip 383], .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip
  383, .skip 383, .skip 7], .skip 31, .skip 31, .skip 31, .branch [.branch [.branch [.skip 383, .skip 31],
  .branch [.skip 383, .skip 383], .skip 31, .skip 383, .skip 383, .skip 31, .branch []], .branch [.skip 7,
  .branch [.skip 383], .skip 31, .skip 383, .skip 31, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip
  383], .skip 383, .skip 383, .skip 383], .skip 31, .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383,
  .skip 31, .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383, .skip 31, .skip 31], .branch [.skip
  383, .skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383, .skip 383], .skip 31, .skip
  31, .skip 383, .skip 383, .skip 383, .skip 31, .skip 31, .branch []], .branch [.skip 7, .branch [.skip 383,
  .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383], .skip 31, .skip 31, .skip 383, .skip 383,
  .skip 31, .skip 31, .skip 383], .branch [.skip 7, .skip 7, .branch [.skip 383, .skip 383, .skip 383], .branch
  [.skip 383, .skip 383, .skip 39], .branch [.skip 383, .skip 383, .skip 383], .skip 383, .skip 383, .skip 383,
  .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 39, .branch [.skip 383, .skip 383, .skip 39],
  .skip 383, .skip 383, .skip 383, .skip 383, .skip 383], .skip 31, .skip 31, .skip 7, .skip 7, .skip 7, .skip
  7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 31, .skip 31, .skip 383, .skip 7], .skip 767,
  .skip 95, .skip 95, .branch [.skip 95, .skip 95, .branch [.skip 31, .skip 31, .skip 127, .skip 127, .branch
  [.branch [.skip 383, .skip 383], .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383],
  .skip 767, .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7,
  .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7], .skip
  31, .skip 31, .branch [.skip 127, .skip 127, .branch [.branch [.color 0x2b4621a2c0583, .skip 383], .skip 767,
  .skip 7, .skip 7, .skip 383, .skip 7], .branch [.branch [.skip 383, .skip 383], .branch [.skip 383], .branch
  [.skip 383], .skip 383, .skip 383, .skip 383], .skip 767, .branch [.skip 7, .skip 7, .branch [], .skip 383,
  .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 383, .skip 383, .skip 383, .skip 7], .skip 127, .skip 127, .skip 127, .branch [.branch [.branch [.skip
  383, .skip 383], .branch [.skip 383], .branch [.skip 383], .skip 383, .skip 383, .skip 383], .skip 767,
  .branch [.skip 7, .skip 7, .branch [], .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 383,
  .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 383, .skip 383, .skip 383, .skip 7], .branch [.branch
  [.skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383,
  .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383], .branch [.skip 383, .skip 383, .skip 383],
  .skip 383, .skip 383, .skip 383, .skip 383, .skip 383], .skip 767, .branch [.skip 7, .skip 7, .branch [.skip
  383, .skip 383], .branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .skip 383, .skip 383, .skip
  383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .branch [.skip 383, .skip 383], .branch [.skip 383, .skip
  383], .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 7, .branch [.skip
  383, .skip 383], .skip 383, .skip 383, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 383, .skip 383, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 383, .skip 383, .skip 383, .skip 383, .skip 383, .skip 7], .skip 95, .skip 95, .skip 95, .branch [.skip
  31, .skip 31, .skip 31, .skip 31, .skip 31, .skip 95, .branch [.branch [.skip 383, .skip 95, .skip 383, .skip
  383], .branch [.skip 383, .skip 383, .skip 383], .skip 95, .branch [.skip 383, .skip 95, .skip 383], .branch
  [.skip 383, .skip 95, .skip 383], .skip 383, .skip 95, .skip 383, .skip 383, .skip 383], .skip 767, .branch
  [.skip 7, .skip 7, .branch [.skip 383, .skip 383], .branch [.skip 383, .skip 383], .branch [.skip 383, .skip
  383], .skip 383, .skip 383, .skip 383, .skip 383], .skip 95, .branch [.skip 7, .skip 7, .skip 7, .skip 7,
  .branch [.skip 383, .skip 95], .skip 383, .skip 95, .skip 383, .skip 383], .branch [.skip 7, .skip 7, .skip 7,
  .skip 7, .skip 7, .skip 383, .skip 95, .skip 383, .skip 383], .skip 7, .skip 7, .skip 7, .skip 7, .skip 7,
  .skip 7, .skip 383, .skip 95, .skip 383, .skip 383, .skip 383, .skip 7], .skip 31, .skip 31, .skip 31, .skip
  95, .skip 31, .skip 31, .skip 31, .skip 31, .skip 31, .skip 95, .branch [.branch [.skip 383, .skip 383, .skip
  95, .skip 95, .skip 31, .skip 31], .branch [.skip 383, .skip 383, .skip 383, .skip 31, .skip 31], .branch
  [.skip 383, .skip 383, .skip 383, .skip 31, .skip 31], .skip 95, .skip 95, .skip 31, .skip 31, .skip 383,
  .skip 383, .skip 95, .skip 95, .skip 31, .skip 31, .skip 383], .skip 767, .branch [.skip 7, .skip 7, .branch
  [.skip 383, .skip 383, .skip 31, .skip 31], .branch [.skip 383, .skip 103, .skip 383, .skip 383], .branch
  [.skip 383, .skip 383, .skip 383, .skip 383], .skip 31, .skip 31, .skip 383, .skip 383, .skip 383, .skip 31,
  .skip 31, .skip 383], .branch [.skip 7, .skip 7, .skip 7, .skip 103, .branch [.skip 383, .skip 103, .skip 383,
  .skip 383], .skip 31, .skip 31, .skip 383, .skip 383, .skip 383, .skip 31, .skip 31, .skip 383], .skip 95,
  .skip 95, .skip 31, .skip 31, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip 7, .skip
  383, .skip 383, .skip 95, .skip 95, .skip 31, .skip 31, .skip 383, .skip 7]

private def certificates : List Certificate :=
  [part0, .skip 767, .skip 0, .skip 0, .skip 1, .skip 1, .skip 0, .skip 0, .skip 31, .skip 31, .skip 0, .skip 0,
  .skip 95, .skip 95, part2, .skip 0, .skip 1, .skip 1, .skip 1, .skip 0, .skip 3, .skip 3, .skip 0, .skip 0,
  .skip 3, .skip 3, .skip 3, .skip 0, .skip 1, .skip 1, .skip 1, .skip 0, .skip 15, .skip 15, .skip 0, .skip 0,
  .skip 15, .skip 15, .skip 15, .skip 0, .skip 1, .skip 1, .skip 1, .skip 0, .skip 31, .skip 31, .skip 31, .skip
  0, .skip 95, .skip 1, .skip 3, .skip 3, .skip 3, .skip 0, .skip 3, .skip 1, .skip 7, .skip 7, .skip 0, .skip
  0, .skip 7, .skip 7, .skip 7, .skip 0, .skip 1, .skip 1, .skip 1, .skip 0, .skip 7, .skip 7, .skip 7, .skip 0,
  .skip 7, .skip 1, .skip 3, .skip 3, .skip 3, .skip 0, .skip 3, .skip 1, .skip 383, .skip 0, .skip 1, .skip 0,
  .skip 31, .skip 0, .skip 95, .skip 1, .skip 3, .skip 0, .skip 3, .skip 1, .skip 15, .skip 0, .skip 15, .skip
  1, .skip 31, .skip 3, .skip 7, .skip 0, .skip 7, .skip 1, .skip 7, .skip 3]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 55000000 in
private theorem certificates_ok : zipAll
    (fun m t => checkWith E19StarPairMaskScan.accept 5 [m] (tailPool m) t)
    firstPool certificates = true := by decide +kernel

theorem good (m : Nat) (hm : m ∈ firstPool) (hprefix : prefixOK [m] = true)
    (G : List Nat) (hG : G ∈ E19StarOutsidePrefixSearch.grow prefixOK 5 [m] (tailPool m))
    (hadm : admissible (start ++ G) = true) : Good (start ++ G) := by
  obtain ⟨c,hc⟩ := zipAll_exists _ _ _ certificates_ok hm
  obtain ⟨p,hp⟩ := soundWith E19StarPairMaskScan.accept 5 [m] (tailPool m) c hc hprefix G hG hadm
  exact Or.inr (E19StarPairMaskScan.good _ p hp)

end E19StarInsideDegreeFive

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro L L3 hsize hlin hcov hcore hge hle hW b hb hb4 hb3 v S hs5 hd5 hv hspan hn hmatch hfree
  let U := (univ : Finset (Fin 13)) \ S.biUnion id
  have hU : U.card = 1 := by simp [U,card_sdiff_of_subset (subset_univ (S.biUnion id)),hspan]
  obtain ⟨u,hu,hdu⟩ := hfree
  have hd (w : Fin 13) (hw : w ∉ S.biUnion id) : (L3.filter fun A => w ∈ A).card = 5 := by
    have hwU : w ∈ U := mem_sdiff.mpr ⟨mem_univ w,hw⟩
    have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u,hu⟩
    have he : w = u := card_le_one.mp hU.le w hwU u huU
    exact he.symm ▸ hdu
  refine E19StarInsideLayoutCount.colorWith L hsize hlin b hb hb4 hb3 v hv 11 hn hs5 hspan hd5
    (fun d => d = 5) hd ?_
  intro D hcard hD hside hlinD hmaxD hdD hmin e he
  have hdeg : freeDegree ((layout D).map encodeBlock) = 5 := by rwa [freeDegree_eq D hD]
  obtain ⟨m,hm,hprefix,G,hG,hmap⟩ := E19StarInsideFiveLayouts.cover hcard hD hside hlinD hdeg hmin
  have ha := admissible_of_geometry D hD hmaxD
  rw [hmap] at ha
  have hgood : Good ((layout D).map encodeBlock) := hmap.symm ▸
    E19StarInsideDegreeFive.good m hm hprefix G hG ha
  rcases hgood with ⟨p,hp⟩ | ⟨f,g,c,hc⟩
  · exact E19StarColorTransport.color L e hsize hlin (layout D) he p
      (E19StarPackedColorCheck.valid_sound _ _ hp)
  · exact E19StarPairAvailabilityCert.transport L e hsize hlin (layout D) he f g c hc
