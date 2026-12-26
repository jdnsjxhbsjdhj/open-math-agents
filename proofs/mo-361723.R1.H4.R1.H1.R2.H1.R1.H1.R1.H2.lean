import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The collar-subdivided tower is simple homotopy equivalent to the complex it is built from. Stage by stage, the cone over a
-- whole collar collapses to the collar with its cone and to the cone over the bottom; at the bottom the barycentric
-- subdivision is compared with the complex by the same kind of matching.

open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2

open Classical

/-! Part A: matching collapses and face poset isomorphisms -/

def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          rcases Finset.mem_insert.mp (hτρ.1 ha) with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem ha) with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem ha) with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

/-- Removing an upward closed family `R` with a toggling vertex `x (κ s)`. -/
lemma matching {A ι : Type} [DecidableEq A] [PartialOrder ι]
    (P : Finset (Finset A) → Prop)
    (hcol : ∀ {C : Finset (Finset A)} (σ τ : Finset A), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (κ : Finset A → ι) (x : ι → A) :
    ∀ (n : ℕ) (Z R : Finset (Finset A)), R.card ≤ n → IsSimpComplex Z → R ⊆ Z →
      (∀ s ∈ R, ∀ s' ∈ Z, s ⊂ s' → s' ∈ R ∧ κ s' ≤ κ s) →
      (∀ s ∈ R, insert (x (κ s)) s ∈ R ∧ κ (insert (x (κ s)) s) = κ s) →
      (∀ s ∈ R, s.erase (x (κ s)) ∈ R ∧ κ (s.erase (x (κ s))) = κ s) →
      (P Z ↔ P (Z \ R)) := by
  intro n
  induction n with
  | zero =>
    intro Z R hR _ _ _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp
  | succ n ih =>
    intro Z R hR hZ hRZ hup hins hers
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · simp
    obtain ⟨k, hk⟩ := (R.image κ).exists_minimal (hRne.image κ)
    obtain ⟨s0, hs0R, hs0k⟩ := Finset.mem_image.mp hk.1
    have hmin : ∀ s ∈ R, κ s ≤ k → κ s = k := fun s hs h =>
      le_antisymm h (hk.2 (Finset.mem_image_of_mem κ hs) h)
    let S := R.filter fun s => κ s = k ∧ x k ∉ s
    let Rk := R.filter fun s => κ s = k
    have hSmem : ∀ s, s ∈ S ↔ s ∈ R ∧ κ s = k ∧ x k ∉ s := fun s => Finset.mem_filter
    have hRkmem : ∀ s, s ∈ Rk ↔ s ∈ R ∧ κ s = k := fun s => Finset.mem_filter
    have hset : S ∪ S.image (insert (x k)) = Rk := by
      ext s
      rw [Finset.mem_union, Finset.mem_image, hRkmem]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact ⟨((hSmem s).mp h).1, ((hSmem s).mp h).2.1⟩
        · obtain ⟨h1, h2, _⟩ := (hSmem t).mp ht
          have := hins t h1; rw [h2] at this; exact this
      · rintro ⟨h1, h2⟩
        by_cases hx : x k ∈ s
        · right
          have := hers s h1; rw [h2] at this
          exact ⟨s.erase (x k), (hSmem _).mpr ⟨this.1, this.2, Finset.notMem_erase _ _⟩, Finset.insert_erase hx⟩
        · exact Or.inl ((hSmem s).mpr ⟨h1, h2, hx⟩)
    have hupk : ∀ s ∈ Rk, ∀ s' ∈ Z, s ⊂ s' → s' ∈ Rk := by
      intro s hs s' hs' hss
      obtain ⟨h1, h2⟩ := (hRkmem s).mp hs
      obtain ⟨h3, h4⟩ := hup s h1 s' hs' hss
      exact (hRkmem s').mpr ⟨h3, hmin s' h3 (h2 ▸ h4)⟩
    have hb := batch_collapse P hcol S.card Z S (x k) rfl hZ (fun s hs => hRZ ((hSmem s).mp hs).1)
      (by
        intro τ hτ
        obtain ⟨h1, h2, h3⟩ := (hSmem τ).mp hτ
        have h4 := hins τ h1; rw [h2] at h4
        exact ⟨h3, hRZ h4.1, fun h => ((hSmem _).mp h).2.2 (Finset.mem_insert_self _ _)⟩)
      (by
        intro τ hτ ρ hρ hτρ
        have hτk : τ ∈ Rk := by rw [← hset]; exact Finset.mem_union_left _ hτ
        have := hupk τ hτk ρ hρ hτρ
        rw [← hset] at this; exact Finset.mem_union.mp this)
    rw [hset] at hb
    have hRkR : Rk ⊆ R := Finset.filter_subset _ _
    have hs0Rk : s0 ∈ Rk := (hRkmem s0).mpr ⟨hs0R, hs0k⟩
    have hcard : (R \ Rk).card ≤ n := by
      have h1 : (R \ Rk).card < R.card := Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hs0R)).2 hs0Rk⟩
      omega
    have hrec := ih (Z \ Rk) (R \ Rk) hcard
      (by
        intro s hs
        obtain ⟨hsZ, hsk⟩ := Finset.mem_sdiff.mp hs
        refine ⟨(hZ s hsZ).1, fun t hts ht => Finset.mem_sdiff.mpr ⟨(hZ s hsZ).2 t hts ht, fun htk => hsk ?_⟩⟩
        rcases eq_or_ssubset_of_subset hts with rfl | hss
        · exact htk
        · exact hupk t htk s hsZ hss)
      (Finset.sdiff_subset_sdiff hRZ (Finset.Subset.refl _))
      (by
        intro s hs s' hs' hss
        obtain ⟨h1, h2⟩ := hup s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp hs').1 hss
        exact ⟨Finset.mem_sdiff.mpr ⟨h1, (Finset.mem_sdiff.mp hs').2⟩, h2⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hins s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hers s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
    have hfin : (Z \ Rk) \ (R \ Rk) = Z \ R := by
      ext s; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hRkR h)⟩, fun h => h2 h.1⟩
    rw [hfin] at hrec
    exact hb.trans hrec

/-- The two closure properties of the class `P`. -/
def Iso (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z Y : Type} {A : Finset (Finset Z)} {B : Finset (Finset Y)} (e : A ≃ B),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P A → P B

def Col (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z : Type} {A : Finset (Finset Z)} (σ τ), IsSimpComplex A → σ ∈ A → τ ∈ A → τ ⊂ σ →
    σ.card = τ.card + 1 → (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) → (P A ↔ P ((A.erase σ).erase τ))

lemma matchP {A ι : Type} [Fintype A] [DecidableEq A] [PartialOrder ι] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P)
    (κ : Finset A → ι) (x : ι → A) {pZ pR : Finset A → Prop} [DecidablePred pZ] [DecidablePred fun s => pZ s ∧ ¬ pR s]
    (hZne : ∀ s, pZ s → s.Nonempty) (hZ : ∀ s t, pZ s → t ⊆ s → t.Nonempty → pZ t)
    (hup : ∀ s s', pZ s → pR s → pZ s' → s ⊂ s' → pR s' ∧ κ s' ≤ κ s)
    (hins : ∀ s, pZ s → pR s → pZ (insert (x (κ s)) s) ∧ pR (insert (x (κ s)) s) ∧ κ (insert (x (κ s)) s) = κ s)
    (hers : ∀ s, pZ s → pR s → pR (s.erase (x (κ s))) ∧ (s.erase (x (κ s))).Nonempty ∧ κ (s.erase (x (κ s))) = κ s) :
    P (univ.filter pZ) ↔ P (univ.filter fun s => pZ s ∧ ¬ pR s) := by
  have h := matching (P (Z := A)) (fun {C} σ τ h1 h2 h3 h4 h5 h6 => by convert hcol (A := C) σ τ h1 h2 h3 h4 h5 h6)
    κ x _ (univ.filter pZ) (univ.filter fun s => pZ s ∧ pR s) le_rfl
    (fun s hs => ⟨hZne s (Finset.mem_filter.mp hs).2, fun t hts ht => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hZ s t (Finset.mem_filter.mp hs).2 hts ht⟩⟩)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)
    (fun s hs s' hs' hss => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      have h3 := (Finset.mem_filter.mp hs').2
      obtain ⟨h4, h5⟩ := hup s s' h1 h2 h3 hss
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩, h5⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨h3, h4, h5⟩ := hins s h1 h2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩, h5⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨h3, h4, h5⟩ := hers s h1 h2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ s _ h1 (Finset.erase_subset _ _) h4, h3⟩, h5⟩)
  have he : (univ.filter pZ) \ (univ.filter fun s => pZ s ∧ pR s) = univ.filter fun s => pZ s ∧ ¬ pR s := by
    ext s; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [he] at h
  exact h

lemma P_iso {A B : Type} [DecidableEq B] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P)
    {K : Finset (Finset A)} {L : Finset (Finset B)} (f : A → B)
    (hmap : ∀ s ∈ K, s.image f ∈ L) (hsurj : ∀ t ∈ L, ∃ s ∈ K, s.image f = t)
    (hinj : ∀ s ∈ K, ∀ t ∈ K, ∀ a ∈ s, ∀ b ∈ t, f a = f b → a = b) : P K ↔ P L := by
  have hsub : ∀ s ∈ K, ∀ t ∈ K, s.image f ⊆ t.image f → s ⊆ t := by
    intro s hs t ht h a ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f ha))
    exact hinj t ht s hs b hb a ha hab ▸ hb
  let g : K → L := fun s => ⟨s.1.image f, hmap s.1 s.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h : a.1.image f = b.1.image f := congrArg Subtype.val hab
      exact Subtype.ext (Finset.Subset.antisymm (hsub _ a.2 _ b.2 h.subset) (hsub _ b.2 _ a.2 h.symm.subset))
    · rintro ⟨t, ht⟩
      obtain ⟨s, hs, rfl⟩ := hsurj t ht; exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := fun a b =>
    ⟨fun h => Finset.image_subset_image h, fun h => hsub _ a.2 _ b.2 h⟩
  refine ⟨hiso e he, hiso e.symm fun a b => ?_⟩
  have := he (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

/-! Part B: the barycentric subdivision -/

def Chain {N : ℕ} (p : Finset (Fin N) → Prop) : Prop := ∀ σ σ', p σ → p σ' → σ ⊆ σ' ∨ σ' ⊆ σ

def Sd {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ ∈ s, σ ∈ F) ∧ Chain (· ∈ s)

def Wp {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N) ⊕ Fin N)) : Prop :=
  s.Nonempty ∧ (∀ σ, inl σ ∈ s → σ ∈ F) ∧ Chain (fun σ => inl σ ∈ s) ∧
    (∀ v σ, inr v ∈ s → inl σ ∈ s → v ∈ σ) ∧ ((∀ v, inr v ∉ s) ∨ ∃ ρ ∈ F, ∀ v, inr v ∈ s → v ∈ ρ)

lemma chain_inf {N : ℕ} {t : Finset (Finset (Fin N))} (ht : t.Nonempty) (hc : Chain (· ∈ t)) : t.inf id ∈ t := by
  obtain ⟨σ0, h0, hmin⟩ := Finset.exists_min_image t Finset.card ht
  have hle : ∀ σ ∈ t, σ0 ⊆ σ := by
    intro σ hσ
    rcases hc σ0 σ h0 hσ with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hmin σ hσ)]
  have : t.inf id = σ0 := le_antisymm (Finset.inf_le h0) (Finset.le_inf hle)
  rw [this]; exact h0

theorem sd_iff {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    P (univ.filter (Sd F)) ↔ P F := by
  have hZ : ∀ s t, Wp F s → t ⊆ s → t.Nonempty → Wp F t := by
    rintro s t ⟨_, h1, h2, h3, h4⟩ hts ht
    refine ⟨ht, fun σ h => h1 σ (hts h), fun σ σ' h h' => h2 σ σ' (hts h) (hts h'),
      fun v σ h h' => h3 v σ (hts h) (hts h'), ?_⟩
    rcases h4 with h4 | ⟨ρ, hρ, h4⟩
    · exact Or.inl fun v h => h4 v (hts h)
    · exact Or.inr ⟨ρ, hρ, fun v h => h4 v (hts h)⟩
  let vs : Finset (Finset (Fin N) ⊕ Fin N) → Finset (Fin N) := fun s => univ.filter fun v => inr v ∈ s
  have hvs : ∀ s v, v ∈ vs s ↔ inr v ∈ s := fun s v => by simp [vs]
  let fs : Finset (Finset (Fin N) ⊕ Fin N) → Finset (Finset (Fin N)) := fun s => univ.filter fun σ => inl σ ∈ s
  have hfs : ∀ s σ, σ ∈ fs s ↔ inl σ ∈ s := fun s σ => by simp [fs]
  -- remove all faces with an old vertex
  have hA := matchP hcol (ι := (Finset (Fin N))ᵒᵈ) (fun s => OrderDual.toDual (vs s)) (fun ρ => inl (OrderDual.ofDual ρ))
    (pZ := Wp F) (pR := fun s => ∃ v, inr v ∈ s) (fun s h => h.1) hZ
    (by
      rintro s s' _ ⟨v, hv⟩ _ hss
      exact ⟨⟨v, hss.1 hv⟩, fun u hu => (hvs s' u).mpr (hss.1 ((hvs s u).mp hu))⟩)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨v, hv⟩
      have hvsF : vs s ∈ F := by
        rcases h4 with h4 | ⟨ρ, hρ, h4⟩
        · exact absurd hv (h4 v)
        · exact (hF ρ hρ).2 _ (fun u hu => h4 u ((hvs s u).mp hu)) ⟨v, (hvs s v).mpr hv⟩
      have hsub : ∀ σ, inl σ ∈ s → vs s ⊆ σ := fun σ hσ u hu => h3 u σ ((hvs s u).mp hu) hσ
      refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, Or.inr ⟨vs s, hvsF, ?_⟩⟩, ⟨v, Finset.mem_insert_of_mem hv⟩, ?_⟩
      · intro σ hσ
        rcases Finset.mem_insert.mp hσ with h | h
        · rw [Sum.inl.inj h]; exact hvsF
        · exact h1 σ h
      · intro σ σ' hσ hσ'
        rcases Finset.mem_insert.mp hσ with h | h <;> rcases Finset.mem_insert.mp hσ' with h' | h'
        · rw [Sum.inl.inj h, Sum.inl.inj h']; exact Or.inl (Finset.Subset.refl _)
        · rw [Sum.inl.inj h]; exact Or.inl (hsub σ' h')
        · rw [Sum.inl.inj h']; exact Or.inr (hsub σ h)
        · exact h2 σ σ' h h'
      · intro u σ hu hσ
        have hu' : inr u ∈ s := by simpa using hu
        rcases Finset.mem_insert.mp hσ with h | h
        · rw [Sum.inl.inj h]; exact (hvs s u).mpr hu'
        · exact h3 u σ hu' h
      · intro u hu; exact (hvs s u).mpr (by simpa using hu)
      · apply congrArg OrderDual.toDual
        ext u; rw [hvs, hvs]; simp)
    (by
      rintro s _ ⟨v, hv⟩
      have hv' : inr v ∈ s.erase (inl (vs s)) := Finset.mem_erase.mpr ⟨by simp, hv⟩
      refine ⟨⟨v, hv'⟩, ⟨_, hv'⟩, ?_⟩
      apply congrArg OrderDual.toDual
      ext u; rw [hvs, hvs]; simp)
  -- remove all faces with a barycenter
  have hB := matchP hcol (ι := Finset (Fin N)) (fun s => (fs s).inf id)
    (fun σ => if h : σ.Nonempty then inr (σ.min' h) else inl ∅)
    (pZ := Wp F) (pR := fun s => ∃ σ, inl σ ∈ s) (fun s h => h.1) hZ
    (by
      rintro s s' _ ⟨σ, hσ⟩ _ hss
      exact ⟨⟨σ, hss.1 hσ⟩, Finset.inf_mono fun u hu => (hfs s' u).mpr (hss.1 ((hfs s u).mp hu))⟩)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨σ, hσ⟩
      have hm := chain_inf (t := fs s) ⟨σ, (hfs s σ).mpr hσ⟩ (fun a b ha hb => h2 a b ((hfs s a).mp ha) ((hfs s b).mp hb))
      have hm' := (hfs s _).mp hm
      have hne := (hF _ (h1 _ hm')).1
      have hle : ∀ σ, inl σ ∈ s → (fs s).inf id ⊆ σ := fun σ hσ => Finset.inf_le (f := id) ((hfs s σ).mpr hσ)
      simp only [dif_pos hne]
      refine ⟨⟨Finset.insert_nonempty _ _, fun σ h => h1 σ (by simpa using h),
        fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'), ?_,
        Or.inr ⟨_, h1 _ hm', ?_⟩⟩, ⟨σ, Finset.mem_insert_of_mem hσ⟩, ?_⟩
      · intro u σ hu hσ
        have hσ' : inl σ ∈ s := by simpa using hσ
        rcases Finset.mem_insert.mp hu with h | h
        · rw [Sum.inr.inj h]; exact hle σ hσ' (Finset.min'_mem _ hne)
        · exact h3 u σ h hσ'
      · intro u hu
        rcases Finset.mem_insert.mp hu with h | h
        · rw [Sum.inr.inj h]; exact Finset.min'_mem _ hne
        · exact h3 u _ h hm'
      · congr 1; ext1 u; rw [hfs, hfs]; simp)
    (by
      rintro s ⟨h0, h1, h2, h3, h4⟩ ⟨σ, hσ⟩
      have hm := chain_inf (t := fs s) ⟨σ, (hfs s σ).mpr hσ⟩ (fun a b ha hb => h2 a b ((hfs s a).mp ha) ((hfs s b).mp hb))
      have hne := (hF _ (h1 _ ((hfs s _).mp hm))).1
      simp only [dif_pos hne]
      have hσ' : inl σ ∈ s.erase (inr (((fs s).inf id).min' hne)) := Finset.mem_erase.mpr ⟨by simp, hσ⟩
      refine ⟨⟨σ, hσ'⟩, ⟨_, hσ'⟩, ?_⟩
      congr 1; ext1 u; rw [hfs, hfs]; simp)
  have hC : P (univ.filter (Sd F)) ↔ P (univ.filter fun s => Wp F s ∧ ¬ ∃ v, inr v ∈ s) := by
    refine P_iso hiso inl ?_ ?_ (fun _ _ _ _ a _ b _ h => Sum.inl.inj h)
    · intro s hs
      obtain ⟨h0, h1, h2⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h0.image _, fun σ h => h1 σ (by simpa using h),
        fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'), fun v σ h => ?_, Or.inl fun v h => ?_⟩, ?_⟩
      · simp at h
      · simp at h
      · rintro ⟨v, h⟩; simp at h
    · intro t ht
      obtain ⟨⟨h0, h1, h2, _⟩, h3⟩ := (Finset.mem_filter.mp ht).2
      have him : (fs t).image inl = t := by
        ext a; rcases a with σ | v
        · simp [hfs]
        · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
          exact fun h => h3 ⟨v, h⟩
      refine ⟨fs t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun σ h => h1 σ ((hfs t σ).mp h),
        fun σ σ' h h' => h2 σ σ' ((hfs t σ).mp h) ((hfs t σ').mp h')⟩, him⟩
      rw [← him] at h0; exact Finset.image_nonempty.mp h0
  have hD : P F ↔ P (univ.filter fun s => Wp F s ∧ ¬ ∃ σ, inl σ ∈ s) := by
    refine P_iso hiso inr ?_ ?_ (fun _ _ _ _ a _ b _ h => Sum.inr.inj h)
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hF s hs).1.image _, fun σ h => ?_,
        fun σ σ' h => ?_, fun v σ _ h => ?_, Or.inr ⟨s, hs, fun v h => by simpa using h⟩⟩, ?_⟩
      · simp at h
      · simp at h
      · simp at h
      · rintro ⟨v, h⟩; simp at h
    · intro t ht
      obtain ⟨⟨h0, h1, h2, _, h4⟩, h3⟩ := (Finset.mem_filter.mp ht).2
      have him : (vs t).image inr = t := by
        ext a; rcases a with σ | v
        · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
          exact fun h => h3 ⟨σ, h⟩
        · simp [hvs]
      have hne : (vs t).Nonempty := by rw [← him] at h0; exact Finset.image_nonempty.mp h0
      refine ⟨vs t, ?_, him⟩
      rcases h4 with h4 | ⟨ρ, hρ, h4⟩
      · obtain ⟨v, hv⟩ := hne; exact absurd ((hvs t v).mp hv) (h4 v)
      · exact (hF ρ hρ).2 _ (fun v hv => h4 v ((hvs t v).mp hv)) hne
  refine hC.trans (Iff.trans ?_ (hB.trans (Iff.trans ?_ hD.symm)))
  · convert hA.symm
  · exact Iff.of_eq (by congr!)

/-! Part C: one stage of the tower -/

lemma P_iso' {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P)
    (f : A → B) {K : Finset A → Prop} {L : Finset B → Prop} [DecidablePred K] [DecidablePred L] (vA : A → Prop)
    (hK : ∀ s, K s → ∀ a ∈ s, vA a) (hinj : ∀ a b, vA a → vA b → f a = f b → a = b)
    (hL : ∀ t, L t → ∀ b ∈ t, ∃ a, vA a ∧ f a = b)
    (h : ∀ s, (∀ a ∈ s, vA a) → (K s ↔ L (s.image f))) : P (univ.filter K) ↔ P (univ.filter L) := by
  refine P_iso hiso f ?_ ?_ ?_
  · intro s hs
    have h1 := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h s (hK s h1)).mp h1⟩
  · intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    let s : Finset A := univ.filter fun a => vA a ∧ f a ∈ t
    have hs : ∀ a, a ∈ s ↔ vA a ∧ f a ∈ t := fun a => by simp [s]
    have him : s.image f = t := by
      ext b; rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ((hs a).mp ha).2
      · intro hb; obtain ⟨a, ha, rfl⟩ := hL t h1 b hb; exact ⟨a, (hs a).mpr ⟨ha, hb⟩, rfl⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h s fun a ha => ((hs a).mp ha).1).mpr (him ▸ h1)⟩, him⟩
  · intro s hs t ht a ha b hb hab
    exact hinj a b (hK s (Finset.mem_filter.mp hs).2 a ha) (hK t (Finset.mem_filter.mp ht).2 b hb) hab

lemma cc_iff {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : IsSimpComplex S) (hne : S.Nonempty) (i : Fin r)
    (T : Finset (Fin m ⊕ Fin r × Option (Fin m))) :
    (T.Nonempty ∧ (T ∈ S.image (image inl) ∨ ∃ σ ∈ S, let g u := inr (i, some u)
      T ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, T ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)) ↔
    T.Nonempty ∧ (∀ i' x, inr (i', x) ∈ T → i' = i) ∧ (∀ u w, inr (i, some u) ∈ T → inl w ∈ T → u ≤ w) ∧
      (inr (i, none) ∈ T → ∀ w, inl w ∉ T) ∧
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈ S) := by
  have hV : ∀ σ ∈ S, (∀ u, (inl u ∈ T ∨ inr (i, some u) ∈ T) → u ∈ σ) →
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈ S) := by
    intro σ hσ h
    by_cases he : ∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)
    · exact Or.inl he
    · push Not at he
      obtain ⟨u, hu⟩ := he
      exact Or.inr ((hS σ hσ).2 _ (fun w hw => h w (Finset.mem_filter.mp hw).2)
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩⟩)
  constructor
  · rintro ⟨h0, h | ⟨σ, hσ, h | ⟨t, h⟩⟩⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
      refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩ <;> simp
    · refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩
      · intro i' x hx; have := h hx; simp at this; aesop
      · intro u w _ hw; have := h hw; simp at this
      · intro _ w hw; have := h hw; simp at this
      · rintro u (hu | hu)
        · have := h hu; simp at this
        · have := h hu; simpa using this
    · refine ⟨h0, ?_, ?_, ?_, hV σ hσ ?_⟩
      · intro i' x hx; have := h hx; simp at this; aesop
      · intro u w hu hw
        have h1 := h hu; have h2 := h hw; simp at h1 h2; exact h1.2.trans h2.2
      · intro hn; have := h hn; simp at this
      · rintro u (hu | hu)
        · have := h hu; simp at this; exact this.1
        · have := h hu; simp at this; exact this.1
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, Or.inr ?_⟩
    by_cases hn : inr (i, none) ∈ T
    · have hcov : ∀ σ : Finset (Fin m), (∀ u, inr (i, some u) ∈ T → u ∈ σ) →
          T ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) := by
        rintro σ hσ (w | ⟨i', _ | u⟩) hx
        · exact absurd hx (h3 hn w)
        · rw [h1 _ _ hx]; exact Finset.mem_insert_self _ _
        · obtain rfl := h1 _ _ hx
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hσ u hx))
      rcases h4 with h4 | h4
      · obtain ⟨σ, hσ⟩ := hne
        exact ⟨σ, hσ, Or.inl (hcov σ fun u hu => absurd (Or.inr hu) (h4 u))⟩
      · exact ⟨_, h4, Or.inl (hcov _ fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hu⟩)⟩
    · have hex : ∃ u, inl u ∈ T ∨ inr (i, some u) ∈ T := by
        obtain ⟨(w | ⟨i', _ | u⟩), hx⟩ := h0
        · exact ⟨w, Or.inl hx⟩
        · obtain rfl := h1 _ _ hx; exact absurd hx hn
        · obtain rfl := h1 _ _ hx; exact ⟨u, Or.inr hx⟩
      have h5 := h4.resolve_left (by push Not; obtain ⟨u, hu⟩ := hex; exact ⟨u, by tauto⟩)
      have hmem : ∀ u, (inl u ∈ T ∨ inr (i, some u) ∈ T) →
        u ∈ univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have ht : ∃ t, (∀ u, inr (i, some u) ∈ T → u ≤ t) ∧ ∀ w, inl w ∈ T → t ≤ w := by
        by_cases htop : ∃ u, inr (i, some u) ∈ T
        · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (univ.filter fun u => inr (i, some u) ∈ T) id
            (by obtain ⟨u, hu⟩ := htop; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
          exact ⟨t, fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
            fun w hw => h2 t w (Finset.mem_filter.mp ht).2 hw⟩
        · obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (univ.filter fun u => inl u ∈ T) id
            (by obtain ⟨u, hu⟩ := hex; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.resolve_right fun h => htop ⟨u, h⟩⟩⟩)
          exact ⟨t, fun u hu => absurd ⟨u, hu⟩ htop, fun w hw => hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
      obtain ⟨t, ht1, ht2⟩ := ht
      refine ⟨_, h5, Or.inr ⟨t, ?_⟩⟩
      rintro (w | ⟨i', _ | u⟩) hx
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hmem w (Or.inl hx), ht2 w hx⟩))
      · obtain rfl := h1 _ _ hx; exact absurd hx hn
      · obtain rfl := h1 _ _ hx
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hmem u (Or.inr hx), ht1 u hx⟩, rfl⟩)

/-- Stage `j`: faces of the stage complex joined with flags of cells of higher dimension. -/
def W {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m)))
    (s : Finset (Fin m ⊕ Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ, inr σ ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card) ∧ Chain (fun σ => inr σ ∈ s) ∧
    ((∀ u, inl u ∉ s) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ, inr σ ∈ s → τ ⊆ σ) ∧ univ.filter (fun u => inl u ∈ s) ∈ c τ)

def vv {N m : ℕ} (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) (u : Fin m) : Prop :=
  inl u ∈ s ∨ ∃ σ, inr (σ, some u) ∈ s

/-- The big complex: the cone over the whole collar. -/
def Zb {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m)))
    (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop :=
  s.Nonempty ∧ (∀ σ x, inr (σ, x) ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card) ∧ (∀ σ u, inr (σ, some u) ∈ s → σ.card = j + 2) ∧
    (∀ σ x σ' y, inr (σ, x) ∈ s → inr (σ', y) ∈ s → σ ⊆ σ' ∨ σ' ⊆ σ) ∧
    (∀ σ u w, inr (σ, some u) ∈ s → inl w ∈ s → u ≤ w) ∧
    ((∀ u, ¬ vv s u) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ x, inr (σ, x) ∈ s → τ ⊆ σ) ∧ univ.filter (vv s) ∈ c τ)

def Good {N : ℕ} (F : Finset (Finset (Fin N))) (j : ℕ) {m : ℕ} (c : Finset (Fin N) → Finset (Finset (Fin m))) : Prop :=
  ∀ τ ∈ F, τ.card ≤ j + 1 → (c τ).Nonempty ∧ IsSimpComplex (c τ)

lemma Zb_down {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c) :
    ∀ s t, Zb F j c s → t ⊆ s → t.Nonempty → Zb F j c t := by
  rintro s t ⟨_, h1, h2, h3, h4, h5⟩ hts ht
  refine ⟨ht, fun σ x h => h1 σ x (hts h), fun σ u h => h2 σ u (hts h), fun σ x σ' y h h' => h3 σ x σ' y (hts h) (hts h'),
    fun σ u w h h' => h4 σ u w (hts h) (hts h'), ?_⟩
  have hv : ∀ u, vv t u → vv s u := fun u hu => hu.imp (fun h => hts h) fun ⟨σ, h⟩ => ⟨σ, hts h⟩
  by_cases he : ∀ u, ¬ vv t u
  · exact Or.inl he
  push Not at he
  obtain ⟨u, hu⟩ := he
  obtain ⟨τ, hτ, hτc, h6, h7⟩ := h5.resolve_left fun h => h u (hv u hu)
  refine Or.inr ⟨τ, hτ, hτc, fun σ x h => h6 σ x (hts h), ((hc τ hτ hτc).2 _ h7).2 _ ?_ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv w (Finset.mem_filter.mp hw).2⟩

def Top {N m : ℕ} (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop := ∃ σ u, inr (σ, some u) ∈ s

def Apx {N m : ℕ} (j : ℕ) (s : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))) : Prop :=
  (∃ σ : Finset (Fin N), σ.card = j + 2 ∧ inr (σ, none) ∈ s) ∧ ∃ w, inl w ∈ s

lemma filter_vv_congr {N m : ℕ} {s t : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m))} (h : ∀ u, vv s u ↔ vv t u) :
    univ.filter (vv s) = univ.filter (vv t) := by
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem remove_top {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zb F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Top s) := by
  let T : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Fin m) := fun s => univ.filter fun u => ∃ σ, inr (σ, some u) ∈ s
  have hT : ∀ s u, u ∈ T s ↔ ∃ σ, inr (σ, some u) ∈ s := fun s u => by simp [T]
  have hTi : ∀ s w, T (insert (inl w) s) = T s := fun s w => by ext u; rw [hT, hT]; simp
  have hTe : ∀ s w, T (s.erase (inl w)) = T s := fun s w => by ext u; rw [hT, hT]; simp
  let x : (WithBot (Fin m))ᵒᵈ → Fin m ⊕ Finset (Fin N) × Option (Fin m) := fun k =>
    match OrderDual.ofDual k with
    | ⊥ => inr (∅, none)
    | (t : Fin m) => inl t
  have hx : ∀ s, Top s → ∃ t ∈ T s, (∀ u ∈ T s, u ≤ t) ∧ x (OrderDual.toDual (T s).max) = inl t := by
    rintro s ⟨σ, u, hu⟩
    obtain ⟨t, ht⟩ := Finset.max_of_mem ((hT s u).mpr ⟨σ, hu⟩)
    exact ⟨t, Finset.mem_of_max ht, fun w hw => Finset.le_max_of_eq hw ht, by rw [ht]; rfl⟩
  refine matchP hcol (fun s => OrderDual.toDual (T s).max) x (fun s h => h.1) (Zb_down hc) ?_ ?_ ?_
  · rintro s s' _ ⟨σ, u, hu⟩ _ hss
    exact ⟨⟨σ, u, hss.1 hu⟩, OrderDual.toDual_le_toDual.mpr (Finset.max_mono fun w hw => by
      obtain ⟨σ, h⟩ := (hT s w).mp hw; exact (hT s' w).mpr ⟨σ, hss.1 h⟩)⟩
  · rintro s ⟨h0, h1, h2, h3, h4, h5⟩ htop
    obtain ⟨t, ht, hmax, hxt⟩ := hx s htop
    simp only [hxt]
    obtain ⟨σt, hσt⟩ := (hT s t).mp ht
    have hvv : ∀ u, vv (insert (inl t) s) u ↔ vv s u := by
      intro u; unfold vv
      constructor
      · rintro (h | ⟨σ, h⟩)
        · rcases Finset.mem_insert.mp h with h | h
          · rw [Sum.inl.inj h]; exact Or.inr ⟨σt, hσt⟩
          · exact Or.inl h
        · exact Or.inr ⟨σ, by simpa using h⟩
      · exact fun h => h.imp (fun h => Finset.mem_insert_of_mem h) fun ⟨σ, h⟩ => ⟨σ, Finset.mem_insert_of_mem h⟩
    refine ⟨⟨Finset.insert_nonempty _ _, fun σ x h => h1 σ x (by simpa using h), fun σ u h => h2 σ u (by simpa using h),
      fun σ x σ' y h h' => h3 σ x σ' y (by simpa using h) (by simpa using h'), ?_, ?_⟩, ?_, by rw [hTi]⟩
    · intro σ u w hu hw
      have hu' : inr (σ, some u) ∈ s := by simpa using hu
      rcases Finset.mem_insert.mp hw with h | h
      · rw [Sum.inl.inj h]; exact hmax u ((hT s u).mpr ⟨σ, hu'⟩)
      · exact h4 σ u w hu' h
    · rw [filter_vv_congr hvv]
      refine h5.imp (fun h u => by rw [hvv]; exact h u) ?_
      rintro ⟨τ, a, b, d, e⟩; exact ⟨τ, a, b, fun σ x h => d σ x (by simpa using h), e⟩
    · obtain ⟨σ, u, hu⟩ := htop; exact ⟨σ, u, Finset.mem_insert_of_mem hu⟩
  · intro s _ htop
    obtain ⟨t, ht, hmax, hxt⟩ := hx s htop
    simp only [hxt]
    obtain ⟨σ, u, hu⟩ := htop
    have : inr (σ, some u) ∈ s.erase (inl t) := Finset.mem_erase.mpr ⟨by simp, hu⟩
    exact ⟨⟨σ, u, this⟩, ⟨_, this⟩, by rw [hTe]⟩

theorem remove_apx {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))} (hc : Good F j c)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zb F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Apx j s) := by
  let B : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Fin m) := fun s => univ.filter fun u => inl u ∈ s
  have hB : ∀ s u, u ∈ B s ↔ inl u ∈ s := fun s u => by simp [B]
  let A : Finset (Fin m ⊕ Finset (Fin N) × Option (Fin m)) → Finset (Finset (Fin N)) := fun s =>
    univ.filter fun σ => σ.card = j + 2 ∧ inr (σ, none) ∈ s
  have hA : ∀ s σ, σ ∈ A s ↔ σ.card = j + 2 ∧ inr (σ, none) ∈ s := fun s σ => by simp [A]
  have hA1 : ∀ s, Zb F j c s → ∀ σ, σ.card = j + 2 → inr (σ, none) ∈ s → A s = {σ} := by
    rintro s ⟨_, _, _, h3, _⟩ σ hσ hs
    ext σ'; rw [hA, Finset.mem_singleton]
    constructor
    · rintro ⟨h, h'⟩
      rcases h3 _ _ _ _ h' hs with h6 | h6
      · exact Finset.eq_of_subset_of_card_le h6 (by omega)
      · exact (Finset.eq_of_subset_of_card_le h6 (by omega)).symm
    · rintro rfl; exact ⟨hσ, hs⟩
  let x : Finset (Fin N) × WithTop (Fin m) → Fin m ⊕ Finset (Fin N) × Option (Fin m) := fun k =>
    match k.2 with
    | ⊤ => inr (∅, none)
    | (t : Fin m) => inr (k.1, some t)
  have hx : ∀ s, Zb F j c s → Apx j s → ∃ σ : Finset (Fin N), ∃ t, σ.card = j + 2 ∧ inr (σ, none) ∈ s ∧ t ∈ B s ∧ (∀ u ∈ B s, t ≤ u) ∧
      x ((A s).sup id, (B s).min) = inr (σ, some t) := by
    rintro s hs ⟨⟨σ, hσ, h⟩, w, hw⟩
    obtain ⟨t, ht⟩ := Finset.min_of_mem ((hB s w).mpr hw)
    refine ⟨σ, t, hσ, h, Finset.mem_of_min ht, fun w hw => Finset.min_le_of_eq hw ht, ?_⟩
    rw [ht, hA1 s hs σ hσ h, Finset.sup_singleton]; rfl
  refine matchP hcol (fun s => ((A s).sup id, (B s).min)) x (fun s h => h.1) (Zb_down hc) ?_ ?_ ?_
  · rintro s s' hs ⟨⟨σ, hσ, h⟩, w, hw⟩ hs' hss
    refine ⟨⟨⟨σ, hσ, hss.1 h⟩, w, hss.1 hw⟩, ?_⟩
    simp only [hA1 s hs σ hσ h, hA1 s' hs' σ hσ (hss.1 h)]
    exact Prod.mk_le_mk.mpr ⟨le_rfl, Finset.min_mono fun u hu => (hB s' u).mpr (hss.1 ((hB s u).mp hu))⟩
  · rintro s hs hap
    obtain ⟨σ, t, hσ, hn, ht, hmin, hxt⟩ := hx s hs hap
    simp only [hxt]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have ht' := (hB s t).mp ht
    have hvv : ∀ u, vv (insert (inr (σ, some t)) s) u ↔ vv s u := by
      intro u; unfold vv
      constructor
      · rintro (h | ⟨σ', h⟩)
        · exact Or.inl (by simpa using h)
        · rcases Finset.mem_insert.mp h with h | h
          · have : u = t := by simpa using (congrArg (fun p => p) (Sum.inr.inj h) |> Prod.mk.inj).2
            rw [this]; exact Or.inl ht'
          · exact Or.inr ⟨σ', h⟩
      · exact fun h => h.imp (fun h => Finset.mem_insert_of_mem h) fun ⟨σ, h⟩ => ⟨σ, Finset.mem_insert_of_mem h⟩
    have key : ∀ σ' y, inr (σ', y) ∈ insert (inr (σ, some t)) s → ∃ y', inr (σ', y') ∈ s := by
      intro σ' y h
      rcases Finset.mem_insert.mp h with h | h
      · rw [(Prod.mk.inj (Sum.inr.inj h)).1]; exact ⟨_, hn⟩
      · exact ⟨y, h⟩
    refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro σ' y h; obtain ⟨y', h'⟩ := key σ' y h; exact h1 _ _ h'
    · intro σ' u h
      rcases Finset.mem_insert.mp h with h | h
      · rw [(Prod.mk.inj (Sum.inr.inj h)).1]; exact hσ
      · exact h2 _ _ h
    · intro σ' y σ'' y' h h'
      obtain ⟨_, h⟩ := key _ _ h; obtain ⟨_, h'⟩ := key _ _ h'; exact h3 _ _ _ _ h h'
    · intro σ' u w h hw
      have hw' : inl w ∈ s := by simpa using hw
      rcases Finset.mem_insert.mp h with h | h
      · rw [Option.some.inj (Prod.mk.inj (Sum.inr.inj h)).2]; exact hmin w ((hB s w).mpr hw')
      · exact h4 _ _ _ h hw'
    · rw [filter_vv_congr hvv]
      refine h5.imp (fun h u => by rw [hvv]; exact h u) ?_
      rintro ⟨τ, a, b, d, e⟩; exact ⟨τ, a, b, fun σ' y h => by obtain ⟨_, h⟩ := key _ _ h; exact d _ _ h, e⟩
    · obtain ⟨_, w, hw⟩ := hap; exact ⟨⟨σ, hσ, Finset.mem_insert_of_mem hn⟩, w, Finset.mem_insert_of_mem hw⟩
    · congr 1
      · congr 1; ext σ'; rw [hA, hA]; simp
      · congr 1; ext u; rw [hB, hB]; simp
  · rintro s hs hap
    obtain ⟨σ, t, hσ, hn, ht, hmin, hxt⟩ := hx s hs hap
    simp only [hxt]
    have h1 : inr (σ, none) ∈ s.erase (inr (σ, some t)) := Finset.mem_erase.mpr ⟨by simp, hn⟩
    refine ⟨⟨⟨σ, hσ, h1⟩, t, Finset.mem_erase.mpr ⟨by simp, (hB s t).mp ht⟩⟩, ⟨_, h1⟩, ?_⟩
    congr 1
    · congr 1; ext σ'; rw [hA, hA]; simp
    · congr 1; ext u; rw [hB, hB]; simp

theorem iso_low {N : ℕ} {F : Finset (Finset (Fin N))} {j m : ℕ} {c : Finset (Fin N) → Finset (Finset (Fin m))}
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter (W F j c)) ↔ P (univ.filter fun s => Zb F j c s ∧ ¬ Top s) := by
  let f : Fin m ⊕ Finset (Fin N) → Fin m ⊕ Finset (Fin N) × Option (Fin m) := Sum.map id fun σ => (σ, none)
  have f1 : ∀ s u, inl u ∈ image f s ↔ inl u ∈ s := fun s u => by simp [f]
  have f2 : ∀ s σ, inr (σ, none) ∈ image f s ↔ inr σ ∈ s := fun s σ => by simp [f]
  have f3 : ∀ s σ u, inr (σ, some u) ∉ image f s := fun s σ u => by simp [f]
  refine P_iso' hiso f (fun _ => True) (fun _ _ _ _ => trivial) ?_ ?_ ?_
  · rintro (a | a) (b | b) _ _ h <;> simp_all [f]
  · rintro t ⟨_, ht⟩ (u | ⟨σ, _ | u⟩) hb
    · exact ⟨inl u, trivial, rfl⟩
    · exact ⟨inr σ, trivial, rfl⟩
    · exact absurd ⟨σ, u, hb⟩ ht
  · intro s _
    have hv : ∀ u, vv (image f s) u ↔ inl u ∈ s := fun u => by
      unfold vv; rw [f1]; exact ⟨fun h => h.elim id fun ⟨σ, h⟩ => absurd h (f3 _ _ _), Or.inl⟩
    have hv' : univ.filter (vv (image f s)) = univ.filter (fun u => inl u ∈ s) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
    have key : ∀ σ x, inr (σ, x) ∈ image f s ↔ x = none ∧ inr σ ∈ s := by
      rintro σ (_ | u)
      · rw [f2]; simp
      · simp [f3]
    unfold W Zb Top Chain
    simp only [key, hv, hv', Finset.image_nonempty]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨⟨h0, fun σ x h => h1 σ h.2, by simp, fun σ x σ' y h h' => h2 _ _ h.2 h'.2, by simp, ?_⟩, by simp⟩
      exact h3.imp id fun ⟨τ, a, b, d, e⟩ => ⟨τ, a, b, fun σ x h => d σ h.2, e⟩
    · rintro ⟨⟨h0, h1, _, h2, _, h3⟩, _⟩
      refine ⟨h0, fun σ h => h1 σ none ⟨rfl, h⟩, fun σ σ' h h' => h2 σ none σ' none ⟨rfl, h⟩ ⟨rfl, h'⟩, ?_⟩
      exact h3.imp id fun ⟨τ, a, b, d, e⟩ => ⟨τ, a, b, fun σ h => d σ none ⟨rfl, h⟩, e⟩

/-! Part E: the upper stage -/

set_option maxHeartbeats 1000000 in
theorem iso_up {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {j m m' r : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} {c' : Finset (Fin N) → Finset (Finset (Fin m'))} (hc : Good F j c)
    (eC : Fin r ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r × Option (Fin m)) ≃ Fin m')
    (hC1 : ∀ σ ∈ F, σ.card ≤ j + 1 → c' σ = (c σ).image (image (eS ∘ inl)))
    (hC2 : ∀ i (T : Finset (Fin m ⊕ Fin r × Option (Fin m))), T.image eS ∈ c' (eC i).1 ↔
      T.Nonempty ∧ (∀ i' x, inr (i', x) ∈ T → i' = i) ∧ (∀ u w, inr (i, some u) ∈ T → inl w ∈ T → u ≤ w) ∧
      (inr (i, none) ∈ T → ∀ w, inl w ∉ T) ∧
      ((∀ u, ¬ (inl u ∈ T ∨ inr (i, some u) ∈ T)) ∨
        univ.filter (fun u => inl u ∈ T ∨ inr (i, some u) ∈ T) ∈
          ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter fun s => Zb F j c s ∧ ¬ Apx j s) ↔ P (univ.filter (W F (j + 1) c')) := by
  have heC : ∀ i, (eC i).1 ∈ F ∧ (eC i).1.card = j + 2 := fun i => Finset.mem_filter.mp (eC i).2
  let g : Fin m ⊕ Finset (Fin N) × Option (Fin m) → Fin m' ⊕ Finset (Fin N) := fun z => match z with
    | inl u => inl (eS (inl u))
    | inr (σ, x) => if h : σ ∈ F.filter (·.card = j + 2) then inl (eS (inr (eC.symm ⟨σ, h⟩, x))) else inr σ
  let vA : Fin m ⊕ Finset (Fin N) × Option (Fin m) → Prop := fun z => match z with
    | inl u => True
    | inr (σ, x) => σ ∈ F ∧ j + 2 ≤ σ.card ∧ (x ≠ none → σ.card = j + 2)
  have g1 : ∀ u, g (inl u) = inl (eS (inl u)) := fun u => rfl
  have g2 : ∀ i x, g (inr ((eC i).1, x)) = inl (eS (inr (i, x))) := by
    intro i x
    change (if h : (eC i).1 ∈ F.filter (·.card = j + 2) then _ else _) = _
    rw [dif_pos (eC i).2]
    have : eC.symm ⟨(eC i).1, (eC i).2⟩ = i := eC.symm_apply_apply i
    rw [this]
  have g3 : ∀ σ x, j + 3 ≤ σ.card → g (inr (σ, x)) = inr σ := by
    intro σ x h
    exact dif_neg fun h' => by have := (Finset.mem_filter.mp h').2; omega
  have hcase : ∀ σ x, vA (inr (σ, x)) → (∃ i, (eC i).1 = σ) ∨ (j + 3 ≤ σ.card ∧ x = none) := by
    rintro σ x ⟨h1, h2, h3⟩
    by_cases h : σ.card = j + 2
    · exact Or.inl ⟨eC.symm ⟨σ, Finset.mem_filter.mpr ⟨h1, h⟩⟩, by rw [Equiv.apply_symm_apply]⟩
    · exact Or.inr ⟨by omega, by by_contra hx; exact h (h3 hx)⟩
  have hinj : ∀ a b, vA a → vA b → g a = g b → a = b := by
    rintro (u | ⟨σ, x⟩) (w | ⟨σ', y⟩) ha hb hab
    · rw [g1, g1] at hab; exact congrArg inl (Sum.inl.inj (eS.injective (Sum.inl.inj hab)))
    · rcases hcase _ _ hb with ⟨i, rfl⟩ | ⟨h, rfl⟩
      · rw [g1, g2] at hab; exact absurd (eS.injective (Sum.inl.inj hab)) (by simp)
      · rw [g1, g3 _ _ h] at hab; exact absurd hab (by simp)
    · rcases hcase _ _ ha with ⟨i, rfl⟩ | ⟨h, rfl⟩
      · rw [g1, g2] at hab; exact absurd (eS.injective (Sum.inl.inj hab)) (by simp)
      · rw [g1, g3 _ _ h] at hab; exact absurd hab (by simp)
    · rcases hcase _ _ ha with ⟨i, rfl⟩ | ⟨h, rfl⟩ <;> rcases hcase _ _ hb with ⟨i', rfl⟩ | ⟨h', rfl⟩
      · rw [g2, g2] at hab
        have := Prod.mk.inj (Sum.inr.inj (eS.injective (Sum.inl.inj hab)))
        rw [this.1, this.2]
      · rw [g2, g3 _ _ h'] at hab; exact absurd hab (by simp)
      · rw [g2, g3 _ _ h] at hab; exact absurd hab (by simp)
      · rw [g3 _ _ h, g3 _ _ h'] at hab; rw [Sum.inr.inj hab]
  have hvi : ∀ i x, vA (inr ((eC i).1, x)) := fun i x => ⟨(heC i).1, (heC i).2.ge, fun _ => (heC i).2⟩
  refine P_iso' hiso g vA ?_ hinj ?_ ?_
  · rintro s ⟨⟨_, h1, h2, _⟩, _⟩ (u | ⟨σ, x⟩) ha
    · trivial
    · refine ⟨(h1 σ x ha).1, (h1 σ x ha).2, fun hx => ?_⟩
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.mp hx
      exact h2 σ u ha
  · rintro t ⟨_, h1, _⟩ (y | σ) hb
    · rcases h : eS.symm y with u | ⟨i, x⟩
      · exact ⟨inl u, trivial, by rw [g1, ← h, Equiv.apply_symm_apply]⟩
      · exact ⟨inr ((eC i).1, x), hvi i x, by rw [g2, ← h, Equiv.apply_symm_apply]⟩
    · obtain ⟨h2, h3⟩ := h1 σ hb
      exact ⟨inr (σ, none), ⟨h2, by omega, fun h => absurd rfl h⟩, g3 _ _ (by omega)⟩
  intro s hs
  have hm : ∀ a, vA a → (g a ∈ s.image g ↔ a ∈ s) := by
    intro a ha
    refine ⟨fun h => ?_, Finset.mem_image_of_mem g⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h
    exact hinj b a (hs b hb) ha hab ▸ hb
  have G1 : ∀ u, inl (eS (inl u)) ∈ s.image g ↔ inl u ∈ s := fun u => hm (inl u) trivial
  have G2 : ∀ i x, inl (eS (inr (i, x))) ∈ s.image g ↔ inr ((eC i).1, x) ∈ s := fun i x => by
    rw [← g2]; exact hm (inr ((eC i).1, x)) (hvi i x)
  have G3 : ∀ σ, inr σ ∈ s.image g ↔ inr (σ, none) ∈ s ∧ j + 3 ≤ σ.card := by
    intro σ
    constructor
    · intro h
      obtain ⟨(u | ⟨σ', x⟩), hb, hab⟩ := Finset.mem_image.mp h
      · exact absurd hab (by rw [g1]; simp)
      · rcases hcase _ _ (hs _ hb) with ⟨i, rfl⟩ | ⟨h', rfl⟩
        · exact absurd hab (by rw [g2]; simp)
        · rw [g3 _ _ h'] at hab; obtain rfl := Sum.inr.inj hab; exact ⟨hb, h'⟩
    · rintro ⟨h, h'⟩; rw [← g3 σ none h']; exact Finset.mem_image_of_mem g h
  let T : Finset (Fin m ⊕ Fin r × Option (Fin m)) := univ.filter fun z => inl (eS z) ∈ s.image g
  have T1 : ∀ u, inl u ∈ T ↔ inl u ∈ s := fun u => by rw [← G1]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have T2 : ∀ i x, inr (i, x) ∈ T ↔ inr ((eC i).1, x) ∈ s := fun i x => by
    rw [← G2]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : univ.filter (fun y => inl y ∈ s.image g) = T.image eS := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
    constructor
    · intro h; exact ⟨eS.symm y, by rwa [Equiv.apply_symm_apply], eS.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hLe : (∀ y, inl y ∉ s.image g) ↔ T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h z hz; exact h (eS z) (Finset.mem_filter.mp hz).2
    · intro h y hy; exact h (eS.symm y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩)
  have hlow : ∀ τ ∈ F, τ.card ≤ j + 1 → (T.image eS ∈ c' τ ↔ ∃ ρ ∈ c τ, T = ρ.image inl) := by
    intro τ hτ hτc
    rw [hC1 τ hτ hτc, Finset.mem_image]
    constructor
    · rintro ⟨ρ, hρ, h⟩
      refine ⟨ρ, hρ, Finset.image_injective eS.injective ?_⟩
      rw [← h, Finset.image_image]
    · rintro ⟨ρ, hρ, h⟩; exact ⟨ρ, hρ, by rw [h, Finset.image_image]⟩
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨h0.image g, fun σ h => ⟨(h1 σ none ((G3 σ).mp h).1).1, by have := ((G3 σ).mp h).2; omega⟩,
      fun σ σ' h h' => h3 _ _ _ _ ((G3 σ).mp h).1 ((G3 σ').mp h').1, ?_⟩
    rw [hLe, hL]
    by_cases hTe : T = ∅
    · exact Or.inl hTe
    right
    by_cases hsm : ∃ i x, inr ((eC i).1, x) ∈ s
    · obtain ⟨i, x, hx⟩ := hsm
      have hi : ∀ i' y, inr (i', y) ∈ T → i' = i := by
        intro i' y hy
        apply eC.injective; apply Subtype.ext
        rcases h3 _ _ _ _ ((T2 i' y).mp hy) hx with h | h
        · exact Finset.eq_of_subset_of_card_le h (by rw [(heC i).2, (heC i').2])
        · exact (Finset.eq_of_subset_of_card_le h (by rw [(heC i).2, (heC i').2])).symm
      have hvT : ∀ u, vv s u ↔ (inl u ∈ T ∨ inr (i, some u) ∈ T) := by
        intro u; rw [T1, T2]; unfold vv
        refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h⟩⟩
        rintro ⟨σ, h⟩
        have hh := hs _ h
        rcases hcase _ _ hh with ⟨i', rfl⟩ | ⟨_, h'⟩
        · rw [← hi i' _ ((T2 _ _).mpr h)]; exact h
        · exact absurd h' (by simp)
      refine ⟨(eC i).1, (heC i).1, (heC i).2.le, ?_, (hC2 i T).mpr ⟨Finset.nonempty_iff_ne_empty.mpr hTe, hi, ?_, ?_, ?_⟩⟩
      · intro σ hσ
        obtain ⟨h7, h8⟩ := (G3 σ).mp hσ
        rcases h3 _ _ _ _ hx h7 with h | h
        · exact h
        · have := Finset.card_le_card h; rw [(heC i).2] at this; omega
      · intro u w hu hw; exact h4 _ u w ((T2 _ _).mp hu) ((T1 w).mp hw)
      · intro hn w hw; exact h6 ⟨⟨_, (heC i).2, (T2 _ _).mp hn⟩, w, (T1 w).mp hw⟩
      · refine h5.imp (fun h u hu => h u ((hvT u).mpr hu)) ?_
        rintro ⟨τ, hτ, hτc, h7, h8⟩
        refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h7 _ _ hx), (hF τ hτ).1, hτc⟩, ?_⟩
        convert h8 using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
    · have hT3 : ∀ i x, inr (i, x) ∉ T := fun i x h => hsm ⟨i, x, (T2 i x).mp h⟩
      have hvT : ∀ u, vv s u ↔ inl u ∈ T := by
        intro u; rw [T1]; unfold vv
        refine ⟨fun h => h.elim id ?_, Or.inl⟩
        rintro ⟨σ, h⟩
        rcases hcase _ _ (hs _ h) with ⟨i', rfl⟩ | ⟨_, h'⟩
        · exact absurd ⟨i', _, h⟩ hsm
        · exact absurd h' (by simp)
      obtain ⟨(u | ⟨i, x⟩), hu⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      swap
      · exact absurd hu (hT3 i x)
      obtain ⟨τ, hτ, hτc, h7, h8⟩ := h5.resolve_left fun h => h u ((hvT u).mpr hu)
      refine ⟨τ, hτ, by omega, fun σ hσ => h7 _ _ ((G3 σ).mp hσ).1, (hlow τ hτ hτc).mpr ⟨_, h8, ?_⟩⟩
      ext z; rcases z with w | ⟨i, x⟩
      · simp [hvT]
      · simp [hT3]
  · rintro ⟨h0, h1, h2, h3⟩
    rw [hLe, hL] at h3
    have hsm : ∀ σ x, inr (σ, x) ∈ s → (∃ i, (eC i).1 = σ ∧ inr (i, x) ∈ T) ∨ (j + 3 ≤ σ.card ∧ x = none ∧ inr σ ∈ s.image g) := by
      intro σ x h
      rcases hcase _ _ (hs _ h) with ⟨i, rfl⟩ | ⟨h', rfl⟩
      · exact Or.inl ⟨i, rfl, (T2 i x).mpr h⟩
      · exact Or.inr ⟨h', rfl, (G3 σ).mpr ⟨h, h'⟩⟩
    have hs0 : s.Nonempty := Finset.image_nonempty.mp h0
    have hsF : ∀ σ x, inr (σ, x) ∈ s → σ ∈ F ∧ j + 2 ≤ σ.card := fun σ x h => ⟨(hs _ h).1, (hs _ h).2.1⟩
    have hsC : ∀ σ u, inr (σ, some u) ∈ s → σ.card = j + 2 := fun σ u h => (hs _ h).2.2 (by simp)
    -- the case without small cells
    have hno : (∀ i x, inr (i, x) ∉ T) → ((∀ u, inl u ∉ T) ∨ ∃ τ ∈ F, τ.card ≤ j + 1 ∧ (∀ σ, inr σ ∈ s.image g → τ ⊆ σ) ∧
        univ.filter (fun u => inl u ∈ T) ∈ c τ) → Zb F j c s ∧ ¬ Apx j s := by
      intro hT h
      have hbig : ∀ σ x, inr (σ, x) ∈ s → x = none ∧ inr σ ∈ s.image g := fun σ x h => by
        rcases hsm σ x h with ⟨i, _, h'⟩ | h'
        · exact absurd h' (hT _ _)
        · exact h'.2
      have hvT : ∀ u, vv s u ↔ inl u ∈ T := by
        intro u; rw [T1]; unfold vv
        exact ⟨fun h => h.elim id fun ⟨σ, h⟩ => absurd (hbig _ _ h).1 (by simp), Or.inl⟩
      refine ⟨⟨hs0, hsF, hsC, fun σ x σ' y h h' => h2 _ _ (hbig _ _ h).2 (hbig _ _ h').2,
        fun σ u w h => absurd (hbig _ _ h).1 (by simp), ?_⟩, ?_⟩
      · refine h.imp (fun h u hu => h u ((hvT u).mp hu)) ?_
        rintro ⟨τ, a, b, d, e⟩
        refine ⟨τ, a, b, fun σ x h => d σ (hbig _ _ h).2, ?_⟩
        convert e using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
      · rintro ⟨⟨σ, hσ, h⟩, _⟩
        have := ((G3 σ).mp (hbig _ _ h).2).2; omega
    rcases h3 with h3 | ⟨τ, hτ, hτc, h4, h5⟩
    · exact hno (fun i x h => by rw [h3] at h; simp at h) (Or.inl fun u h => by rw [h3] at h; simp at h)
    by_cases hτ1 : τ.card ≤ j + 1
    · obtain ⟨ρ, hρ, hTρ⟩ := (hlow τ hτ hτ1).mp h5
      refine hno (fun i x h => by rw [hTρ] at h; simp at h) (Or.inr ⟨τ, hτ, hτ1, h4, ?_⟩)
      convert hρ using 1
      ext u; rw [hTρ]; simp
    · obtain ⟨i, rfl⟩ : ∃ i, (eC i).1 = τ :=
        ⟨eC.symm ⟨τ, Finset.mem_filter.mpr ⟨hτ, by omega⟩⟩, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨_, h6, h7, h8, h9⟩ := (hC2 i T).mp h5
      have hsub : ∀ σ x, inr (σ, x) ∈ s → (σ = (eC i).1 ∧ inr (i, x) ∈ T) ∨ (x = none ∧ inr σ ∈ s.image g) := by
        intro σ x h
        rcases hsm σ x h with ⟨i', rfl, h'⟩ | h'
        · obtain rfl := h6 _ _ h'; exact Or.inl ⟨rfl, h'⟩
        · exact Or.inr h'.2
      have hvT : ∀ u, vv s u ↔ (inl u ∈ T ∨ inr (i, some u) ∈ T) := by
        intro u; rw [T1, T2]; unfold vv
        refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h⟩⟩
        rintro ⟨σ, h⟩
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨h', _⟩
        · exact h
        · exact absurd h' (by simp)
      have hle : ∀ σ x, inr (σ, x) ∈ s → (eC i).1 ⊆ σ := by
        intro σ x h
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨_, h'⟩
        · exact Finset.Subset.refl _
        · exact h4 σ h'
      refine ⟨⟨hs0, hsF, hsC, ?_, ?_, ?_⟩, ?_⟩
      · intro σ x σ' y h h'
        rcases hsub _ _ h with ⟨rfl, _⟩ | ⟨_, h10⟩
        · exact Or.inl (hle _ _ h')
        · rcases hsub _ _ h' with ⟨rfl, _⟩ | ⟨_, h11⟩
          · exact Or.inr (hle _ _ h)
          · exact h2 _ _ h10 h11
      · intro σ u w h hw
        rcases hsub _ _ h with ⟨_, h10⟩ | ⟨h', _⟩
        · exact h7 u w h10 ((T1 w).mpr hw)
        · exact absurd h' (by simp)
      · refine h9.imp (fun h u hu => h u ((hvT u).mp hu)) ?_
        intro h
        obtain ⟨τ', hτ', h10⟩ := Finset.mem_biUnion.mp h
        obtain ⟨h11, h12, h13⟩ := Finset.mem_filter.mp hτ'
        have h14 := Finset.mem_powerset.mp h11
        refine ⟨τ', (hF _ hτ).2 _ h14 h12, h13, fun σ x h => h14.trans (hle _ _ h), ?_⟩
        convert h10 using 1
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvT]
      · rintro ⟨⟨σ, hσ, h⟩, w, hw⟩
        rcases hsub _ _ h with ⟨_, h10⟩ | ⟨_, h10⟩
        · exact h8 h10 w ((T1 w).mpr hw)
        · have := ((G3 σ).mp h10).2; omega

/-! Part D: the bottom stage -/

def Zo {N : ℕ} (F : Finset (Finset (Fin N))) (s : Finset (Finset (Fin N) ⊕ Finset (Fin N))) : Prop :=
  s.Nonempty ∧ (∀ σ, inl σ ∈ s → σ ∈ F) ∧ Chain (fun σ => inl σ ∈ s) ∧ (∀ e, inr e ∈ s → e ∈ F ∧ e.card = 2) ∧
    (∀ e e', inr e ∈ s → inr e' ∈ s → e = e') ∧
    ∀ e σ, inr e ∈ s → inl σ ∈ s → e ⊆ σ ∨ ∃ h : e.Nonempty, σ = {e.min' h}

def Dg {N : ℕ} (s : Finset (Finset (Fin N) ⊕ Finset (Fin N))) : Prop :=
  ∃ e, ∃ h : e.Nonempty, e.card = 2 ∧ inl e ∈ s ∧ inl {e.min' h} ∈ s

lemma Zo_down {N : ℕ} {F : Finset (Finset (Fin N))} : ∀ s t, Zo F s → t ⊆ s → t.Nonempty → Zo F t := by
  rintro s t ⟨_, h1, h2, h3, h4, h5⟩ hts ht
  exact ⟨ht, fun σ h => h1 σ (hts h), fun σ σ' h h' => h2 σ σ' (hts h) (hts h'), fun e h => h3 e (hts h),
    fun e e' h h' => h4 e e' (hts h) (hts h'), fun e σ h h' => h5 e σ (hts h) (hts h')⟩

theorem remove_mid {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zo F)) ↔ P (univ.filter fun s => Zo F s ∧ ¬ ∃ e, inr e ∈ s) := by
  let E : Finset (Finset (Fin N) ⊕ Finset (Fin N)) → Finset (Finset (Fin N)) := fun s => univ.filter fun e => inr e ∈ s
  have hE : ∀ s e, e ∈ E s ↔ inr e ∈ s := fun s e => by simp [E]
  have hE1 : ∀ s, Zo F s → ∀ e, inr e ∈ s → (E s).sup id = e := by
    intro s hs e he
    have : E s = {e} := by
      ext e'; rw [hE, Finset.mem_singleton]
      exact ⟨fun h => hs.2.2.2.2.1 _ _ h he, fun h => h ▸ he⟩
    rw [this, Finset.sup_singleton]; rfl
  let x : Finset (Fin N) → Finset (Fin N) ⊕ Finset (Fin N) := fun e => if h : e.Nonempty then inl {e.min' h} else inl ∅
  refine matchP hcol (fun s => (E s).sup id) x (fun s h => h.1) Zo_down ?_ ?_ ?_
  · rintro s s' hs ⟨e, he⟩ hs' hss
    exact ⟨⟨e, hss.1 he⟩, by rw [hE1 s hs e he, hE1 s' hs' e (hss.1 he)]⟩
  · rintro s hs ⟨e, he⟩
    have hEe := hE1 s hs e he
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have hne := (hF e (h3 e he).1).1
    have hxe : x ((E s).sup id) = inl {e.min' hne} := by rw [hEe]; exact dif_pos hne
    simp only [hxe]
    have hcmp : ∀ σ, inl σ ∈ s → {e.min' hne} ⊆ σ := by
      intro σ hσ
      rcases h5 e σ he hσ with h | ⟨_, h⟩
      · exact Finset.singleton_subset_iff.mpr (h (Finset.min'_mem _ _))
      · rw [h]
    refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, fun e' h => h3 e' (by simpa using h),
      fun e' e'' h h' => h4 e' e'' (by simpa using h) (by simpa using h'), ?_⟩, ⟨e, Finset.mem_insert_of_mem he⟩, ?_⟩
    · intro σ h
      rcases Finset.mem_insert.mp h with h | h
      · rw [Sum.inl.inj h]
        exact (hF e (h3 e he).1).2 _ (Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)) (Finset.singleton_nonempty _)
      · exact h1 σ h
    · intro σ σ' h h'
      rcases Finset.mem_insert.mp h with h | h <;> rcases Finset.mem_insert.mp h' with h' | h'
      · rw [Sum.inl.inj h, Sum.inl.inj h']; exact Or.inl (Finset.Subset.refl _)
      · rw [Sum.inl.inj h]; exact Or.inl (hcmp σ' h')
      · rw [Sum.inl.inj h']; exact Or.inr (hcmp σ h)
      · exact h2 σ σ' h h'
    · intro e' σ h h'
      have he' : inr e' ∈ s := by simpa using h
      rcases Finset.mem_insert.mp h' with h' | h'
      · obtain rfl := h4 _ _ he' he
        exact Or.inr ⟨hne, Sum.inl.inj h'⟩
      · exact h5 e' σ he' h'
    · congr 1; ext1 e'; rw [hE, hE]; simp
  · rintro s hs ⟨e, he⟩
    have hEe := hE1 s hs e he
    have hne := (hF e (hs.2.2.2.1 e he).1).1
    have hxe : x ((E s).sup id) = inl {e.min' hne} := by rw [hEe]; exact dif_pos hne
    simp only [hxe]
    have : inr e ∈ s.erase (inl {e.min' hne}) := Finset.mem_erase.mpr ⟨by simp, he⟩
    exact ⟨⟨e, this⟩, ⟨_, this⟩, by congr 1; ext1 e'; rw [hE, hE]; simp⟩

theorem remove_diag {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hcol : Col P) :
    P (univ.filter (Zo F)) ↔ P (univ.filter fun s => Zo F s ∧ ¬ Dg s) := by
  let E : Finset (Finset (Fin N) ⊕ Finset (Fin N)) → Finset (Finset (Fin N)) := fun s => univ.filter fun e => e.card = 2 ∧ inl e ∈ s
  have hE : ∀ s e, e ∈ E s ↔ e.card = 2 ∧ inl e ∈ s := fun s e => by simp [E]
  have hE1 : ∀ s, Zo F s → ∀ e, e.card = 2 → inl e ∈ s → (E s).sup id = e := by
    intro s hs e hc he
    have : E s = {e} := by
      ext e'; rw [hE, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases hs.2.2.1 _ _ h' he with h6 | h6
        · exact Finset.eq_of_subset_of_card_le h6 (by omega)
        · exact (Finset.eq_of_subset_of_card_le h6 (by omega)).symm
      · rintro rfl; exact ⟨hc, he⟩
    rw [this, Finset.sup_singleton]; rfl
  refine matchP hcol (fun s => (E s).sup id) (fun e => inr e) (fun s h => h.1) Zo_down ?_ ?_ ?_
  · rintro s s' hs ⟨e, hne, hc, he, hm⟩ hs' hss
    exact ⟨⟨e, hne, hc, hss.1 he, hss.1 hm⟩, by rw [hE1 s hs e hc he, hE1 s' hs' e hc (hss.1 he)]⟩
  · rintro s hs ⟨e, hne, hc, he, hm⟩
    simp only [hE1 s hs e hc he]
    have hEe := hE1 s hs e hc he
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    have huniq : ∀ e', inr e' ∈ s → e' = e := by
      intro e' h
      rcases h5 e' e h he with h6 | ⟨h7, h6⟩
      · exact Finset.eq_of_subset_of_card_le h6 (by have := (h3 e' h).2; omega)
      · rw [h6, Finset.card_singleton] at hc; omega
    have hall : ∀ e', inr e' ∈ insert (inr e) s → e' = e := by
      intro e' h
      rcases Finset.mem_insert.mp h with h | h
      · exact Sum.inr.inj h
      · exact huniq e' h
    refine ⟨⟨Finset.insert_nonempty _ _, fun σ h => h1 σ (by simpa using h), fun σ σ' h h' => h2 σ σ' (by simpa using h) (by simpa using h'),
      fun e' h => by rw [hall e' h]; exact ⟨h1 e he, hc⟩, fun e' e'' h h' => (hall e' h).trans (hall e'' h').symm, ?_⟩,
      ⟨e, hne, hc, Finset.mem_insert_of_mem he, Finset.mem_insert_of_mem hm⟩, ?_⟩
    · intro e' σ h h'
      obtain rfl := hall e' h
      have hσ : inl σ ∈ s := by simpa using h'
      rcases h2 _ _ hσ he with h6 | h6
      · by_cases hσe : σ = e'
        · exact Or.inl hσe.symm.subset
        · right; refine ⟨hne, ?_⟩
          have hσne := (hF σ (h1 σ hσ)).1
          have hlt : σ.card < e'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h6, hσe⟩)
          have h7 : σ.card = 1 := by have := hσne.card_pos; omega
          rcases h2 _ _ hσ hm with h8 | h8
          · exact Finset.eq_of_subset_of_card_le h8 (by rw [h7, Finset.card_singleton])
          · exact (Finset.eq_of_subset_of_card_le h8 (by rw [h7, Finset.card_singleton])).symm
      · exact Or.inl h6
    · rw [← hEe]; congr 1; ext1 e'; rw [hE, hE]; simp
  · rintro s hs ⟨e, hne, hc, he, hm⟩
    simp only [hE1 s hs e hc he]
    have hEe := hE1 s hs e hc he
    have h1 : inl e ∈ s.erase (inr e) := Finset.mem_erase.mpr ⟨by simp, he⟩
    exact ⟨⟨e, hne, hc, h1, Finset.mem_erase.mpr ⟨by simp, hm⟩⟩, ⟨_, h1⟩,
      by rw [← hEe]; congr 1; ext1 e'; rw [hE, hE]; simp⟩

theorem mid_iff {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F)
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    P (univ.filter fun s => Zo F s ∧ ¬ Dg s) ↔ P (univ.filter (Sd F)) := by
  refine (remove_diag hF hcol).symm.trans ((remove_mid hF hcol).trans (Iff.symm ?_))
  refine P_iso' hiso inl (fun _ => True) (fun _ _ _ _ => trivial) (fun a b _ _ h => Sum.inl.inj h) ?_ ?_
  · rintro t ⟨_, ht⟩ (σ | e) hb
    · exact ⟨σ, trivial, rfl⟩
    · exact absurd ⟨e, hb⟩ ht
  · intro s _
    unfold Sd Zo Chain
    simp

/-! Part F: the bottom stage is the subdivided 1-skeleton with flags -/

def pth {A : Type} [DecidableEq A] (a b c d : A) : Finset (Finset A) := {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}}

set_option maxHeartbeats 1000000 in
lemma mem_pth {A : Type} [DecidableEq A] {a b c d : A} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (s : Finset A) : s ∈ pth a b c d ↔ s.Nonempty ∧ (∀ x ∈ s, x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      ¬ (a ∈ s ∧ c ∈ s) ∧ ¬ (b ∈ s ∧ d ∈ s) ∧ ¬ (a ∈ s ∧ d ∈ s) := by
  unfold pth
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
  · rintro ⟨h0, h, h7, h8, h9⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hs : ∀ t : Finset A, (a ∈ s ↔ a ∈ t) → (b ∈ s ↔ b ∈ t) → (c ∈ s ↔ c ∈ t) → (d ∈ s ↔ d ∈ t) →
        (∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d) → s = t := by
      intro t ha hb hc hd ht
      have key : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x ∈ s ↔ x ∈ t) := by
        intro x hx
        rcases hx with h | h | h | h <;> rw [h] <;> assumption
      ext x; exact ⟨fun hx => (key x (h x hx)).mp hx, fun hx => (key x (ht x hx)).mpr hx⟩
    have n1 := h1.symm; have n2 := h2.symm; have n3 := h3.symm; have n4 := h4.symm; have n5 := h5.symm; have n6 := h6.symm
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;> by_cases hd : d ∈ s
    all_goals try (first | exact (h7 ⟨by assumption, by assumption⟩).elim | exact (h8 ⟨by assumption, by assumption⟩).elim | exact (h9 ⟨by assumption, by assumption⟩).elim)
    · have := hs {a, b} (by simp [ha]) (by simp [hb]) (by simp [hc, n2, n4]) (by simp [hd, n3, n5]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
    · have := hs {a} (by simp [ha]) (by simp [hb, n1]) (by simp [hc, n2]) (by simp [hd, n3]) (by intro x hx; simp at hx; tauto)
      exact Or.inl this
    · have := hs {b, c} (by simp [ha, h1, h2]) (by simp [hb]) (by simp [hc]) (by simp [hd, n5, n6]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))
    · have := hs {b} (by simp [ha, h1]) (by simp [hb]) (by simp [hc, n4]) (by simp [hd, n5]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inl this)
    · have := hs {c, d} (by simp [ha, h2, h3]) (by simp [hb, h4, h5]) (by simp [hc]) (by simp [hd]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (this))))))
    · have := hs {c} (by simp [ha, h2]) (by simp [hb, h4]) (by simp [hc]) (by simp [hd, n6]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inl this))
    · have := hs {d} (by simp [ha, h3]) (by simp [hb, h5]) (by simp [hc, h6]) (by simp [hd]) (by intro x hx; simp at hx; tauto)
      exact Or.inr (Or.inr (Or.inr (Or.inl this)))
    · obtain ⟨x, hx⟩ := h0
      rcases h x hx with h | h | h | h <;> rw [h] at hx <;> contradiction

lemma two_minmax {N : ℕ} {e : Finset (Fin N)} (h : e.Nonempty) (hc : e.card = 2) :
    e.min' h ≠ e.max' h ∧ ∀ σ ⊆ e, σ.card = 1 → σ = {e.min' h} ∨ σ = {e.max' h} := by
  have hlt : e.min' h < e.max' h := Finset.min'_lt_max'_of_card e (by omega)
  refine ⟨hlt.ne, ?_⟩
  have he : ({e.min' h, e.max' h} : Finset (Fin N)) = e := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hlt.ne, hc])
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  intro σ hσ h1
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  have hx := hσ (Finset.mem_singleton_self x)
  rw [← he] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · exact Or.inl (congrArg _ hx)
  · exact Or.inr (congrArg _ hx)

def Qv {N : ℕ} (F : Finset (Finset (Fin N))) : Finset (Fin N) ⊕ Finset (Fin N) → Prop
  | inl σ => σ ∈ F ∧ σ.card ≤ 2
  | inr e => e ∈ F ∧ e.card = 2

set_option maxHeartbeats 1000000 in
theorem iso_base {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {m : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} (α : Finset (Fin N) ⊕ Finset (Fin N) → Fin m)
    (hα : ∀ p q, Qv F p → Qv F q → α p = α q → p = q)
    (hc1 : ∀ σ ∈ F, σ.card = 1 → c σ = {{α (inl σ)}})
    (hc2 : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 → c e = pth (α (inl {e.min' h})) (α (inr e)) (α (inl e)) (α (inl {e.max' h})))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) :
    P (univ.filter fun s => Zo F s ∧ ¬ Dg s) ↔ P (univ.filter (W F 1 c)) := by
  let g : Finset (Fin N) ⊕ Finset (Fin N) → Fin m ⊕ Finset (Fin N) := fun z => match z with
    | inl σ => if σ.card ≤ 2 then inl (α (inl σ)) else inr σ
    | inr e => inl (α (inr e))
  let vA : Finset (Fin N) ⊕ Finset (Fin N) → Prop := fun z => match z with
    | inl σ => σ ∈ F
    | inr e => e ∈ F ∧ e.card = 2
  have gQ : ∀ q, Qv F q → g q = inl (α q) := by
    rintro (σ | e) h
    · exact if_pos h.2
    · rfl
  have gB : ∀ σ, 3 ≤ σ.card → g (inl σ) = inr σ := fun σ h => if_neg (by omega)
  have hcase : ∀ q, vA q → Qv F q ∨ ∃ σ, q = inl σ ∧ 3 ≤ σ.card ∧ σ ∈ F := by
    rintro (σ | e) h
    · by_cases h2 : σ.card ≤ 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨σ, rfl, by omega, h⟩
    · exact Or.inl h
  have hQv : ∀ q, Qv F q → vA q := by
    rintro (σ | e) h
    · exact h.1
    · exact h
  have hsing : ∀ e ∈ F, ∀ x ∈ e, ({x} : Finset (Fin N)) ∈ F := fun e he x hx =>
    (hF e he).2 _ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
  have hinj : ∀ a b, vA a → vA b → g a = g b → a = b := by
    intro a b ha hb hab
    rcases hcase a ha with h | ⟨σ, rfl, h, _⟩ <;> rcases hcase b hb with h' | ⟨σ', rfl, h', _⟩
    · rw [gQ a h, gQ b h'] at hab; exact hα a b h h' (Sum.inl.inj hab)
    · rw [gQ a h, gB _ h'] at hab; exact absurd hab (by simp)
    · rw [gB _ h, gQ b h'] at hab; exact absurd hab (by simp)
    · rw [gB _ h, gB _ h'] at hab; rw [Sum.inr.inj hab]
  -- the vertices of the pieces
  have hpt : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 → Qv F (inl {e.min' h}) ∧ Qv F (inr e) ∧ Qv F (inl e) ∧ Qv F (inl {e.max' h}) := by
    intro e he h hc
    exact ⟨⟨hsing e he _ (Finset.min'_mem _ _), by simp⟩, ⟨he, hc⟩, ⟨he, hc.le⟩, ⟨hsing e he _ (Finset.max'_mem _ _), by simp⟩⟩
  have hmp : ∀ e (he : e ∈ F) (h : e.Nonempty) (hc : e.card = 2) (s : Finset (Fin m)), s ∈ c e ↔ s.Nonempty ∧
      (∀ x ∈ s, x = α (inl {e.min' h}) ∨ x = α (inr e) ∨ x = α (inl e) ∨ x = α (inl {e.max' h})) ∧
      ¬ (α (inl {e.min' h}) ∈ s ∧ α (inl e) ∈ s) ∧ ¬ (α (inr e) ∈ s ∧ α (inl {e.max' h}) ∈ s) ∧
      ¬ (α (inl {e.min' h}) ∈ s ∧ α (inl {e.max' h}) ∈ s) := by
    intro e he h hc s
    obtain ⟨q1, q2, q3, q4⟩ := hpt e he h hc
    have hmm := (two_minmax h hc).1
    have hcs : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ e := fun x hx => by rw [← hx, Finset.card_singleton] at hc; omega
    rw [hc2 e he h hc]
    refine mem_pth ?_ ?_ ?_ ?_ ?_ ?_ s
    · exact fun h => absurd (hα _ _ q1 q2 h) (by simp)
    · exact fun h => hcs _ (Sum.inl.inj (hα _ _ q1 q3 h))
    · exact fun h => hmm (Finset.singleton_injective (Sum.inl.inj (hα _ _ q1 q4 h)))
    · exact fun h => absurd (hα _ _ q2 q3 h) (by simp)
    · exact fun h => absurd (hα _ _ q2 q4 h) (by simp)
    · exact fun h => hcs _ (Sum.inl.inj (hα _ _ q3 q4 h)).symm
  have hcard : ∀ τ ∈ F, τ.card ≤ 1 + 1 → τ.card = 1 ∨ τ.card = 2 := fun τ hτ h => by
    have := (hF τ hτ).1.card_pos; omega
  refine P_iso' hiso g vA ?_ hinj ?_ ?_
  · rintro s ⟨⟨_, h1, _, h2, _⟩, _⟩ (σ | e) ha
    · exact h1 σ ha
    · exact h2 e ha
  · rintro t ⟨_, h1, _, h3⟩ (y | σ) hb
    · obtain ⟨τ, hτ, hτc, _, h5⟩ := h3.resolve_left fun h => h y hb
      have hy : y ∈ univ.filter (fun u => inl u ∈ t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      suffices ∃ q, Qv F q ∧ y = α q by
        obtain ⟨q, hq, rfl⟩ := this; exact ⟨q, hQv q hq, gQ q hq⟩
      rcases hcard τ hτ hτc with hc | hc
      · rw [hc1 τ hτ hc, Finset.mem_singleton] at h5
        rw [h5, Finset.mem_singleton] at hy
        exact ⟨inl τ, ⟨hτ, by omega⟩, hy⟩
      · have hne := (hF τ hτ).1
        obtain ⟨q1, q2, q3, q4⟩ := hpt τ hτ hne hc
        rcases ((hmp τ hτ hne hc _).mp h5).2.1 y hy with h | h | h | h
        · exact ⟨_, q1, h⟩
        · exact ⟨_, q2, h⟩
        · exact ⟨_, q3, h⟩
        · exact ⟨_, q4, h⟩
    · exact ⟨inl σ, (h1 σ hb).1, gB σ (h1 σ hb).2⟩
  intro s hs
  have hm : ∀ a, vA a → (g a ∈ s.image g ↔ a ∈ s) := by
    intro a ha
    refine ⟨fun h => ?_, Finset.mem_image_of_mem g⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h
    exact hinj b a (hs b hb) ha hab ▸ hb
  have G1 : ∀ q, Qv F q → (α q ∈ univ.filter (fun u => inl u ∈ s.image g) ↔ q ∈ s) := by
    intro q hq
    rw [Finset.mem_filter, ← gQ q hq, hm q (hQv q hq)]; simp
  have G2 : ∀ y, inl y ∈ s.image g → ∃ q, Qv F q ∧ q ∈ s ∧ y = α q := by
    intro y hy
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hy
    rcases hcase q (hs q hq) with h' | ⟨σ, rfl, h', _⟩
    · rw [gQ q h'] at h; exact ⟨q, h', hq, (Sum.inl.inj h).symm⟩
    · rw [gB σ h'] at h; exact absurd h (by simp)
  have G3 : ∀ σ, inr σ ∈ s.image g ↔ inl σ ∈ s ∧ 3 ≤ σ.card := by
    intro σ
    constructor
    · intro hy
      obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hy
      rcases hcase q (hs q hq) with h' | ⟨σ', rfl, h', _⟩
      · rw [gQ q h'] at h; exact absurd h (by simp)
      · rw [gB σ' h'] at h; obtain rfl := Sum.inr.inj h; exact ⟨hq, h'⟩
    · rintro ⟨h, h'⟩; rw [← gB σ h']; exact Finset.mem_image_of_mem g h
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨h0.image g, fun σ h => ⟨h1 σ ((G3 σ).mp h).1, ((G3 σ).mp h).2⟩,
      fun σ σ' h h' => h2 _ _ ((G3 σ).mp h).1 ((G3 σ').mp h').1, ?_⟩
    by_cases hemp : ∀ u, inl u ∉ s.image g
    · exact Or.inl hemp
    right
    push Not at hemp
    obtain ⟨y0, hy0⟩ := hemp
    have hne0 : (univ.filter fun u => inl u ∈ s.image g).Nonempty := ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
    by_cases hex : ∃ e, e ∈ F ∧ e.card = 2 ∧ (inr e ∈ s ∨ inl e ∈ s)
    · obtain ⟨e, he, hc, hes⟩ := hex
      have hne := (hF e he).1
      obtain ⟨q1, q2, q3, q4⟩ := hpt e he hne hc
      have hmm := two_minmax hne hc
      have hbig : ∀ σ, inl σ ∈ s → 2 ≤ σ.card → e ⊆ σ := by
        intro σ hσ h
        rcases hes with hes | hes
        · rcases h5 e σ hes hσ with h7 | ⟨_, h7⟩
          · exact h7
          · rw [h7, Finset.card_singleton] at h; omega
        · rcases h2 _ _ hes hσ with h7 | h7
          · exact h7
          · exact (Finset.eq_of_subset_of_card_le h7 (by omega)).symm.subset
      refine ⟨e, he, hc.le, fun σ h => hbig σ ((G3 σ).mp h).1 (by have := ((G3 σ).mp h).2; omega), (hmp e he hne hc _).mpr ⟨hne0, ?_, ?_, ?_, ?_⟩⟩
      · intro y hy
        obtain ⟨q, hq, hqs, rfl⟩ := G2 y (Finset.mem_filter.mp hy).2
        rcases q with σ | e'
        · obtain ⟨hσF, hσc⟩ := hq
          rcases hcard σ hσF hσc with h | h
          · rcases hes with hes | hes
            · rcases h5 e σ hes hqs with h7 | ⟨_, h7⟩
              · have := Finset.card_le_card h7; omega
              · exact Or.inl (by rw [h7])
            · have h8 : σ ⊆ e := by
                rcases h2 _ _ hes hqs with h7 | h7
                · have := Finset.card_le_card h7; omega
                · exact h7
              rcases hmm.2 σ h8 h with h9 | h9
              · exact Or.inl (by rw [h9])
              · exact Or.inr (Or.inr (Or.inr (by rw [h9])))
          · have := Finset.eq_of_subset_of_card_le (hbig σ hqs h.ge) (by omega)
            exact Or.inr (Or.inr (Or.inl (by rw [this])))
        · right; left
          rcases hes with hes | hes
          · rw [h4 _ _ hqs hes]
          · rcases h5 e' e hqs hes with h7 | ⟨_, h7⟩
            · rw [Finset.eq_of_subset_of_card_le h7 (by rw [hc, hq.2])]
            · rw [h7, Finset.card_singleton] at hc; omega
      · rw [G1 _ q1, G1 _ q3]; rintro ⟨h, h'⟩; exact h6 ⟨e, hne, hc, h', h⟩
      · rw [G1 _ q2, G1 _ q4]; rintro ⟨h, h'⟩
        rcases h5 _ _ h h' with h7 | ⟨_, h7⟩
        · have := Finset.card_le_card h7; rw [hc, Finset.card_singleton] at this; omega
        · exact hmm.1 (Finset.singleton_injective h7).symm
      · rw [G1 _ q1, G1 _ q4]; rintro ⟨h, h'⟩
        rcases h2 _ _ h h' with h7 | h7
        · exact hmm.1 (Finset.mem_singleton.mp (h7 (Finset.mem_singleton_self _)))
        · exact hmm.1 (Finset.mem_singleton.mp (h7 (Finset.mem_singleton_self _))).symm
    · have hone : ∀ q, Qv F q → q ∈ s → ∃ σ, q = inl σ ∧ σ ∈ F ∧ σ.card = 1 := by
        rintro (σ | e) hq hqs
        · rcases hcard σ hq.1 hq.2 with h | h
          · exact ⟨σ, rfl, hq.1, h⟩
          · exact absurd ⟨σ, hq.1, h, Or.inr hqs⟩ hex
        · exact absurd ⟨e, hq.1, hq.2, Or.inl hqs⟩ hex
      obtain ⟨q, hq, hqs, rfl⟩ := G2 y0 hy0
      obtain ⟨σ, rfl, hσF, hσc⟩ := hone q hq hqs
      refine ⟨σ, hσF, by omega, ?_, ?_⟩
      · intro σ' h
        obtain ⟨h7, h8⟩ := (G3 σ').mp h
        rcases h2 _ _ hqs h7 with h9 | h9
        · exact h9
        · have := Finset.card_le_card h9; omega
      · rw [hc1 σ hσF hσc, Finset.mem_singleton]
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(G1 _ hq).mpr hqs, ?_⟩
        intro y hy
        obtain ⟨q', hq', hqs', rfl⟩ := G2 y (Finset.mem_filter.mp hy).2
        obtain ⟨σ', rfl, _, hσc'⟩ := hone q' hq' hqs'
        rcases h2 _ _ hqs hqs' with h9 | h9
        · rw [Finset.eq_of_subset_of_card_le h9 (by omega)]
        · rw [Finset.eq_of_subset_of_card_le h9 (by omega)]
  · rintro ⟨h0, h1, h2, h3⟩
    have hs0 : s.Nonempty := Finset.image_nonempty.mp h0
    have hsF : ∀ σ, inl σ ∈ s → σ ∈ F := fun σ h => hs _ h
    have hsE : ∀ e, inr e ∈ s → e ∈ F ∧ e.card = 2 := fun e h => hs _ h
    have hflag : ∀ σ, inl σ ∈ s → 3 ≤ σ.card → inr σ ∈ s.image g := fun σ h h' => (G3 σ).mpr ⟨h, h'⟩
    -- all low vertices lie on one path
    have main : ∀ (τ : Finset (Fin N)), (∀ σ, inr σ ∈ s.image g → τ ⊆ σ) → (∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ ⊆ τ) →
        (∀ σ σ', inl σ ∈ s → inl σ' ∈ s → σ.card ≤ 2 → σ'.card ≤ 2 → σ ⊆ σ' ∨ σ' ⊆ σ) → (∀ e, inr e ∈ s → e = τ) →
        (∀ e σ, inr e ∈ s → inl σ ∈ s → σ.card ≤ 2 → e ⊆ σ ∨ ∃ h : e.Nonempty, σ = {e.min' h}) → ¬ Dg s → Zo F s ∧ ¬ Dg s := by
      intro τ a1 a2 a3 a4 a5 a6
      refine ⟨⟨hs0, hsF, ?_, hsE, fun e e' h h' => (a4 e h).trans (a4 e' h').symm, ?_⟩, a6⟩
      · intro σ σ' h h'
        by_cases hc : σ.card ≤ 2 <;> by_cases hc' : σ'.card ≤ 2
        · exact a3 σ σ' h h' hc hc'
        · exact Or.inl ((a2 σ h hc).trans (a1 σ' (hflag σ' h' (by omega))))
        · exact Or.inr ((a2 σ' h' hc').trans (a1 σ (hflag σ h (by omega))))
        · exact h2 _ _ (hflag σ h (by omega)) (hflag σ' h' (by omega))
      · intro e σ h h'
        by_cases hc : σ.card ≤ 2
        · exact a5 e σ h h' hc
        · exact Or.inl (a4 e h ▸ a1 σ (hflag σ h' (by omega)))
    have hlowmem : ∀ q, Qv F q → q ∈ s → α q ∈ univ.filter (fun u => inl u ∈ s.image g) := fun q hq h => (G1 q hq).mpr h
    rcases h3 with h3 | ⟨τ, hτ, hτc, h4, h5⟩
    · have hno : ∀ q, Qv F q → q ∉ s := fun q hq h => h3 _ (Finset.mem_filter.mp (hlowmem q hq h)).2
      have hno1 : ∀ σ, inl σ ∈ s → ¬ σ.card ≤ 2 := fun σ h h' => hno (inl σ) ⟨hsF σ h, h'⟩ h
      have hno2 : ∀ e, inr e ∉ s := fun e h => hno (inr e) (hsE e h) h
      exact main ∅ (fun σ _ => Finset.empty_subset σ) (fun σ h h' => absurd h' (hno1 σ h)) (fun σ _ h _ h' => absurd h' (hno1 σ h))
        (fun e h => absurd h (hno2 e)) (fun e _ h => absurd h (hno2 e))
        (by rintro ⟨e, _, hc, h, _⟩; exact hno1 e h hc.le)
    rcases hcard τ hτ hτc with hc | hc
    · rw [hc1 τ hτ hc, Finset.mem_singleton] at h5
      have honly : ∀ q, Qv F q → q ∈ s → q = inl τ := by
        intro q hq h
        have := hlowmem q hq h
        rw [h5, Finset.mem_singleton] at this
        exact hα _ _ hq ⟨hτ, by omega⟩ this
      have ho1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ = τ := fun σ h h' => Sum.inl.inj (honly (inl σ) ⟨hsF σ h, h'⟩ h)
      have ho2 : ∀ e, inr e ∉ s := fun e h => absurd (honly (inr e) (hsE e h) h) (by simp)
      exact main τ h4 (fun σ h h' => (ho1 σ h h').subset) (fun σ σ' h h' a b => Or.inl (by rw [ho1 σ h a, ho1 σ' h' b]))
        (fun e h => absurd h (ho2 e)) (fun e _ h => absurd h (ho2 e))
        (by rintro ⟨e, _, hc', h, _⟩; have := ho1 e h hc'.le; rw [this] at hc'; omega)
    · have hne := (hF τ hτ).1
      obtain ⟨q1, q2, q3, q4⟩ := hpt τ hτ hne hc
      have hmm := two_minmax hne hc
      obtain ⟨_, b1, b2, b3, b4⟩ := (hmp τ hτ hne hc _).mp h5
      rw [G1 _ q1, G1 _ q3] at b2; rw [G1 _ q2, G1 _ q4] at b3; rw [G1 _ q1, G1 _ q4] at b4
      have honly : ∀ q, Qv F q → q ∈ s → q = inl {τ.min' hne} ∨ q = inr τ ∨ q = inl τ ∨ q = inl {τ.max' hne} := by
        intro q hq h
        rcases b1 _ (hlowmem q hq h) with h' | h' | h' | h'
        · exact Or.inl (hα _ _ hq q1 h')
        · exact Or.inr (Or.inl (hα _ _ hq q2 h'))
        · exact Or.inr (Or.inr (Or.inl (hα _ _ hq q3 h')))
        · exact Or.inr (Or.inr (Or.inr (hα _ _ hq q4 h')))
      have ho1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ = {τ.min' hne} ∨ σ = τ ∨ σ = {τ.max' hne} := by
        intro σ h h'
        rcases honly (inl σ) ⟨hsF σ h, h'⟩ h with a | a | a | a
        · exact Or.inl (Sum.inl.inj a)
        · exact absurd a (by simp)
        · exact Or.inr (Or.inl (Sum.inl.inj a))
        · exact Or.inr (Or.inr (Sum.inl.inj a))
      have ho2 : ∀ e, inr e ∈ s → e = τ := by
        intro e h
        rcases honly (inr e) (hsE e h) h with a | a | a | a
        · exact absurd a (by simp)
        · exact Sum.inr.inj a
        · exact absurd a (by simp)
        · exact absurd a (by simp)
      have hs1 : ∀ σ, inl σ ∈ s → σ.card ≤ 2 → σ ⊆ τ := by
        intro σ h h'
        rcases ho1 σ h h' with a | a | a
        · rw [a]; exact Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)
        · exact a.subset
        · rw [a]; exact Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _)
      refine main τ h4 hs1 ?_ ho2 ?_ ?_
      · intro σ σ' h h' a b
        rcases ho1 σ h a with d | d | d
        · rcases ho1 σ' h' b with d' | d' | d'
          · exact Or.inl (by rw [d, d'])
          · rw [d']; exact Or.inl (hs1 σ h a)
          · rw [d] at h; rw [d'] at h'; exact absurd ⟨h, h'⟩ b4
        · rw [d]; exact Or.inr (hs1 σ' h' b)
        · rcases ho1 σ' h' b with d' | d' | d'
          · rw [d] at h; rw [d'] at h'; exact absurd ⟨h', h⟩ b4
          · rw [d']; exact Or.inl (hs1 σ h a)
          · exact Or.inl (by rw [d, d'])
      · intro e σ h h' a
        obtain rfl := ho2 e h
        rcases ho1 σ h' a with d | d | d
        · exact Or.inr ⟨hne, d⟩
        · exact Or.inl d.symm.subset
        · rw [d] at h'; exact absurd ⟨h, h'⟩ b3
      · rintro ⟨e, he, hc', h, h'⟩
        rcases ho1 e h hc'.le with d | d | d
        · rw [d, Finset.card_singleton] at hc'; omega
        · subst d; exact b2 ⟨h', h⟩
        · rw [d, Finset.card_singleton] at hc'; omega

/-! Part G: induction over the stages -/

lemma isSimp_image {A B : Type} [DecidableEq A] [DecidableEq B] {K : Finset (Finset A)} (hK : IsSimpComplex K) (f : A → B) :
    IsSimpComplex (K.image (image f)) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨(hK s hs).1.image f, fun u hu hne => ?_⟩
  obtain ⟨s', hs', rfl⟩ := Finset.subset_image_iff.mp hu
  exact Finset.mem_image_of_mem _ ((hK s hs).2 s' hs' (Finset.image_nonempty.mp hne))

theorem stage {N : ℕ} {F : Finset (Finset (Fin N))} (hF : IsSimpComplex F) {j m m' r : ℕ}
    {c : Finset (Fin N) → Finset (Finset (Fin m))} {c' : Finset (Fin N) → Finset (Finset (Fin m'))} (hc : Good F j c)
    (eC : Fin r ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r × Option (Fin m)) ≃ Fin m')
    (hC1 : ∀ σ ∈ F, σ.card ≤ j + 1 → c' σ = (c σ).image (image (eS ∘ inl)))
    (hC2 : let S i := ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c
      let cc i := univ.filter fun s : Finset _ => s.Nonempty ∧
        (s ∈ (S i).image (image inl) ∨ ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image inl)
      ∀ i, c' (eC i).1 = (cc i).image (image eS))
    {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hiso : Iso P) (hcol : Col P) :
    Good F (j + 1) c' ∧ (P (univ.filter (W F (j + 1) c')) ↔ P (univ.filter (W F j c))) := by
  have heC : ∀ i, (eC i).1 ∈ F ∧ (eC i).1.card = j + 2 := fun i => Finset.mem_filter.mp (eC i).2
  have hτ : ∀ i, ∀ τ ∈ ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1), τ ∈ F ∧ τ.card ≤ j + 1 := by
    intro i τ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
    exact ⟨(hF _ (heC i).1).2 τ (Finset.mem_powerset.mp h1) h2, h3⟩
  have hS : ∀ i, IsSimpComplex (((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c) := by
    intro i s hs
    obtain ⟨τ, h1, h2⟩ := Finset.mem_biUnion.mp hs
    have h3 := (hc τ (hτ i τ h1).1 (hτ i τ h1).2).2 s h2
    exact ⟨h3.1, fun t ht hne => Finset.mem_biUnion.mpr ⟨τ, h1, h3.2 t ht hne⟩⟩
  have hSne : ∀ i, (((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion c).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := (hF _ (heC i).1).1
    have h1 : ({a} : Finset (Fin N)) ∈ ((eC i).1.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha), Finset.singleton_nonempty a, by simp⟩
    obtain ⟨s, hs⟩ := (hc _ (hτ i _ h1).1 (hτ i _ h1).2).1
    exact ⟨s, Finset.mem_biUnion.mpr ⟨_, h1, hs⟩⟩
  have hgood : Good F (j + 1) c' := by
    intro τ hτF hτc
    by_cases h : τ.card ≤ j + 1
    · rw [hC1 τ hτF h]
      exact ⟨(hc τ hτF h).1.image _, isSimp_image (hc τ hτF h).2 _⟩
    · obtain ⟨i, rfl⟩ : ∃ i, (eC i).1 = τ :=
        ⟨eC.symm ⟨τ, Finset.mem_filter.mpr ⟨hτF, by omega⟩⟩, by rw [Equiv.apply_symm_apply]⟩
      rw [hC2 i]
      constructor
      · obtain ⟨σ, hσ⟩ := hSne i
        exact Finset.Nonempty.image ⟨σ.image inl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hS i) σ hσ).1.image _,
          Or.inl (Finset.mem_image_of_mem _ hσ)⟩⟩ _
      · refine isSimp_image ?_ _
        intro s hs
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
        refine ⟨h1, fun t ht hne => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩⟩
        rcases h2 with h2 | ⟨σ, hσ, h2 | ⟨t', h2⟩⟩
        · exact Or.inl ((isSimp_image (hS i) inl s h2).2 t ht hne)
        · exact Or.inr ⟨σ, hσ, Or.inl (ht.trans h2)⟩
        · exact Or.inr ⟨σ, hσ, Or.inr ⟨t', ht.trans h2⟩⟩
  refine ⟨hgood, ?_⟩
  have hup := iso_up hF hc eC eS hC1 (by
    intro i T
    rw [← cc_iff (hS i) (hSne i) i T, hC2 i, Finset.mem_image]
    constructor
    · rintro ⟨T', hT', h⟩
      rw [← Finset.image_injective eS.injective h]; exact (Finset.mem_filter.mp hT').2
    · intro h; exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩) (P := P) hiso
  exact hup.symm.trans ((remove_apx hc hcol).symm.trans ((remove_top hc hcol).trans (iso_low hiso).symm))

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2

open OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H2 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1.H2
  intro ic N F hF m1 φ dom hφ c1 M C hbase hstep P hiso hcol hP
  obtain ⟨e1, _, hC1⟩ := hbase
  have hiso' : Iso P := hiso
  have hcol' : Col P := hcol
  have hF' : IsSimpComplex F := hF
  classical
  let α : Finset (Fin N) ⊕ Finset (Fin N) → Fin (M 1) := fun z =>
    if hN : Nonempty (Fin N) then
      match z with
      | inl σ => if h : σ.Nonempty ∧ σ.card = 1 then e1.symm (φ (inl (σ.min' h.1))) else e1.symm (φ (inr (σ, 1)))
      | inr e => e1.symm (φ (inr (e, 0)))
    else e1.symm (φ (inr (∅, 0)))
  have hα0 : ∀ e : Finset (Fin N), e.Nonempty → α (inr e) = e1.symm (φ (inr (e, 0))) := fun e h => dif_pos ⟨h.choose⟩
  have hα1 : ∀ σ : Finset (Fin N), ∀ h : σ.Nonempty, σ.card = 1 → α (inl σ) = e1.symm (φ (inl (σ.min' h))) := fun σ h h1 => by
    change (if hN : Nonempty (Fin N) then _ else _) = _
    rw [dif_pos ⟨h.choose⟩]; exact dif_pos ⟨h, h1⟩
  have hα2 : ∀ σ : Finset (Fin N), σ.Nonempty → σ.card = 2 → α (inl σ) = e1.symm (φ (inr (σ, 1))) := fun σ h h1 => by
    change (if hN : Nonempty (Fin N) then _ else _) = _
    rw [dif_pos ⟨h.choose⟩]; exact dif_neg (by omega)
  have hmin1 : ∀ σ : Finset (Fin N), ∀ h : σ.Nonempty, σ.card = 1 → {σ.min' h} = σ := by
    intro σ h h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp
  have hsg : ∀ x : Fin N, α (inl {x}) = e1.symm (φ (inl x)) := fun x => by
    rw [hα1 {x} (Finset.singleton_nonempty x) (Finset.card_singleton x)]; simp
  -- source label of a low vertex
  have hsrc : ∀ q, Qv F q → ∃ z, dom z ∧ α q = e1.symm (φ z) ∧
      ((∃ v, z = inl v ∧ q = inl {v}) ∨ (∃ e : Finset (Fin N), z = inr (e, 1) ∧ q = inl e) ∨ ∃ e, z = inr (e, 0) ∧ q = inr e) := by
    rintro (σ | e) hq
    · have hne := (hF' σ hq.1).1
      by_cases h1 : σ.card = 1
      · refine ⟨inl (σ.min' hne), ?_, hα1 σ hne h1, Or.inl ⟨_, rfl, by rw [hmin1 σ hne h1]⟩⟩
        change ({σ.min' hne} : Finset (Fin N)) ∈ F
        rw [hmin1 σ hne h1]; exact hq.1
      · have h2 : σ.card = 2 := by have := hne.card_pos; have := hq.2; omega
        exact ⟨inr (σ, 1), ⟨hq.1, h2⟩, hα2 σ hne h2, Or.inr (Or.inl ⟨σ, rfl, rfl⟩)⟩
    · exact ⟨inr (e, 0), hq, hα0 e (hF' e hq.1).1, Or.inr (Or.inr ⟨e, rfl, rfl⟩)⟩
  have hα : ∀ p q, Qv F p → Qv F q → α p = α q → p = q := by
    intro p q hp hq h
    obtain ⟨z, hz, h1, h2⟩ := hsrc p hp
    obtain ⟨w, hw, h3, h4⟩ := hsrc q hq
    rw [h1, h3] at h
    have hzw := hφ z w hz hw (e1.symm.injective h)
    subst hzw
    rcases h2 with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      rcases h4 with ⟨v', h5, rfl⟩ | ⟨e', h5, rfl⟩ | ⟨e', h5, rfl⟩
    · rw [Sum.inl.inj h5]
    · exact absurd h5 (by simp)
    · exact absurd h5 (by simp)
    · exact absurd h5 (by simp)
    · rw [(Prod.mk.inj (Sum.inr.inj h5)).1]
    · exact absurd (Prod.mk.inj (Sum.inr.inj h5)).2 (by decide)
    · exact absurd h5 (by simp)
    · exact absurd (Prod.mk.inj (Sum.inr.inj h5)).2 (by decide)
    · rw [(Prod.mk.inj (Sum.inr.inj h5)).1]
  have hC1' : ∀ σ, C 1 σ = (c1 σ).image (image e1.symm) := by
    intro σ; ext s; rw [hC1, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, by rw [Finset.image_image]; simp⟩
    · rintro ⟨t, ht, rfl⟩; rw [Finset.image_image]; simpa using ht
  have hc1 : ∀ σ ∈ F, σ.card = 1 → C 1 σ = {{α (inl σ)}} := by
    intro σ hσ h1
    have hne := (hF' σ hσ).1
    have h2 : c1 σ = {{φ (inl (σ.min' hne))}} := dif_pos ⟨hne, h1⟩
    rw [hC1', h2, hα1 σ hne h1]; simp
  have hc2 : ∀ e ∈ F, ∀ h : e.Nonempty, e.card = 2 →
      C 1 e = pth (α (inl {e.min' h})) (α (inr e)) (α (inl e)) (α (inl {e.max' h})) := by
    intro e he hne h2
    have h3 : c1 e = pth (φ (inl (e.min' hne))) (φ (inr (e, 0))) (φ (inr (e, 1))) (φ (inl (e.max' hne))) := by
      refine (dif_neg (by omega)).trans ((dif_pos ⟨hne, h2⟩).trans ?_)
      rfl
    rw [hC1', h3, hsg, hsg, hα0 e hne, hα2 e hne h2]
    unfold pth
    simp only [Finset.image_insert, Finset.image_singleton]
  have hG1 : Good F 1 (C 1) := by
    intro τ hτ hτc
    have hne := (hF' τ hτ).1
    by_cases h1 : τ.card = 1
    · rw [hc1 τ hτ h1]
      refine ⟨Finset.singleton_nonempty _, ?_⟩
      intro s hs
      rw [Finset.mem_singleton] at hs; subst hs
      exact ⟨Finset.singleton_nonempty _, fun t ht htn => Finset.mem_singleton.mpr ((Finset.Nonempty.subset_singleton_iff htn).mp ht)⟩
    · have h2 : τ.card = 2 := by have := hne.card_pos; omega
      have hs1 : ∀ x ∈ τ, Qv F (inl {x}) := fun x hx =>
        ⟨(hF' τ hτ).2 _ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x), by simp⟩
      have q1 := hs1 _ (Finset.min'_mem τ hne)
      have q4 := hs1 _ (Finset.max'_mem τ hne)
      have q2 : Qv F (inr τ) := ⟨hτ, h2⟩
      have q3 : Qv F (inl τ) := ⟨hτ, h2.le⟩
      have hcs : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ τ := fun x hx => by rw [← hx, Finset.card_singleton] at h2; omega
      have hmm := (two_minmax hne h2).1
      rw [hc2 τ hτ hne h2]
      refine ⟨⟨{α (inl {τ.min' hne})}, by unfold pth; simp⟩, ?_⟩
      have hmp := mem_pth (a := α (inl {τ.min' hne})) (b := α (inr τ)) (c := α (inl τ)) (d := α (inl {τ.max' hne}))
        (fun h => absurd (hα _ _ q1 q2 h) (by simp)) (fun h => hcs _ (Sum.inl.inj (hα _ _ q1 q3 h)))
        (fun h => hmm (Finset.singleton_injective (Sum.inl.inj (hα _ _ q1 q4 h)))) (fun h => absurd (hα _ _ q2 q3 h) (by simp))
        (fun h => absurd (hα _ _ q2 q4 h) (by simp)) (fun h => hcs _ (Sum.inl.inj (hα _ _ q3 q4 h)).symm)
      intro s hs
      obtain ⟨a0, a1, a2, a3, a4⟩ := (hmp s).mp hs
      exact ⟨a0, fun t ht htn => (hmp t).mpr ⟨htn, fun x hx => a1 x (ht hx), fun h => a2 ⟨ht h.1, ht h.2⟩,
        fun h => a3 ⟨ht h.1, ht h.2⟩, fun h => a4 ⟨ht h.1, ht h.2⟩⟩⟩
  have hB : P (univ.filter (W F 1 (C 1))) ↔ P F :=
    (iso_base hF' α hα hc1 hc2 (P := P) hiso').symm.trans ((mid_iff hF' (P := P) hiso' hcol').trans (sd_iff hF' (P := P) hiso' hcol'))
  have hind : ∀ j, 1 ≤ j → j ≤ max 3 N → Good F j (C j) ∧ (P (univ.filter (W F j (C j))) ↔ P F) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact ⟨hG1, hB⟩
    | succ j hj ih =>
      intro hjD
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨r', eC, eS, _, h4, h5⟩ := hstep j hj (by omega)
      obtain ⟨h6, h7⟩ := stage hF' h1 eC eS h4 h5 (P := P) hiso' hcol'
      exact ⟨h6, h7.trans h2⟩
  obtain ⟨hGD, hD⟩ := hind (max 3 N) (by omega) le_rfl
  refine hD.mp ((P_iso hiso' (K := F.biUnion (C (max 3 N))) (L := univ.filter (W F (max 3 N) (C (max 3 N)))) inl ?_ ?_ ?_).mp hP)
  · intro s hs
    obtain ⟨τ, hτ, h1⟩ := Finset.mem_biUnion.mp hs
    have hτN : τ.card ≤ N := by simpa using Finset.card_le_univ τ
    have hτc : τ.card ≤ max 3 N + 1 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hGD τ hτ hτc).2 s h1).1.image _, fun σ h => ?_, fun σ σ' h => ?_, Or.inr ⟨τ, hτ, hτc, fun σ h => ?_, ?_⟩⟩
    · simp at h
    · simp at h
    · simp at h
    · convert h1 using 1; ext u; simp
  · intro t ht
    obtain ⟨h0, h1, _, h3⟩ := (Finset.mem_filter.mp ht).2
    have hno : ∀ σ, inr σ ∉ t := by
      intro σ h
      have h4 := (h1 σ h).2
      have h5 : σ.card ≤ N := by simpa using Finset.card_le_univ σ
      omega
    obtain ⟨(u | σ), hu⟩ := h0
    · obtain ⟨τ, hτ, _, _, h4⟩ := h3.resolve_left fun h => h u hu
      refine ⟨_, Finset.mem_biUnion.mpr ⟨τ, hτ, h4⟩, ?_⟩
      ext z; rcases z with w | σ
      · simp
      · simp [hno]
    · exact absurd hu (hno σ)
  · intro _ _ _ _ a _ b _ h; exact Sum.inl.inj h
