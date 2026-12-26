import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

-- Credit: StarSelena. The independent transversal argument was developed
-- with Gemini in Wave 2. The proof uses no additional graph assumptions.
-- For each used outside vertex missing both ends, reserve its assigned list.
-- Removing the two positions next to the ends loses at most two positions
-- in any union, precisely the margin in the path transversal bound.

namespace H2Wave2_251558

def PathIndep (f : Finset ℕ) : Prop := ∀ x ∈ f, x + 1 ∉ f

private lemma pathIndep_insert {a : ℕ} {f : Finset ℕ}
    (hf : PathIndep f) (hm : ∀ x ∈ f, x ≠ a + 1 ∧ a ≠ x + 1) :
    PathIndep (insert a f) := by
  intro x hx y
  simp only [Finset.mem_insert] at hx y
  rcases hx with hx | hx <;> rcases y with hy | hy
  · omega
  · rw [hx] at hy; exact (hm (a + 1) hy).1 rfl
  · exact (hm x hx).2 hy.symm
  · exact hf x hx hy

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma sum_offdiag_symm_zmod2 {ι : Type} [DecidableEq ι]
    (J : Finset ι) (f : ι → ι → ZMod 2) (hsym : ∀ a b, f a b = f b a) :
    ∑ i ∈ J, ∑ j ∈ J.erase i, f i j = 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : (∑ i ∈ S, ∑ j ∈ (insert a S).erase i, f i j) =
        ∑ i ∈ S, f i a + ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun he => ha (he ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.sum_insert (fun hm => ha (Finset.mem_of_mem_erase hm))]
    rw [hsplit, ih, add_zero]
    have hsym_sum : ∑ i ∈ S, f i a = ∑ j ∈ S, f a j :=
      Finset.sum_congr rfl fun i _ => hsym i a
    rw [hsym_sum, zmod2_add_self]

private def bdry (U : Finset ℕ) (c : Finset ℕ → ZMod 2) (g : Finset ℕ) : ZMod 2 :=
  ∑ x ∈ U, if x ∉ g then c (insert x g) else 0

private def cone (a : ℕ) (c : Finset ℕ → ZMod 2) (f : Finset ℕ) : ZMod 2 :=
  if a ∈ f then c (f.erase a) else 0

private def link (b : ℕ) (c : Finset ℕ → ZMod 2) (h : Finset ℕ) : ZMod 2 :=
  if b ∉ h then c (insert b h) else 0

private lemma bdry_add (U : Finset ℕ) (c1 c2 : Finset ℕ → ZMod 2) (g : Finset ℕ) :
    bdry U (fun f => c1 f + c2 f) g = bdry U c1 g + bdry U c2 g := by
  simp only [bdry, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∉ g <;> simp [h]

private lemma bdry_cone_eq {U : Finset ℕ} {a : ℕ} (ha : a ∈ U)
    (c : Finset ℕ → ZMod 2) (_hsub : ∀ f, c f ≠ 0 → f ⊆ U)
    (hcyc : ∀ g, bdry U c g = 0)
    (f : Finset ℕ) :
    bdry U (cone a c) f = c f := by
  dsimp [bdry, cone]
  by_cases haf : a ∈ f
  · have hsum0 : (∑ x ∈ U, if x ∉ f then (if a ∈ insert x f then c ((insert x f).erase a) else 0) else 0) =
        ∑ x ∈ U, if x ∉ f then c (insert x (f.erase a)) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxf : x ∉ f
      · have hxa : x ≠ a := fun he => hxf (he ▸ haf)
        rw [if_pos hxf, if_pos (Finset.mem_insert_of_mem haf), Finset.erase_insert_of_ne hxa, if_pos hxf]
      · simp [hxf]
    rw [hsum0]
    have hcy := hcyc (f.erase a)
    dsimp [bdry] at hcy
    have hsplit : (∑ x ∈ U, if x ∉ f.erase a then c (insert x (f.erase a)) else 0) =
        c f + ∑ x ∈ U, if x ∉ f then c (insert x (f.erase a)) else 0 := by
      have ha_not : a ∉ f.erase a := Finset.notMem_erase a f
      rw [← Finset.add_sum_erase U _ ha, ← Finset.add_sum_erase U _ ha]
      simp only [ha_not, not_false_eq_true, ↓reduceIte, Finset.insert_erase haf, haf, not_true_eq_false,
        zero_add]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [Finset.mem_erase, hxa]
    rw [hsplit] at hcy
    have : c f + (c f + ∑ x ∈ U, if x ∉ f then c (insert x (f.erase a)) else 0) = c f + 0 := by
      rw [hcy]
    rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at this
    exact this
  · rw [← Finset.add_sum_erase U _ ha]
    have hzero : (∑ x ∈ U.erase a,
        if x ∉ f then (if a ∈ insert x f then c ((insert x f).erase a) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      by_cases hxf : x ∉ f
      · simp [hxf, Finset.mem_insert, hxa.symm, haf]
      · simp [hxf]
    rw [hzero, add_zero]
    simp [haf, Finset.erase_insert haf]

private lemma bdry_cone_k0 {U : Finset ℕ} {a : ℕ} (ha : a ∈ U)
    (c : Finset ℕ → ZMod 2) (hsupp : ∀ f, c f ≠ 0 → f = ∅)
    (f : Finset ℕ) :
    bdry U (cone a c) f = c f := by
  dsimp [bdry, cone]
  by_cases hf : f = ∅
  · subst hf
    rw [← Finset.add_sum_erase U _ ha]
    have hz : ∑ x ∈ U.erase a,
        (if x ∉ (∅ : Finset ℕ) then if a ∈ insert x (∅ : Finset ℕ) then c ((insert x (∅ : Finset ℕ)).erase a) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [hxa.symm]
    rw [hz, add_zero]
    simp
  · have hcf0 : c f = 0 := by
      by_contra hne
      exact hf (hsupp f hne)
    rw [hcf0]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxf : x ∉ f
    · by_cases ha_in : a ∈ insert x f
      · by_cases hne0 : c ((insert x f).erase a) = 0
        · simp [hxf, ha_in, hne0]
        · have hem := hsupp _ hne0
          by_cases haf : a ∈ f
          · have hxa : x ≠ a := fun he => hxf (he ▸ haf)
            have : x ∈ (insert x f).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_insert_self _ _⟩
            rw [hem] at this; simp at this
          · have hsub_f : f ⊆ (insert x f).erase a := fun z hz =>
              Finset.mem_erase.mpr ⟨fun he => haf (he ▸ hz), Finset.mem_insert_of_mem hz⟩
            rw [hem, Finset.subset_empty] at hsub_f
            exact absurd hsub_f hf
      · simp [hxf, ha_in]
    · simp [hxf]

private lemma fill_exists :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (U : Finset ℕ) (c : Finset ℕ → ZMod 2),
        3 * k - 2 ≤ U.card →
        (∀ f, c f ≠ 0 → f ⊆ U ∧ f.card = k - 1 ∧ PathIndep f) →
        (2 ≤ k → ∀ g, bdry U c g = 0) →
        ∃ d : Finset ℕ → ZMod 2,
          (∀ f, d f ≠ 0 → f ⊆ U ∧ f.card = k ∧ PathIndep f) ∧
          (∀ g, bdry U d g = c g) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k' ih =>
    intro _ U c hcard hsupp hcyc
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let a := U.min' hUne
    have ha : a ∈ U := Finset.min'_mem U hUne
    have hmin : ∀ x ∈ U, a ≤ x := fun x hx => Finset.min'_le U x hx
    cases k' with
    | zero =>
      refine ⟨cone a c, ?_, ?_⟩
      · intro f hf
        dsimp [cone] at hf
        by_cases haf : a ∈ f
        · rw [if_pos haf] at hf
          obtain ⟨_, hc0, _⟩ := hsupp _ hf
          have hfeq : f = {a} := by
            rw [Finset.card_eq_zero] at hc0
            ext z; simp only [Finset.mem_singleton]
            constructor
            · intro hz
              by_contra hza
              have : z ∈ f.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
              rw [hc0] at this; simp at this
            · intro hz; exact hz ▸ haf
          rw [hfeq]
          refine ⟨Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a, ?_⟩
          intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega
        · simp [haf] at hf
      · exact bdry_cone_k0 ha c (fun f hf => Finset.card_eq_zero.mp (hsupp f hf).2.1)
    | succ k'' =>
      have hk1 : 1 ≤ k'' + 1 := by omega
      have hcyc_all : ∀ g, bdry U c g = 0 := hcyc (by omega)
      by_cases hb : a + 1 ∈ U
      · let U' := ((U.erase a).erase (a + 1)).erase (a + 2)
        have hU'_card : 3 * (k'' + 1) - 2 ≤ U'.card := by
          have h1 : (U.erase a).card = U.card - 1 := Finset.card_erase_of_mem ha
          have h2 : ((U.erase a).erase (a + 1)).card = (U.erase a).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, hb⟩)
          have h3 : U.card - 3 ≤ U'.card := by
            by_cases hc : a + 2 ∈ (U.erase a).erase (a + 1)
            · rw [show U' = ((U.erase a).erase (a + 1)).erase (a + 2) from rfl,
                  Finset.card_erase_of_mem hc]; omega
            · rw [show U' = ((U.erase a).erase (a + 1)).erase (a + 2) from rfl,
                  Finset.erase_eq_of_notMem hc]; omega
          omega
        let lk := link (a + 1) c
        have hlk_supp : ∀ h, lk h ≠ 0 → h ⊆ U' ∧ h.card = (k'' + 1) - 1 ∧ PathIndep h := by
          intro h hh
          dsimp [lk, link] at hh
          by_cases hnot : a + 1 ∉ h
          · rw [if_pos hnot] at hh
            obtain ⟨hsub, hsz, hind⟩ := hsupp _ hh
            refine ⟨?_, ?_, fun x hx hy => hind x (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)⟩
            · intro x hx
              have hxU : x ∈ U := hsub (Finset.mem_insert_of_mem hx)
              have hxa1 : x ≠ a + 1 := fun he => hnot (he ▸ hx)
              have hxa : x ≠ a := fun he =>
                hind a (he ▸ Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _)
              have hxa2 : x ≠ a + 2 := fun he =>
                hind (a + 1) (Finset.mem_insert_self _ _) (he ▸ Finset.mem_insert_of_mem hx)
              exact Finset.mem_erase.mpr ⟨hxa2, Finset.mem_erase.mpr ⟨hxa1, Finset.mem_erase.mpr ⟨hxa, hxU⟩⟩⟩
            · rw [Finset.card_insert_of_notMem hnot] at hsz; omega
          · simp [hnot] at hh
        have hlk_cyc : 2 ≤ k'' + 1 → ∀ g, bdry U' lk g = 0 := by
          intro _ g
          by_cases hbg : a + 1 ∈ g
          · dsimp [bdry, lk, link]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hxg : x ∉ g
            · simp [hxg, Finset.mem_insert, hbg]
            · simp [hxg]
          · have hcy := hcyc_all (insert (a + 1) g)
            dsimp [bdry] at hcy
            have hsum_eq : bdry U' lk g =
                ∑ x ∈ U, if x ∉ insert (a + 1) g then c (insert x (insert (a + 1) g)) else 0 := by
              dsimp [bdry, lk, link]
              have hcongr : ∑ x ∈ U', (if x ∉ g then if a + 1 ∉ insert x g then c (insert (a + 1) (insert x g)) else 0 else 0) =
                  ∑ x ∈ U', (if x ∉ insert (a + 1) g then c (insert x (insert (a + 1) g)) else 0) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxa1 : x ≠ a + 1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
                by_cases hxg : x ∉ g
                · have h1 : a + 1 ∉ insert x g := fun hm =>
                    (Finset.mem_insert.mp hm).elim hxa1.symm hbg
                  have h2 : x ∉ insert (a + 1) g := fun hm =>
                    (Finset.mem_insert.mp hm).elim hxa1 hxg
                  rw [if_pos hxg, if_pos h1, if_pos h2, Finset.insert_comm x (a + 1) g]
                · push Not at hxg
                  simp [hxg]
              rw [hcongr]
              refine Finset.sum_subset (fun x hx =>
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) ?_
              intro x hxU hx_not
              by_cases hxg : x ∉ insert (a + 1) g
              · rw [if_pos hxg]
                by_contra hne0
                obtain ⟨_, _, hind⟩ := hsupp _ hne0
                have hcase : x = a ∨ x = a + 1 ∨ x = a + 2 := by
                  by_contra hnone; push Not at hnone
                  exact hx_not (Finset.mem_erase.mpr ⟨hnone.2.2,
                    Finset.mem_erase.mpr ⟨hnone.2.1, Finset.mem_erase.mpr ⟨hnone.1, hxU⟩⟩⟩)
                rcases hcase with rfl | rfl | rfl
                · exact hind a (Finset.mem_insert_self _ _)
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · exact hxg (Finset.mem_insert_self _ _)
                · exact hind (a + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    (Finset.mem_insert_self _ _)
              · exact if_neg hxg
            rw [hsum_eq, hcy]
        obtain ⟨cap, hcap_supp, hcap_bd⟩ := ih hk1 U' lk hU'_card hlk_supp hlk_cyc
        let D1 := cone (a + 1) cap
        let rest := fun f => c f + bdry U D1 f
        have hD1_supp : ∀ f, D1 f ≠ 0 → f ⊆ U ∧ f.card = k'' + 2 ∧ PathIndep f := by
          intro f hf
          dsimp [D1, cone] at hf
          by_cases hbf : a + 1 ∈ f
          · rw [if_pos hbf] at hf
            obtain ⟨hsub, hsz, hind⟩ := hcap_supp _ hf
            have hsubU : f ⊆ U := by
              intro x hx
              by_cases hxb : x = a + 1
              · exact hxb ▸ hb
              · have := hsub (Finset.mem_erase.mpr ⟨hxb, hx⟩)
                exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))
            have hcardf : f.card = k'' + 2 := by
              have := Finset.card_erase_of_mem hbf
              have := Finset.card_pos.mpr ⟨a + 1, hbf⟩
              omega
            have hindf : PathIndep f := by
              have hins : insert (a + 1) (f.erase (a + 1)) = f := Finset.insert_erase hbf
              rw [← hins]
              refine pathIndep_insert hind fun x hx => ?_
              have hxU' := hsub hx
              have hxa2 : x ≠ a + 2 := (Finset.mem_erase.mp hxU').1
              have hxa1 : x ≠ a + 1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxU')).1
              have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxU'))).1
              omega
            exact ⟨hsubU, hcardf, hindf⟩
          · simp [hbf] at hf
        have hbd_D1_at_b : ∀ f, a + 1 ∈ f → bdry U D1 f = c f := by
          intro f hbf
          dsimp [bdry, D1, cone]
          have h1 : (∑ x ∈ U, if x ∉ f then (if a + 1 ∈ insert x f then cap ((insert x f).erase (a + 1)) else 0) else 0) =
              bdry U' cap (f.erase (a + 1)) := by
            dsimp [bdry]
            symm
            have hcongr : ∑ x ∈ U', (if x ∉ f.erase (a + 1) then cap (insert x (f.erase (a + 1))) else 0) =
                ∑ x ∈ U', (if x ∉ f then if a + 1 ∈ insert x f then cap ((insert x f).erase (a + 1)) else 0 else 0) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxb : x ≠ a + 1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
              by_cases hxf : x ∉ f
              · rw [if_pos (by simp [Finset.mem_erase, hxf]), if_pos hxf,
                    if_pos (Finset.mem_insert_of_mem hbf), Finset.erase_insert_of_ne hxb]
              · simp [hxf, Finset.mem_erase, hxb]
            rw [hcongr]
            refine Finset.sum_subset (fun x hx =>
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) ?_
            intro x _ hx_not
            by_cases hxf : x ∉ f
            · rw [if_pos hxf, if_pos (Finset.mem_insert_of_mem hbf)]
              by_contra hne0
              obtain ⟨hsub, _, _⟩ := hcap_supp _ hne0
              have hxb : x ≠ a + 1 := fun he => hxf (he ▸ hbf)
              exact hx_not (hsub (Finset.mem_erase.mpr ⟨hxb, Finset.mem_insert_self _ _⟩))
            · simp [hxf]
          rw [h1, hcap_bd (f.erase (a + 1))]
          dsimp [lk, link]
          simp [Finset.insert_erase hbf]
        have hrest_no_b : ∀ f, rest f ≠ 0 → a + 1 ∉ f := by
          intro f hf hbf
          dsimp [rest] at hf
          rw [hbd_D1_at_b f hbf, zmod2_add_self] at hf
          exact hf rfl
        have hrest_supp : ∀ f, rest f ≠ 0 → f ⊆ U ∧ f.card = k'' + 1 ∧ PathIndep f := by
          intro f hf
          dsimp [rest] at hf
          by_cases hc : c f ≠ 0
          · exact hsupp f hc
          · push Not at hc
            rw [hc, zero_add] at hf
            dsimp [bdry] at hf
            obtain ⟨x, _, hxt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
            by_cases hxf : x ∉ f
            · rw [if_pos hxf] at hxt
              obtain ⟨hsub, hsz, hind⟩ := hD1_supp _ hxt
              refine ⟨fun z hz => hsub (Finset.mem_insert_of_mem hz), ?_,
                fun z hz hm => hind z (Finset.mem_insert_of_mem hz) (Finset.mem_insert_of_mem hm)⟩
              rw [Finset.card_insert_of_notMem hxf] at hsz; omega
            · simp [hxf] at hxt
        have hbd_bd : ∀ g, bdry U (bdry U D1) g = 0 := by
          intro g
          dsimp [bdry]
          have hsq : ∑ x ∈ U, (if x ∉ g then ∑ y ∈ U, (if y ∉ insert x g then D1 (insert y (insert x g)) else 0) else 0) =
              ∑ x ∈ U, ∑ y ∈ U.erase x, (if x ∉ g ∧ y ∉ g then D1 (insert y (insert x g)) else 0) := by
            refine Finset.sum_congr rfl fun x hxU => ?_
            by_cases hxg : x ∉ g
            · rw [if_pos hxg, ← Finset.add_sum_erase U _ hxU]
              have hdiag : (if x ∉ insert x g then D1 (insert x (insert x g)) else 0) = 0 := by simp
              rw [hdiag, zero_add]
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
              by_cases hyg : y ∉ g <;> simp [hxg, hyg, hyx]
            · simp [hxg]
          rw [hsq]
          exact sum_offdiag_symm_zmod2 U
            (fun x y => if x ∉ g ∧ y ∉ g then D1 (insert y (insert x g)) else 0)
            (fun x y => by
              by_cases h : x ∉ g ∧ y ∉ g
              · rw [if_pos h, if_pos ⟨h.2, h.1⟩, Finset.insert_comm y x g]
              · have h' : ¬ (y ∉ g ∧ x ∉ g) := fun hh => h ⟨hh.2, hh.1⟩
                rw [if_neg h, if_neg h'])
        have hrest_cyc : ∀ g, bdry U rest g = 0 := fun g => by
          change bdry U (fun f => c f + bdry U D1 f) g = 0
          rw [bdry_add, hcyc_all, hbd_bd, add_zero]
        let D2 := cone a rest
        refine ⟨fun f => D1 f + D2 f, ?_, ?_⟩
        · intro f hf
          by_cases h1 : D1 f ≠ 0
          · exact hD1_supp f h1
          · push Not at h1
            dsimp only at hf
            rw [h1, zero_add] at hf
            dsimp [D2, cone] at hf
            by_cases haf : a ∈ f
            · rw [if_pos haf] at hf
              obtain ⟨hsub, hsz, hind⟩ := hrest_supp _ hf
              have hnot_b : a + 1 ∉ f.erase a := fun hm => hrest_no_b _ hf hm
              refine ⟨?_, ?_, ?_⟩
              · intro x hx
                by_cases hxa : x = a
                · exact hxa ▸ ha
                · exact hsub (Finset.mem_erase.mpr ⟨hxa, hx⟩)
              · have := Finset.card_erase_of_mem haf
                have := Finset.card_pos.mpr ⟨a, haf⟩
                omega
              · have hins : insert a (f.erase a) = f := Finset.insert_erase haf
                rw [← hins]
                refine pathIndep_insert hind fun x hx => ?_
                have hxa1 : x ≠ a + 1 := fun he => hnot_b (he ▸ hx)
                have hx_ge : a ≤ x := hmin x (hsub hx)
                omega
            · simp [haf] at hf
        · intro g
          rw [bdry_add, bdry_cone_eq ha rest (fun f hf => (hrest_supp f hf).1) hrest_cyc g]
          dsimp [rest]
          rw [add_comm (c g) (bdry U D1 g), ← add_assoc, zmod2_add_self, zero_add]
      · refine ⟨cone a c, ?_, bdry_cone_eq ha c (fun f hf => (hsupp f hf).1) hcyc_all⟩
        intro f hf
        dsimp [cone] at hf
        by_cases haf : a ∈ f
        · rw [if_pos haf] at hf
          obtain ⟨hsub, hsz, hind⟩ := hsupp _ hf
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            by_cases hxa : x = a
            · exact hxa ▸ ha
            · exact hsub (Finset.mem_erase.mpr ⟨hxa, hx⟩)
          · have := Finset.card_erase_of_mem haf
            have := Finset.card_pos.mpr ⟨a, haf⟩
            omega
          · have hins : insert a (f.erase a) = f := Finset.insert_erase haf
            rw [← hins]
            refine pathIndep_insert hind fun x hx => ?_
            have hxU := hsub hx
            have hxa1 : x ≠ a + 1 := fun he => hb (he ▸ hxU)
            have hx_ge : a ≤ x := hmin x hxU
            omega
        · simp [haf] at hf

/-- **Way B — `3k - 2` Rainbow Path-Independent Transversal Theorem**:
For any finite family of pairwise disjoint sets `P i ⊆ ℕ` (`i ∈ I`) with
`∀ i ∈ I, 3 ≤ (P i).card`, there exists a path-independent set `S ⊆ I.biUnion P`
(no consecutive pair `x, x + 1`) hitting every `P i` in exactly one element. -/
theorem rainbow_path_indep_transversal {ι : Type} [DecidableEq ι]
    (I : Finset ι) (P : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    (h3k : ∀ J ⊆ I, J.Nonempty → 3 * J.card - 2 ≤ (J.biUnion P).card) :
    ∃ S : Finset ℕ, S ⊆ I.biUnion P ∧ PathIndep S ∧ ∀ i ∈ I, (S ∩ P i).card = 1 := by
  have hstrong : ∀ (m : ℕ),
      ∃ ch : Finset ι → Finset ℕ → ZMod 2,
        (∀ J : Finset ι, J ⊆ I → J.card ≤ m →
          (∀ f, ch J f ≠ 0 → f ⊆ J.biUnion P ∧ f.card = J.card ∧ PathIndep f) ∧
          (∀ g, bdry (J.biUnion P) (ch J) g = ∑ i ∈ J, ch (J.erase i) g) ∧
          (∑ f ∈ (J.biUnion P).powerset.filter (fun f => ∀ i ∈ J, (f ∩ P i).card = 1), ch J f) = 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ f => if f = ∅ then 1 else 0, ?_⟩
      intro J _ hJ0
      have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hJe
      refine ⟨?_, ?_, ?_⟩
      · intro f hf
        by_cases he : f = ∅
        · subst he; exact ⟨Finset.empty_subset _, rfl, by intro x hx; simp at hx⟩
        · simp [he] at hf
      · intro g; simp [bdry]
      · simp
    | succ m ih =>
      obtain ⟨ch0, hch0⟩ := ih
      have hstep_J : ∀ (J : Finset ι), J ⊆ I → J.card = m + 1 →
          ∃ cJ : Finset ℕ → ZMod 2,
            (∀ f, cJ f ≠ 0 → f ⊆ J.biUnion P ∧ f.card = m + 1 ∧ PathIndep f) ∧
            (∀ g, bdry (J.biUnion P) cJ g = ∑ i ∈ J, ch0 (J.erase i) g) ∧
            (∑ f ∈ (J.biUnion P).powerset.filter (fun f => ∀ i ∈ J, (f ∩ P i).card = 1), cJ f) = 1 := by
        intro J hJI hJcard
        let U := J.biUnion P
        let cyc : Finset ℕ → ZMod 2 := fun g => ∑ i ∈ J, ch0 (J.erase i) g
        have hUcard : 3 * (m + 1) - 2 ≤ U.card := by
          have := h3k J hJI (Finset.card_pos.mp (by omega))
          rwa [hJcard] at this
        have hcyc_supp : ∀ g, cyc g ≠ 0 → g ⊆ U ∧ g.card = (m + 1) - 1 ∧ PathIndep g := by
          intro g hg
          dsimp [cyc] at hg
          obtain ⟨i, hiJ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
          have hsubI : J.erase i ⊆ I := (Finset.erase_subset i J).trans hJI
          have hc_e : (J.erase i).card = m := by rw [Finset.card_erase_of_mem hiJ]; omega
          obtain ⟨hsub, hsz, hind⟩ := (hch0 (J.erase i) hsubI (by omega)).1 g hne
          exact ⟨hsub.trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset i J)),
            by omega, hind⟩
        have hcyc_bd : 2 ≤ m + 1 → ∀ g, bdry U cyc g = 0 := by
          intro _ g
          dsimp [bdry, cyc]
          have hcomm : (∑ x ∈ U, if x ∉ g then ∑ i ∈ J, ch0 (J.erase i) (insert x g) else 0) =
              ∑ i ∈ J, bdry U (ch0 (J.erase i)) g := by
            have h1 : ∀ x, (if x ∉ g then ∑ i ∈ J, ch0 (J.erase i) (insert x g) else 0) =
                ∑ i ∈ J, if x ∉ g then ch0 (J.erase i) (insert x g) else 0 := fun x => by
              by_cases h : x ∉ g <;> simp [h]
            simp_rw [h1]
            exact Finset.sum_comm
          rw [hcomm]
          have hbd_each : ∀ i ∈ J, bdry U (ch0 (J.erase i)) g =
              ∑ j ∈ J.erase i, ch0 ((J.erase i).erase j) g := by
            intro i hiJ
            have hsubI : J.erase i ⊆ I := (Finset.erase_subset i J).trans hJI
            have hc_e : (J.erase i).card = m := by rw [Finset.card_erase_of_mem hiJ]; omega
            have hrec := (hch0 (J.erase i) hsubI (by omega)).2.1 g
            have hbd_eq : bdry U (ch0 (J.erase i)) g = bdry ((J.erase i).biUnion P) (ch0 (J.erase i)) g := by
              dsimp [bdry]
              symm
              refine Finset.sum_subset (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset i J)) ?_
              intro x _ hx_not
              by_cases hxg : x ∉ g
              · rw [if_pos hxg]
                by_contra hne0
                have := ((hch0 (J.erase i) hsubI (by omega)).1 _ hne0).1
                exact hx_not (this (Finset.mem_insert_self _ _))
              · simp [hxg]
            rw [hbd_eq, hrec]
          rw [Finset.sum_congr rfl hbd_each]
          exact sum_offdiag_symm_zmod2 J (fun i j => ch0 ((J.erase i).erase j) g)
            (fun i j => by rw [Finset.erase_right_comm])
        obtain ⟨cJ, hcJ_supp, hcJ_bd⟩ := fill_exists (m + 1) (by omega) U cyc hUcard hcyc_supp hcyc_bd
        have hrain_one :
            (∑ f ∈ U.powerset.filter (fun f => ∀ i ∈ J, (f ∩ P i).card = 1), cJ f) = 1 := by
          have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i0, hi0⟩ := hJne
          let R0 := ((J.erase i0).biUnion P).powerset.filter (fun g => ∀ i ∈ J.erase i0, (g ∩ P i).card = 1)
          have hRHS : (∑ g ∈ R0, cyc g) = 1 := by
            dsimp [cyc]
            rw [Finset.sum_comm, ← Finset.add_sum_erase J _ hi0]
            have hother : ∑ i ∈ J.erase i0, ∑ g ∈ R0, ch0 (J.erase i) g = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              refine Finset.sum_eq_zero fun g hg => ?_
              by_contra hne0
              have hsubI : J.erase i ⊆ I := (Finset.erase_subset i J).trans hJI
              have hci : (J.erase i).card = m := by
                rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hi)]; omega
              have hg_sub := ((hch0 (J.erase i) hsubI (by omega)).1 g hne0).1
              have hmem_R0 := (Finset.mem_filter.mp hg).2 i hi
              have : (g ∩ P i).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro x hx
                obtain ⟨hxg, hxPi⟩ := Finset.mem_inter.mp hx
                obtain ⟨j, hj, hxPj⟩ := Finset.mem_biUnion.mp (hg_sub hxg)
                exact Finset.disjoint_left.mp
                  (hdisj j (hJI (Finset.mem_of_mem_erase hj)) i (hJI (Finset.mem_of_mem_erase hi))
                    (Finset.mem_erase.mp hj).1) hxPj hxPi
              omega
            rw [hother, add_zero]
            have hsubI0 : J.erase i0 ⊆ I := (Finset.erase_subset i0 J).trans hJI
            have hc0 : (J.erase i0).card = m := by rw [Finset.card_erase_of_mem hi0]; omega
            exact (hch0 (J.erase i0) hsubI0 (by omega)).2.2
          have hdisj_U : U = P i0 ∪ (J.erase i0).biUnion P := by
            ext x; simp only [U, Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, hx⟩
              by_cases hji : j = i0
              · exact Or.inl (hji ▸ hx)
              · exact Or.inr ⟨j, ⟨hji, hj⟩, hx⟩
            · rintro (hx | ⟨j, ⟨_, hj⟩, hx⟩)
              · exact ⟨i0, hi0, hx⟩
              · exact ⟨j, hj, hx⟩
          have hsplit_LHS : (∑ g ∈ R0, bdry U cJ g) =
              (∑ g ∈ R0, ∑ x ∈ P i0, cJ (insert x g)) +
              (∑ j ∈ J.erase i0, ∑ g ∈ R0, ∑ x ∈ P j, if x ∉ g then cJ (insert x g) else 0) := by
            dsimp [bdry]
            have hrow : ∀ g ∈ R0,
                (∑ x ∈ U, if x ∉ g then cJ (insert x g) else 0) =
                (∑ x ∈ P i0, cJ (insert x g)) +
                (∑ j ∈ J.erase i0, ∑ x ∈ P j, if x ∉ g then cJ (insert x g) else 0) := by
              intro g hg
              have hg_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1
              have hdisj_P0 : Disjoint (P i0) ((J.erase i0).biUnion P) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
                exact Finset.disjoint_left.mp
                  (hdisj i0 (hJI hi0) j (hJI (Finset.mem_of_mem_erase hj))
                    (Finset.mem_erase.mp hj).1.symm) hx1 hxj
              rw [hdisj_U, Finset.sum_union hdisj_P0]
              congr 1
              · refine Finset.sum_congr rfl fun x hx => ?_
                have hxn : x ∉ g := fun hm =>
                  Finset.disjoint_left.mp hdisj_P0 hx (hg_sub hm)
                simp [hxn]
              · exact Finset.sum_biUnion (fun a ha b hb hab =>
                  hdisj a (hJI (Finset.mem_of_mem_erase ha)) b (hJI (Finset.mem_of_mem_erase hb)) hab)
            rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_comm
          have hcancel_j : ∀ j ∈ J.erase i0,
              (∑ g ∈ R0, ∑ x ∈ P j, if x ∉ g then cJ (insert x g) else 0) = 0 := by
            intro j hj
            let Sj := U.powerset.filter (fun f =>
              (f ∩ P i0).card = 0 ∧ (f ∩ P j).card = 2 ∧
              ∀ k ∈ (J.erase i0).erase j, (f ∩ P k).card = 1)
            have heq_f : (∑ g ∈ R0, ∑ x ∈ P j, if x ∉ g then cJ (insert x g) else 0) =
                ∑ f ∈ Sj, ∑ x ∈ f ∩ P j, cJ f := by
              rw [← Finset.sum_product']
              have hfilt : (∑ p ∈ R0 ×ˢ P j, if p.2 ∉ p.1 then cJ (insert p.2 p.1) else 0) =
                  ∑ p ∈ (R0 ×ˢ P j).filter (fun p => p.2 ∉ p.1), cJ (insert p.2 p.1) := by
                rw [Finset.sum_filter]
              rw [hfilt]
              rw [show (∑ f ∈ Sj, ∑ x ∈ f ∩ P j, cJ f) = ∑ s ∈ Sj.sigma (fun f => f ∩ P j), cJ s.1 from
                (Finset.sum_sigma Sj (fun f => f ∩ P j) (fun s => cJ s.1)).symm]
              refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro p hp
                obtain ⟨hprod, hnot⟩ := Finset.mem_filter.mp hp
                obtain ⟨hg, hx⟩ := Finset.mem_product.mp hprod
                obtain ⟨hg_sub, hg_card⟩ := Finset.mem_filter.mp hg
                have hg_sub' := Finset.mem_powerset.mp hg_sub
                refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩,
                  Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hx⟩⟩
                · exact Finset.insert_subset (Finset.subset_biUnion_of_mem P (Finset.mem_of_mem_erase hj) hx)
                    (hg_sub'.trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset i0 J)))
                · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro z hz
                  obtain ⟨hz_ins, hzP0⟩ := Finset.mem_inter.mp hz
                  rcases Finset.mem_insert.mp hz_ins with rfl | hzg
                  · exact Finset.disjoint_left.mp
                      (hdisj j (hJI (Finset.mem_of_mem_erase hj)) i0 (hJI hi0) (Finset.mem_erase.mp hj).1)
                      hx hzP0
                  · obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp (hg_sub' hzg)
                    exact Finset.disjoint_left.mp
                      (hdisj k (hJI (Finset.mem_of_mem_erase hk)) i0 (hJI hi0) (Finset.mem_erase.mp hk).1)
                      hzk hzP0
                · have heq_int : insert p.2 p.1 ∩ P j = insert p.2 (p.1 ∩ P j) := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert]
                    constructor
                    · rintro ⟨rfl | hz, hzP⟩
                      · exact Or.inl rfl
                      · exact Or.inr ⟨hz, hzP⟩
                    · rintro (rfl | ⟨hz, hzP⟩)
                      · exact ⟨Or.inl rfl, hx⟩
                      · exact ⟨Or.inr hz, hzP⟩
                  have hnot_i : p.2 ∉ p.1 ∩ P j := fun hm => hnot (Finset.mem_inter.mp hm).1
                  rw [heq_int, Finset.card_insert_of_notMem hnot_i, hg_card j hj]
                · intro k hk
                  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                  have hx_not : p.2 ∉ P k :=
                    Finset.disjoint_left.mp
                      (hdisj j (hJI (Finset.mem_of_mem_erase hj)) k
                        (hJI (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))) hkj.symm) hx
                  have heq_int : insert p.2 p.1 ∩ P k = p.1 ∩ P k := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => hx_not (he ▸ h2)), h2⟩,
                      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                  rw [heq_int, hg_card k (Finset.mem_of_mem_erase hk)]
              · intro p1 hp1 p2 hp2 heq
                have hnot1 := (Finset.mem_filter.mp hp1).2
                have hnot2 := (Finset.mem_filter.mp hp2).2
                have h1 : insert p1.2 p1.1 = insert p2.2 p2.1 := congrArg Sigma.fst heq
                have h2 : p1.2 = p2.2 := eq_of_heq (Sigma.mk.inj heq).2
                have hg_eq : p1.1 = p2.1 := by
                  have := congrArg (fun s => s.erase p1.2) h1
                  rw [Finset.erase_insert hnot1, h2, Finset.erase_insert hnot2] at this
                  exact this
                exact Prod.ext hg_eq h2
              · intro s hs
                obtain ⟨hf_mem, hx_mem⟩ := Finset.mem_sigma.mp hs
                obtain ⟨hf_sub, hf0, hf2, hfk⟩ := Finset.mem_filter.mp hf_mem
                obtain ⟨hxf, hxPj⟩ := Finset.mem_inter.mp hx_mem
                refine ⟨(s.1.erase s.2, s.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hxPj⟩, Finset.notMem_erase _ _⟩,
                  Sigma.ext (Finset.insert_erase hxf) (by rfl)⟩
                · intro z hz
                  obtain ⟨_, hzf⟩ := Finset.mem_erase.mp hz
                  obtain ⟨k, hkJ, hzPk⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hf_sub hzf)
                  have hki0 : k ≠ i0 := fun he => by
                    subst he
                    have : (s.1 ∩ P k).card ≠ 0 :=
                      Finset.card_ne_zero.mpr ⟨z, Finset.mem_inter.mpr ⟨hzf, hzPk⟩⟩
                    omega
                  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki0, hkJ⟩, hzPk⟩
                · intro k hk
                  by_cases hkj : k = j
                  · subst hkj
                    have heq_int : s.1.erase s.2 ∩ P k = (s.1 ∩ P k).erase s.2 := by
                      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
                      tauto
                    rw [heq_int, Finset.card_erase_of_mem hx_mem, hf2]
                  · have hx_not : s.2 ∉ P k :=
                      Finset.disjoint_left.mp
                        (hdisj j (hJI (Finset.mem_of_mem_erase hj)) k
                          (hJI (Finset.mem_of_mem_erase hk)) (Ne.symm hkj)) hxPj
                    have heq_int : s.1.erase s.2 ∩ P k = s.1 ∩ P k := by
                      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
                      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                        fun ⟨h1, h2⟩ => ⟨⟨fun he => hx_not (he ▸ h2), h1⟩, h2⟩⟩
                    rw [heq_int, hfk k (Finset.mem_erase.mpr ⟨hkj, hk⟩)]
            rw [heq_f]
            refine Finset.sum_eq_zero fun f hf => ?_
            have hc2 : (f ∩ P j).card = 2 := (Finset.mem_filter.mp hf).2.2.1
            rw [Finset.sum_const, hc2]
            change 2 • cJ f = 0
            rw [two_nsmul, zmod2_add_self]
          have hmain_i0 : (∑ g ∈ R0, ∑ x ∈ P i0, cJ (insert x g)) =
              ∑ f ∈ U.powerset.filter (fun f => ∀ i ∈ J, (f ∩ P i).card = 1), cJ f := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro p hp
              obtain ⟨hg, hx⟩ := Finset.mem_product.mp hp
              obtain ⟨hg_sub, hg_card⟩ := Finset.mem_filter.mp hg
              have hg_sub' := Finset.mem_powerset.mp hg_sub
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
              · exact Finset.insert_subset (Finset.subset_biUnion_of_mem P hi0 hx)
                  (hg_sub'.trans (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset i0 J)))
              · intro j hjJ
                by_cases hji0 : j = i0
                · subst hji0
                  have heq_int : insert p.2 p.1 ∩ P j = {p.2} := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | hz, hzP⟩
                      · rfl
                      · exfalso
                        obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp (hg_sub' hz)
                        exact Finset.disjoint_left.mp
                          (hdisj k (hJI (Finset.mem_of_mem_erase hk)) j (hJI hjJ) (Finset.mem_erase.mp hk).1)
                          hzk hzP
                    · rintro rfl; exact ⟨Or.inl rfl, hx⟩
                  rw [heq_int, Finset.card_singleton]
                · have hx_not : p.2 ∉ P j :=
                    Finset.disjoint_left.mp (hdisj i0 (hJI hi0) j (hJI hjJ) (Ne.symm hji0)) hx
                  have heq_int : insert p.2 p.1 ∩ P j = p.1 ∩ P j := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => hx_not (he ▸ h2)), h2⟩,
                      fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                  rw [heq_int, hg_card j (Finset.mem_erase.mpr ⟨hji0, hjJ⟩)]
            · intro p1 hp1 p2 hp2 heq
              obtain ⟨hg1, hx1⟩ := Finset.mem_product.mp hp1
              obtain ⟨hg2, hx2⟩ := Finset.mem_product.mp hp2
              have hx1_not : p1.2 ∉ p1.1 := fun hm => by
                obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp
                  (Finset.mem_powerset.mp (Finset.mem_filter.mp hg1).1 hm)
                exact Finset.disjoint_left.mp
                  (hdisj i0 (hJI hi0) k (hJI (Finset.mem_of_mem_erase hk)) (Finset.mem_erase.mp hk).1.symm)
                  hx1 hzk
              have hx2_not : p2.2 ∉ p2.1 := fun hm => by
                obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp
                  (Finset.mem_powerset.mp (Finset.mem_filter.mp hg2).1 hm)
                exact Finset.disjoint_left.mp
                  (hdisj i0 (hJI hi0) k (hJI (Finset.mem_of_mem_erase hk)) (Finset.mem_erase.mp hk).1.symm)
                  hx2 hzk
              have hx_eq : p1.2 = p2.2 := by
                have hm : p1.2 ∈ insert p2.2 p2.1 := heq ▸ Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp hm with h | h
                · exact h
                · exfalso
                  obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp
                    (Finset.mem_powerset.mp (Finset.mem_filter.mp hg2).1 h)
                  exact Finset.disjoint_left.mp
                    (hdisj i0 (hJI hi0) k (hJI (Finset.mem_of_mem_erase hk)) (Finset.mem_erase.mp hk).1.symm)
                    hx1 hzk
              have hg_eq : p1.1 = p2.1 := by
                have := congrArg (fun s => s.erase p1.2) heq
                rw [Finset.erase_insert hx1_not, hx_eq, Finset.erase_insert hx2_not] at this
                exact this
              exact Prod.ext hg_eq hx_eq
            · intro f hf
              obtain ⟨hf_sub, hf_card⟩ := Finset.mem_filter.mp hf
              obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (hf_card i0 hi0)
              have hx_mem : x ∈ f ∩ P i0 := hx_eq ▸ Finset.mem_singleton_self x
              obtain ⟨hxf, hxPi0⟩ := Finset.mem_inter.mp hx_mem
              refine ⟨(f.erase x, x), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hxPi0⟩, Finset.insert_erase hxf⟩
              · intro z hz
                obtain ⟨hzne, hzf⟩ := Finset.mem_erase.mp hz
                obtain ⟨k, hkJ, hzPk⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hf_sub hzf)
                have hki0 : k ≠ i0 := fun he => by
                  subst he
                  have : z ∈ f ∩ P k := Finset.mem_inter.mpr ⟨hzf, hzPk⟩
                  rw [hx_eq, Finset.mem_singleton] at this
                  exact hzne this
                exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki0, hkJ⟩, hzPk⟩
              · intro j hj
                have hne_j : x ∉ P j :=
                  Finset.disjoint_left.mp (hdisj i0 (hJI hi0) j (hJI (Finset.mem_of_mem_erase hj))
                    (Finset.mem_erase.mp hj).1.symm) hxPi0
                have heq_int : f.erase x ∩ P j = f ∩ P j := by
                  ext z; simp only [Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                    fun ⟨h1, h2⟩ => ⟨⟨fun he => hne_j (he ▸ h2), h1⟩, h2⟩⟩
                rw [heq_int, hf_card j (Finset.mem_of_mem_erase hj)]
          have heq_all : ∑ g ∈ R0, bdry U cJ g = ∑ g ∈ R0, cyc g :=
            Finset.sum_congr rfl fun g _ => hcJ_bd g
          rw [hsplit_LHS, Finset.sum_eq_zero hcancel_j, add_zero, hmain_i0] at heq_all
          rw [heq_all, hRHS]
        exact ⟨cJ, hcJ_supp, hcJ_bd, hrain_one⟩
      refine ⟨fun J => if h : J ⊆ I ∧ J.card = m + 1 then (hstep_J J h.1 h.2).choose else ch0 J, ?_⟩
      intro J hJI hJle
      by_cases hcard : J.card = m + 1
      · have hspec := (hstep_J J hJI hcard).choose_spec
        have hcond : J ⊆ I ∧ J.card = m + 1 := ⟨hJI, hcard⟩
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          dsimp only at hf
          rw [dif_pos hcond] at hf
          have := hspec.1 f hf
          exact ⟨this.1, by omega, this.2.2⟩
        · intro g
          dsimp only
          rw [dif_pos hcond, hspec.2.1 g]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hc_e : (J.erase i).card = m := by rw [Finset.card_erase_of_mem hi]; omega
          rw [dif_neg (by intro hh; omega)]
        · dsimp only
          rw [dif_pos hcond]
          exact hspec.2.2
      · have hlt : J.card ≤ m := by omega
        have hspec := hch0 J hJI hlt
        have hcond : ¬ (J ⊆ I ∧ J.card = m + 1) := fun hh => hcard hh.2
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          dsimp only at hf
          rw [dif_neg hcond] at hf
          exact hspec.1 f hf
        · intro g
          dsimp only
          rw [dif_neg hcond, hspec.2.1 g]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hc_e : (J.erase i).card ≤ m := by
            have := Finset.card_erase_of_mem hi; omega
          rw [dif_neg (by intro hh; omega)]
        · dsimp only
          rw [dif_neg hcond]
          exact hspec.2.2
  obtain ⟨ch, hch⟩ := hstrong I.card
  have hI := hch I (Finset.Subset.refl I) le_rfl
  have hne_z : (∑ f ∈ (I.biUnion P).powerset.filter (fun f => ∀ i ∈ I, (f ∩ P i).card = 1), ch I f) ≠ 0 := by
    rw [hI.2.2]; decide
  obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_z
  obtain ⟨hS_sub, _, hS_ind⟩ := hI.1 S hS_ne
  exact ⟨S, hS_sub, hS_ind, (Finset.mem_filter.mp hS_mem).2⟩

end H2Wave2_251558

namespace H2Wave36TripleLists_251558

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {P : G.Walk s t}

open H2Wave2_251558

variable {ι : Type} [DecidableEq ι] {L : ℕ}

theorem bounded_lists (I : Finset ι) (A : ι → Finset ℕ)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (A x) (A y))
    (hn : ∀ J ⊆ I, J.Nonempty → 3 * J.card - 2 ≤ (J.biUnion A).card)
    (hb : ∀ x ∈ I, ∀ a ∈ A x, 1 < a ∧ a + 1 < L) (hl : 2 ≤ L) :
    ∃ T, PathIndep T ∧ 0 ∈ T ∧ L ∈ T ∧ (∀ a ∈ T, a ≤ L) ∧
      (∀ x ∈ I, ∃ i ∈ T, i ∈ A x) ∧ (∀ i ∈ T, i = 0 ∨ i = L ∨ i ∈ I.biUnion A) := by
  obtain ⟨S,hs,hi,hh⟩ := rainbow_path_indep_transversal I A hd hn
  have hb' : ∀ i ∈ S, 1 < i ∧ i + 1 < L := by
    intro i h
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp (hs h)
    exact hb x hx i hix
  refine ⟨insert 0 (insert L S),?_,by simp,by simp,?_,?_,?_⟩
  · intro i h1 h2
    simp only [Finset.mem_insert] at h1 h2
    rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2
    all_goals first
      | exact hi i h1 h2
      | have := hb' i h1
        omega
      | have := hb' (i+1) h2
        omega
      | omega
  · intro a ha
    simp only [Finset.mem_insert] at ha
    rcases ha with h|h|h
    · omega
    · omega
    have := hb' a h
    omega
  · intro x hx
    obtain ⟨i,hi'⟩ := Finset.card_pos.mp (by rw [hh x hx]; decide : 0 < (S ∩ A x).card)
    exact ⟨i,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hi').1),
      (Finset.mem_inter.mp hi').2⟩
  · intro i h
    simp only [Finset.mem_insert] at h
    exact h.imp_right (fun h => h.imp_right (fun h => hs h))

theorem disjoint_triples (I : Finset ι) (A : ι → Finset ℕ)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (A x) (A y))
    (hn : ∀ x ∈ I, 3 ≤ (A x).card)
    (hb : ∀ x ∈ I, ∀ a ∈ A x, 0 < a ∧ a < L) (hl : 2 ≤ L) :
    ∃ T, PathIndep T ∧ 0 ∈ T ∧ L ∈ T ∧ (∀ a ∈ T, a ≤ L) ∧
      ∀ x ∈ I, ∃ i ∈ T, i ∈ A x := by
  let W : Finset ℕ := {1,L-1}
  let D := fun x => A x \ W
  have hD : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (D x) (D y) :=
    fun x hx y hy h => (hd x hx y hy h).mono Finset.sdiff_subset Finset.sdiff_subset
  have hm : ∀ J ⊆ I, J.Nonempty → 3 * J.card - 2 ≤ (J.biUnion D).card := by
    intro J h _
    have he : J.biUnion D = J.biUnion A \ W := by
      ext z
      simp only [Finset.mem_biUnion,D,Finset.mem_sdiff]
      aesop
    have h0 : (J : Set ι).PairwiseDisjoint A :=
      fun _ hi _ hj hne => hd _ (h hi) _ (h hj) hne
    have hc : 3 * J.card ≤ (J.biUnion A).card := by
      rw [Finset.card_biUnion h0]
      calc
        _ = ∑ _x ∈ J, (3 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x hx => hn x (h hx)
    have hw : W.card ≤ 2 := by
      have h1 := Finset.card_insert_le 1 ({L-1} : Finset ℕ)
      simpa only [Finset.card_singleton] using h1
    rw [he,Finset.card_sdiff]
    have := Finset.card_le_card (show W ∩ J.biUnion A ⊆ W from Finset.inter_subset_left)
    omega
  have hD' : ∀ x ∈ I, ∀ a ∈ D x, 1 < a ∧ a + 1 < L := by
    intro x hx a ha
    obtain ⟨ha',ha''⟩ := Finset.mem_sdiff.mp ha
    have := hb x hx a ha'
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at ha''
    omega
  obtain ⟨T,hi,h0,ht,ht',hc,_⟩ := bounded_lists I D hD hm hD' hl
  refine ⟨T,hi,h0,ht,ht',fun x hx => ?_⟩
  obtain ⟨i,hi',hi''⟩ := hc x hx
  exact ⟨i,hi', (Finset.mem_sdiff.mp hi'').1⟩

end H2Wave36TripleLists_251558

namespace H2Wave36CoverCase_251558

open SimpleGraph
open H2Wave36TripleLists_251558

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {P : G.Walk s t}

open H2Wave2_251558

def Thin (P : G.Walk s t) : Prop :=
  ∃ f : ℕ → V,
    (∀ i, 0 < i → i < P.length → f i ∉ P.support ∧ G.Adj (P.getVert i) (f i)) ∧
    (∀ i, 0 < i → i < P.length →
      3 ≤ {j | j ≤ P.length ∧ (j = 0 ∨ j = P.length ∨ f j = f i) ∧ G.Adj (P.getVert j) (f i)}.ncard)

theorem span_bound
    (hb : ∀ u v, G.Adj u v → s(u,v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hd : ∀ u : V, 3 ≤ G.degree u) : 2 ≤ P.length := by
  have h : ∃ v, G.neighborFinset v ⊆ P.support.toFinset := by
    by_cases hc : ∀ x : V, x ∈ P.support
    · exact ⟨s,fun x _ => List.mem_toFinset.mpr (hc x)⟩
    push Not at hc
    obtain ⟨o,ho⟩ := hc
    refine ⟨o,fun y hy => List.mem_toFinset.mpr ?_⟩
    exact (hb y o ((G.mem_neighborFinset o y).mp hy).symm
      (fun he => ho (P.snd_mem_support_of_mem_edges he))).mpr ho
  obtain ⟨v,hv⟩ := h
  have hi := Finset.card_le_card hv
  rw [G.card_neighborFinset_eq_degree] at hi
  have hs := List.toFinset_card_le P.support
  rw [P.length_support] at hs
  have := hd v
  omega

omit [Fintype V] in
theorem thin_hits (hf : Thin P) (hl : 2 ≤ P.length) :
    ∃ T, PathIndep T ∧ 0 ∈ T ∧ P.length ∈ T ∧ (∀ a ∈ T, a ≤ P.length) ∧
      ∀ i, 0 < i → i < P.length →
        ∃ o ∉ P.support, G.Adj (P.getVert i) o ∧ ∃ j ∈ T, G.Adj o (P.getVert j) := by
  classical
  obtain ⟨f,hf,hc⟩ := hf
  let I := (Finset.Ioo 0 P.length).image f |>.filter
    (fun o => ¬G.Adj (P.getVert 0) o ∧ ¬G.Adj (P.getVert P.length) o)
  let A := fun o => (Finset.Ioo 0 P.length).filter (fun j => f j = o)
  have hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (A x) (A y) := by
    intro x _ y _ h
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hn : ∀ o ∈ I, 3 ≤ (A o).card := by
    intro o ho
    obtain ⟨hmem,hs,ht⟩ := Finset.mem_filter.mp ho
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hil,hir⟩ := Finset.mem_Ioo.mp hi
    rw [← Set.ncard_coe_finset]
    refine (hc i hil hir).trans (Set.ncard_le_ncard ?_)
    intro j hj
    obtain ⟨hjl,hj,hja⟩ := hj
    have h0 : j ≠ 0 := fun he => hs (he ▸ hja)
    have ht' : j ≠ P.length := fun he => ht (he ▸ hja)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,
      (hj.resolve_left h0).resolve_left ht'⟩
  obtain ⟨T,hi,h0,ht,hT,hh⟩ := disjoint_triples I A hd hn
    (fun _ _ _ h => Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1) hl
  refine ⟨T,hi,h0,ht,hT,fun i hi hl => ⟨f i,(hf i hi hl).1,(hf i hi hl).2,?_⟩⟩
  by_cases h : G.Adj (P.getVert 0) (f i)
  · exact ⟨0,h0,h.symm⟩
  by_cases h' : G.Adj (P.getVert P.length) (f i)
  · exact ⟨P.length,ht,h'.symm⟩
  obtain ⟨j,hj,hj'⟩ := hh (f i) (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_Ioo.mpr ⟨hi,hl⟩,rfl⟩,h,h'⟩)
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hj'
  obtain ⟨ha,hb⟩ := Finset.mem_Ioo.mp hm
  exact ⟨j,hj,he ▸ (hf j ha hb).2.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem hits_close (hp : P.IsPath) (hl : 2 ≤ P.length)
    {T : Finset ℕ} (hi : PathIndep T) (h0 : 0 ∈ T) (ht : P.length ∈ T)
    (hT : ∀ a ∈ T, a ≤ P.length)
    (hh : ∀ i, 0 < i → i < P.length →
      ∃ o ∉ P.support, G.Adj (P.getVert i) o ∧ ∃ j ∈ T, G.Adj o (P.getVert j)) :
    let E (S : Finset V) j := ∃ i k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧
      P.getVert k ∈ S ∧ P.getVert j ∉ S ∧ (P.getVert (j-1) ∈ S ∨ P.getVert (j+1) ∈ S)
    ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u,v) ∈ P.edges → v ∉ S) ∧
      (∃ j, E S j) ∧ (∀ j, E S j → ∃ o ∉ P.support, G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u) := by
  have hx : ∀ j ≤ P.length, P.getVert j ∈ T.image P.getVert ↔ j ∈ T := by
    intro j hj
    refine ⟨fun h => ?_,fun h => Finset.mem_image.mpr ⟨j,h,rfl⟩⟩
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact hp.getVert_injOn (hT i hi) hj he ▸ hi
  have h0' := (hx 0 (by omega)).mpr h0
  refine ⟨T.image P.getVert,?_,?_,⟨1,0,P.length,by omega,by omega,le_rfl,h0',
    (hx _ le_rfl).mpr ht,fun h => hi 0 h0 ((hx 1 (by omega)).mp h),Or.inl h0'⟩,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact P.getVert_mem_support _
  · intro u hu v he hv
    obtain ⟨j,hj,he⟩ := P.mk_mem_edges_iff_exists.mp he
    rcases Sym2.eq_iff.mp he with ⟨he1,he2⟩|⟨he1,he2⟩
    · exact hi j ((hx j hj.le).mp (he1.symm ▸ hu)) ((hx (j+1) hj).mp (he2.symm ▸ hv))
    · exact hi j ((hx j hj.le).mp (he1.symm ▸ hv)) ((hx (j+1) hj).mp (he2.symm ▸ hu))
  · rintro j ⟨i,k,hij,hjk,hk,_⟩
    obtain ⟨o,ho,ha,a,hb,he⟩ := hh j (by omega) (by omega)
    exact ⟨o,ho,ha,P.getVert a,(hx a (hT a hb)).mpr hb,he⟩

end H2Wave36CoverCase_251558

open H2Wave36CoverCase_251558

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ G _ s t P
  dsimp only
  intro _ hd hp hb _ hn hf
  have hl := span_bound hb (fun v => hd ▸ G.minDegree_le_degree v)
  obtain ⟨T,hi,h0,ht,hT,hh⟩ := thin_hits (P := P) hf hl
  exact (hn (hits_close hp hl hi h0 ht hT hh)).elim
