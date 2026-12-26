import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves OMA.R_mo_196319_R1_H4_R1_H3_R1.H3: Brooks theorem for maximum degree at most 10
and K11-free finite unit-distance graphs in 9-dimensional Euclidean space.
The proof works via pure Finset separations (IsConn):
1. Greedy extension along maximal connected proper subsets containing a root r.
2. Reduction to connected, 10-regular, 2-connected K11-free graphs.
3. Existence of a non-adjacent cherry x - a - y with V \ {x, y} connected:
   - In the 3-connected case, any non-adjacent pair at distance 2 works.
   - In the 2-cut case, taking a minimum-cardinality separated piece C of V \ {a, b}
     yields neighbors x ∈ C and y ∈ D of a whose removal keeps V \ {x, y} connected.
4. Coloring x and y with color 0 and greedily extending through V \ {x, y} toward a.
-/

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H3

open Metric Finset OMA.S_mo_196319
open scoped Classical

private def Adj (x y : Space 9) : Prop := dist x y = 1

private lemma adj_irrefl (x : Space 9) : ¬ Adj x x := by
  simp [Adj]

private lemma adj_symm {x y : Space 9} (h : Adj x y) : Adj y x := by
  simpa [Adj, dist_comm] using h

private lemma adj_ne {x y : Space 9} (h : Adj x y) : x ≠ y := by
  intro heq; subst heq; exact adj_irrefl x h

private def IsConn (U : Finset (Space 9)) : Prop :=
  ∀ S ⊆ U, S.Nonempty → (U \ S).Nonempty → ∃ u ∈ S, ∃ v ∈ U \ S, Adj u v

private lemma isConn_singleton (r : Space 9) : IsConn ({r} : Finset (Space 9)) := by
  intro S hS hSne hDne
  obtain ⟨u, hu⟩ := hSne
  have hur : u = r := Finset.mem_singleton.mp (hS hu)
  obtain ⟨v, hv⟩ := hDne
  have hvr : v = r := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1
  exact False.elim ((Finset.mem_sdiff.mp hv).2 (by rw [hvr, ← hur]; exact hu))

private lemma isConn_insert {U : Finset (Space 9)} {v u : Space 9}
    (hconn : IsConn U) (hv : v ∉ U) (hu : u ∈ U) (huv : Adj u v) :
    IsConn (insert v U) := by
  intro S hS hSne hDne
  by_cases hvS : v ∈ S
  · let T := insert v U \ S
    by_cases hS' : (S.erase v).Nonempty
    · have hUdiff : U \ (S.erase v) = T := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxU, hxnot⟩
          refine ⟨Or.inr hxU, fun hxS => hxnot ⟨fun hxv => hv (hxv ▸ hxU), hxS⟩⟩
        · rintro ⟨rfl | hxU, hxnS⟩
          · exact False.elim (hxnS hvS)
          · exact ⟨hxU, fun h => hxnS h.2⟩
      have hS'_sub : S.erase v ⊆ U := by
        intro x hx
        have hxv := (Finset.mem_erase.mp hx).1
        have hxS := (Finset.mem_erase.mp hx).2
        rcases Finset.mem_insert.mp (hS hxS) with rfl | hxU
        · exact False.elim (hxv rfl)
        · exact hxU
      obtain ⟨a, ha, b, hb, hab⟩ := hconn (S.erase v) hS'_sub hS' (hUdiff ▸ hDne)
      rw [hUdiff] at hb
      exact ⟨a, Finset.mem_of_mem_erase ha, b, hb, hab⟩
    · have huT : u ∈ T := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu, ?_⟩
        intro huS
        have huv_ne : u ≠ v := fun h => hv (h ▸ hu)
        exact hS' ⟨u, Finset.mem_erase.mpr ⟨huv_ne, huS⟩⟩
      exact ⟨v, hvS, u, huT, adj_symm huv⟩
  · have hS_sub : S ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp (hS hx) with rfl | hxU
      · exact False.elim (hvS hx)
      · exact hxU
    by_cases hUS : (U \ S).Nonempty
    · obtain ⟨a, ha, b, hb, hab⟩ := hconn S hS_sub hSne hUS
      exact ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hb).1,
        (Finset.mem_sdiff.mp hb).2⟩, hab⟩
    · have huS : u ∈ S := by
        by_contra hunS
        exact hUS ⟨u, Finset.mem_sdiff.mpr ⟨hu, hunS⟩⟩
      exact ⟨u, huS, v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v U, hvS⟩, huv⟩

private lemma exists_noncut_leaf {U : Finset (Space 9)} {r : Space 9}
    (hconn : IsConn U) (hr : r ∈ U) (hcard : 2 ≤ U.card) :
    ∃ v ∈ U, v ≠ r ∧ IsConn (U.erase v) ∧ ∃ u ∈ U.erase v, Adj v u := by
  let Cands : Finset (Finset (Space 9)) :=
    U.powerset.filter (fun A => A ⊂ U ∧ r ∈ A ∧ IsConn A)
  have hsing_ss : ({r} : Finset (Space 9)) ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hr, ?_⟩
    intro heq
    have := congrArg Finset.card heq
    simp at this
    omega
  have hCands_ne : Cands.Nonempty :=
    ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsing_ss.subset, hsing_ss,
      Finset.mem_singleton_self r, isConn_singleton r⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
  have hA_spec := (Finset.mem_filter.mp hA_mem).2
  have hAss : A ⊂ U := hA_spec.1
  have hrA : r ∈ A := hA_spec.2.1
  have hAconn : IsConn A := hA_spec.2.2
  have hAne : A.Nonempty := ⟨r, hrA⟩
  have hUdiff_ne : (U \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hAss.2 h)
  obtain ⟨u, huA, v, hvUA, huv⟩ := hconn A hAss.subset hAne hUdiff_ne
  have hvU : v ∈ U := (Finset.mem_sdiff.mp hvUA).1
  have hvnA : v ∉ A := (Finset.mem_sdiff.mp hvUA).2
  have hvr : v ≠ r := fun h => hvnA (h ▸ hrA)
  let A' := insert v A
  have hA'_sub : A' ⊆ U := Finset.insert_subset_iff.mpr ⟨hvU, hAss.subset⟩
  have hA'_conn : IsConn A' := isConn_insert hAconn hvnA huA huv
  have hA'_eq : A' = U := by
    by_contra hne
    have hA'_ss : A' ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub, hne⟩
    have hA'_mem : A' ∈ Cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA'_sub, hA'_ss,
        Finset.mem_insert_of_mem hrA, hA'_conn⟩
    have hle := hA_max A' hA'_mem
    rw [Finset.card_insert_of_notMem hvnA] at hle
    omega
  have hA_eq_erase : A = U.erase v := by
    rw [← hA'_eq, Finset.erase_insert hvnA]
  refine ⟨v, hvU, hvr, hA_eq_erase ▸ hAconn, u, hA_eq_erase ▸ huA, adj_symm huv⟩

private lemma greedy_extend (F : Finset (Space 9))
    (hdeg : ∀ x ∈ F, (F.filter (fun y => Adj x y)).card ≤ 10)
    (r : Space 9)
    (U : Finset (Space 9)) (hUF : U ⊆ F) (hrU : r ∈ U) (hconn : IsConn U)
    (c₀ : Space 9 → Fin 10)
    (hc₀ : ∀ x ∈ F \ U, ∀ y ∈ F \ U, Adj x y → c₀ x ≠ c₀ y)
    (hr_spare : ∀ c : Space 9 → Fin 10,
      (∀ x ∈ F \ U, c x = c₀ x) →
      ((F.filter (fun y => Adj r y)).image c).card < 10) :
    ∃ c : Space 9 → Fin 10,
      (∀ x ∈ F \ U, c x = c₀ x) ∧
      (∀ x ∈ F, ∀ y ∈ F, Adj x y → c x ≠ c y) := by
  induction hN : U.card using Nat.strong_induction_on generalizing U c₀ with
  | _ n ih =>
    by_cases h1 : U.card ≤ 1
    · have hU_eq : U = {r} := by
        have h1eq : U.card = 1 := le_antisymm h1 (Finset.card_pos.mpr ⟨r, hrU⟩)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1eq
        rw [ha] at hrU
        rw [← Finset.mem_singleton.mp hrU] at ha
        exact ha
      have hused_lt : ((F.filter (fun y => Adj r y)).image c₀).card <
          (Finset.univ : Finset (Fin 10)).card := by
        simpa using hr_spare c₀ (fun _ _ => rfl)
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun x => if x = r then col else c₀ x, ?_, ?_⟩
      · intro x hx
        have hxr : x ≠ r := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hrU)
        simp [if_neg hxr]
      · intro x hx y hy hxy
        by_cases hxr : x = r
        · subst hxr
          by_cases hyr : y = x
          · subst hyr; exact False.elim (adj_irrefl _ hxy)
          · simp only [ite_true, if_neg hyr]
            intro heq
            apply hcol
            rw [heq]
            exact Finset.mem_image_of_mem c₀ (Finset.mem_filter.mpr ⟨hy, hxy⟩)
        · by_cases hyr : y = r
          · subst hyr
            simp only [if_neg hxr, ite_true]
            intro heq
            apply hcol
            rw [← heq]
            exact Finset.mem_image_of_mem c₀ (Finset.mem_filter.mpr ⟨hx, adj_symm hxy⟩)
          · simp only [if_neg hxr, if_neg hyr]
            have hxFU : x ∈ F \ U := Finset.mem_sdiff.mpr ⟨hx, by rw [hU_eq]; simp [hxr]⟩
            have hyFU : y ∈ F \ U := Finset.mem_sdiff.mpr ⟨hy, by rw [hU_eq]; simp [hyr]⟩
            exact hc₀ x hxFU y hyFU hxy
    · have h2 : 2 ≤ U.card := by omega
      obtain ⟨v, hvU, hvr, hconn', u, huU', hvu⟩ := exists_noncut_leaf hconn hrU h2
      let U' := U.erase v
      have hU'F : U' ⊆ F := (Finset.erase_subset v U).trans hUF
      have hrU' : r ∈ U' := Finset.mem_erase.mpr ⟨hvr.symm, hrU⟩
      have hvF : v ∈ F := hUF hvU
      have hcard_lt : U'.card < n := by rw [← hN]; exact Finset.card_erase_lt_of_mem hvU
      let Nv_col : Finset (Space 9) := (F \ U).filter (fun y => Adj v y)
      have hNv_lt : Nv_col.card < 10 := by
        have huF : u ∈ F := hU'F huU'
        have huU : u ∈ U := Finset.mem_of_mem_erase huU'
        have hun : u ∉ Nv_col := by simp [Nv_col, huU]
        have hsub : insert u Nv_col ⊆ F.filter (fun y => Adj v y) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_filter.mpr ⟨huF, hvu⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy').1).1,
              (Finset.mem_filter.mp hy').2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hun] at hle
        have := hdeg v hvF
        omega
      have hused_lt : (Nv_col.image c₀).card < (Finset.univ : Finset (Fin 10)).card := by
        calc
          (Nv_col.image c₀).card ≤ Nv_col.card := Finset.card_image_le
          _ < 10 := hNv_lt
          _ = (Finset.univ : Finset (Fin 10)).card := by simp
      obtain ⟨colv, -, hcolv⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let c₁ : Space 9 → Fin 10 := fun x => if x = v then colv else c₀ x
      have hc₁ : ∀ x ∈ F \ U', ∀ y ∈ F \ U', Adj x y → c₁ x ≠ c₁ y := by
        intro x hx y hy hxy
        by_cases hxv : x = v
        · subst hxv
          by_cases hyv : y = x
          · subst hyv; exact False.elim (adj_irrefl _ hxy)
          · simp only [c₁, ite_true, if_neg hyv]
            intro heq
            have hyFU : y ∈ F \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
              fun hyU => (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr ⟨hyv, hyU⟩)⟩
            apply hcolv
            rw [heq]
            exact Finset.mem_image_of_mem c₀ (Finset.mem_filter.mpr ⟨hyFU, hxy⟩)
        · by_cases hyv : y = v
          · subst hyv
            simp only [c₁, if_neg hxv, ite_true]
            intro heq
            have hxFU : x ∈ F \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
              fun hxU => (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mpr ⟨hxv, hxU⟩)⟩
            apply hcolv
            rw [← heq]
            exact Finset.mem_image_of_mem c₀ (Finset.mem_filter.mpr ⟨hxFU, adj_symm hxy⟩)
          · simp only [c₁, if_neg hxv, if_neg hyv]
            have hxFU : x ∈ F \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
              fun hxU => (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mpr ⟨hxv, hxU⟩)⟩
            have hyFU : y ∈ F \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
              fun hyU => (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mpr ⟨hyv, hyU⟩)⟩
            exact hc₀ x hxFU y hyFU hxy
      have hFU_sub : F \ U ⊆ F \ U' := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
          fun hxU' => (Finset.mem_sdiff.mp hx).2 (Finset.mem_of_mem_erase hxU')⟩
      have hr_spare' : ∀ c : Space 9 → Fin 10,
          (∀ x ∈ F \ U', c x = c₁ x) →
          ((F.filter (fun y => Adj r y)).image c).card < 10 := by
        intro c hc
        apply hr_spare c
        intro x hx
        have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hvU)
        rw [hc x (hFU_sub hx)]
        simp [c₁, if_neg hxv]
      obtain ⟨c, hc_agree, hc_prop⟩ := ih U'.card hcard_lt U' hU'F hrU' hconn' c₁ hc₁ hr_spare' rfl
      refine ⟨c, ?_, hc_prop⟩
      intro x hx
      have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hvU)
      rw [hc_agree x (hFU_sub hx)]
      simp [c₁, if_neg hxv]

private lemma exists_cherry_of_two_conn (F : Finset (Space 9)) (hFne : F.Nonempty)
    (hconn : IsConn F)
    (hreg : ∀ x ∈ F, (F.filter (fun y => Adj x y)).card = 10)
    (hclique : ∀ K ⊆ F, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Adj x y) → K.card ≤ 10)
    (h2conn : ∀ u ∈ F, IsConn (F.erase u)) :
    ∃ a ∈ F, ∃ x ∈ F, ∃ y ∈ F,
      x ≠ y ∧ ¬ Adj x y ∧ Adj a x ∧ Adj a y ∧ IsConn ((F.erase x).erase y) := by
  by_cases h3conn : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → IsConn ((F.erase u).erase v)
  · -- 3-connected case: any vertex x has |insert x N(x)| = 11 < |F|
    obtain ⟨x, hxF⟩ := hFne
    let Nx := F.filter (fun y => Adj x y)
    have hxnNx : x ∉ Nx := by simp [Nx, adj_irrefl]
    let S := insert x Nx
    have hSF : S ⊆ F := Finset.insert_subset_iff.mpr ⟨hxF, Finset.filter_subset _ F⟩
    have hScard : S.card = 11 := by
      rw [Finset.card_insert_of_notMem hxnNx, hreg x hxF]
    have hF12 : 12 ≤ F.card := by
      have h11 : 11 ≤ F.card := hScard ▸ Finset.card_le_card hSF
      by_contra hlt
      have hF11 : F.card = 11 := by omega
      have hall : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Adj u v := by
        intro u hu v hv huv
        have hsub : F.filter (fun w => Adj u w) ⊆ F.erase u := by
          intro w hw
          have h1 := (Finset.mem_filter.mp hw).1
          have h2 := (Finset.mem_filter.mp hw).2
          exact Finset.mem_erase.mpr ⟨(adj_ne h2).symm, h1⟩
        have hcard_eq : (F.filter (fun w => Adj u w)).card = (F.erase u).card := by
          rw [hreg u hu, Finset.card_erase_of_mem hu, hF11]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        have hv' : v ∈ F.filter (fun w => Adj u w) := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        exact (Finset.mem_filter.mp hv').2
      have := hclique F Subset.rfl hall
      omega
    have hDne : (F \ S).Nonempty := by
      rw [← Finset.card_pos]
      have hadd := Finset.card_sdiff_add_card_eq_card hSF
      omega
    obtain ⟨a, haS, y, hyFS, hay⟩ := hconn S hSF ⟨x, Finset.mem_insert_self x Nx⟩ hDne
    have hyF : y ∈ F := (Finset.mem_sdiff.mp hyFS).1
    have hynS : y ∉ S := (Finset.mem_sdiff.mp hyFS).2
    have hxy_ne : x ≠ y := fun h => hynS (h ▸ Finset.mem_insert_self x Nx)
    have hxy_nadj : ¬ Adj x y := fun h =>
      hynS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyF, h⟩))
    have hax_ne : a ≠ x := fun h => hxy_nadj (h ▸ hay)
    have haNx : a ∈ Nx := (Finset.mem_insert.mp haS).resolve_left hax_ne
    have haF : a ∈ F := (Finset.mem_filter.mp haNx).1
    have hax : Adj a x := adj_symm (Finset.mem_filter.mp haNx).2
    exact ⟨a, haF, x, hxF, y, hyF, hxy_ne, hxy_nadj, hax, hay, h3conn x hxF y hyF hxy_ne⟩
  · -- 2-cut case: pick minimum-cardinality separated piece C of F \ {a, b}
    push Not at h3conn
    let IsPiece (C : Finset (Space 9)) : Prop :=
      C.Nonempty ∧ ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ a ∉ C ∧ b ∉ C ∧
        (((F.erase a).erase b) \ C).Nonempty ∧
        ∀ u ∈ C, ∀ v ∈ ((F.erase a).erase b) \ C, ¬ Adj u v
    let Cands : Finset (Finset (Space 9)) := F.powerset.filter IsPiece
    have hCands_ne : Cands.Nonempty := by
      rcases h3conn with ⟨a, haF, b, hbF, hab, hdis⟩
      unfold IsConn at hdis
      push Not at hdis
      rcases hdis with ⟨C, hCsub, hCne, hDne, hnoedge⟩
      have hCF : C ⊆ F := hCsub.trans ((Finset.erase_subset b _).trans (Finset.erase_subset a F))
      have hanC : a ∉ C := fun h => by
        have := Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub h))
        exact this.1 rfl
      have hbnC : b ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
      exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCF,
        hCne, a, haF, b, hbF, hab, hanC, hbnC, hDne, hnoedge⟩⟩
    obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image Cands Finset.card hCands_ne
    have hCF : C ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
    rcases (Finset.mem_filter.mp hC_mem).2 with ⟨hCne, a, haF, b, hbF, hab, hanC, hbnC, hDne, hnoCD⟩
    let D : Finset (Space 9) := ((F.erase a).erase b) \ C
    have hDF : D ⊆ F := fun z hz =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1)
    have hC_sub_eb : C ⊆ F.erase b := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hbnC (h ▸ hz), hCF hz⟩
    have ha_in_ebC : a ∈ (F.erase b) \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hab, haF⟩, hanC⟩
    -- Find neighbor x ∈ C of a using 2-connectedness (F.erase b is connected)
    obtain ⟨x, hxC, w₁, hw₁, hxw₁⟩ := h2conn b hbF C hC_sub_eb hCne ⟨a, ha_in_ebC⟩
    have hw₁_eq_a : w₁ = a := by
      by_contra hne
      have hw₁D : w₁ ∈ D := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw₁).1).1,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw₁).1⟩⟩,
          (Finset.mem_sdiff.mp hw₁).2⟩
      exact hnoCD x hxC w₁ hw₁D hxw₁
    have hax : Adj a x := adj_symm (hw₁_eq_a ▸ hxw₁)
    have hxF : x ∈ F := hCF hxC
    -- Find neighbor y ∈ D of a using 2-connectedness (F.erase b is connected)
    have hD_sub_eb : D ⊆ F.erase b := fun z hz =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1, hDF hz⟩
    have ha_in_ebD : a ∈ (F.erase b) \ D :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hab, haF⟩, fun h =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1)).1 rfl⟩
    obtain ⟨y, hyD, w₂, hw₂, hyw₂⟩ := h2conn b hbF D hD_sub_eb hDne ⟨a, ha_in_ebD⟩
    have hw₂_eq_a : w₂ = a := by
      by_contra hne
      have hw₂C : w₂ ∈ C := by
        by_contra hnotC
        have hw₂D : w₂ ∈ D := Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw₂).1).1,
            Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw₂).1⟩⟩,
            hnotC⟩
        exact (Finset.mem_sdiff.mp hw₂).2 hw₂D
      exact hnoCD w₂ hw₂C y hyD (adj_symm hyw₂)
    have hay : Adj a y := adj_symm (hw₂_eq_a ▸ hyw₂)
    have hyF : y ∈ F := hDF hyD
    have hxy_ne : x ≠ y := fun h => (Finset.mem_sdiff.mp hyD).2 (h ▸ hxC)
    have hxy_nadj : ¬ Adj x y := hnoCD x hxC y hyD
    -- C.erase x is nonempty because deg(x) = 10 > 2
    have hCx_ne : (C.erase x).Nonempty := by
      by_contra hemp
      have hCx0 : C.erase x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hNx_sub : F.filter (fun z => Adj x z) ⊆ {a, b} := by
        intro z hz
        have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
        have hxz : Adj x z := (Finset.mem_filter.mp hz).2
        by_cases hza : z = a
        · simp [hza]
        · by_cases hzb : z = b
          · simp [hzb]
          · exfalso
            by_cases hzC : z ∈ C
            · have hzx : z ≠ x := (adj_ne hxz).symm
              have hmem : z ∈ C.erase x := Finset.mem_erase.mpr ⟨hzx, hzC⟩
              rw [hCx0] at hmem
              exact Finset.notMem_empty z hmem
            · have hzD : z ∈ D := Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzF⟩⟩, hzC⟩
              exact hnoCD x hxC z hzD hxz
      have hle := Finset.card_le_card hNx_sub
      rw [hreg x hxF] at hle
      have h2 : ({a, b} : Finset (Space 9)).card ≤ 2 := Finset.card_le_two
      omega
    -- Core separation contradiction when a ∈ S
    have hno_sep_a : ∀ S ⊆ (F.erase x).erase y, S.Nonempty → (((F.erase x).erase y) \ S).Nonempty →
        a ∈ S → (∀ u ∈ S, ∀ v ∈ ((F.erase x).erase y) \ S, ¬ Adj u v) → False := by
      intro S hSsub _ hTne haS hnoST
      let T := ((F.erase x).erase y) \ S
      have hxa : x ≠ a := (adj_ne hax).symm
      have hxb : x ≠ b := fun h => hbnC (h ▸ hxC)
      have hya : y ≠ a := (adj_ne hay).symm
      have hyb : y ≠ b := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1
      have hb_in_Fxy : b ∈ (F.erase x).erase y :=
        Finset.mem_erase.mpr ⟨hyb.symm, Finset.mem_erase.mpr ⟨hxb.symm, hbF⟩⟩
      by_cases hbS : b ∈ S
      · -- Both a and b are in S; T is disjoint from {a, b, x, y}
        by_cases hTC : (T ∩ C).Nonempty
        · -- T ∩ C is separated from a by {x}, contradicting 2-connectedness at x
          have hTC_sub : T ∩ C ⊆ F.erase x := fun z hz =>
            Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1
          have ha_in_rem : a ∈ (F.erase x) \ (T ∩ C) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa.symm, haF⟩, fun h => hanC (Finset.mem_inter.mp h).2⟩
          obtain ⟨u, huTC, v, hv_rem, huv⟩ := h2conn x hxF (T ∩ C) hTC_sub hTC ⟨a, ha_in_rem⟩
          have huT : u ∈ T := (Finset.mem_inter.mp huTC).1
          have huC : u ∈ C := (Finset.mem_inter.mp huTC).2
          have hvF : v ∈ F := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv_rem).1
          have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv_rem).1).1
          have hvy : v ≠ y := fun h => hnoCD u huC y hyD (h ▸ huv)
          have hvFxy : v ∈ (F.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvF⟩⟩
          by_cases hvS : v ∈ S
          · exact hnoST v hvS u huT (adj_symm huv)
          · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨hvFxy, hvS⟩
            have hvnC : v ∉ C := fun h => (Finset.mem_sdiff.mp hv_rem).2 (Finset.mem_inter.mpr ⟨hvT, h⟩)
            have hva : v ≠ a := fun h => hvS (h ▸ haS)
            have hvb : v ≠ b := fun h => hvS (h ▸ hbS)
            have hvD : v ∈ D := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvF⟩⟩, hvnC⟩
            exact hnoCD u huC v hvD huv
        · -- T ∩ C = ∅, so T ⊆ D; T is separated from a by {y}, contradicting 2-connectedness at y
          have hTD : ∀ u ∈ T, u ∈ D := by
            intro u hu
            have huFxy := (Finset.mem_sdiff.mp hu).1
            have hunS := (Finset.mem_sdiff.mp hu).2
            have huF : u ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huFxy)
            have hua : u ≠ a := fun h => hunS (h ▸ haS)
            have hub : u ≠ b := fun h => hunS (h ▸ hbS)
            have hunC : u ∉ C := fun h => hTC ⟨u, Finset.mem_inter.mpr ⟨hu, h⟩⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, huF⟩⟩, hunC⟩
          have hT_sub_ey : T ⊆ F.erase y := fun z hz =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1,
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1)⟩
          have ha_in_rem : a ∈ (F.erase y) \ T :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hya.symm, haF⟩, fun h => (Finset.mem_sdiff.mp h).2 haS⟩
          obtain ⟨u, huT, v, hv_rem, huv⟩ := h2conn y hyF T hT_sub_ey hTne ⟨a, ha_in_rem⟩
          have hvF : v ∈ F := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv_rem).1
          have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv_rem).1).1
          have hvx : v ≠ x := fun h => hnoCD x hxC u (hTD u huT) (adj_symm (h ▸ huv))
          have hvFxy : v ∈ (F.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvF⟩⟩
          have hvS : v ∈ S := by
            by_contra hvnS
            exact (Finset.mem_sdiff.mp hv_rem).2 (Finset.mem_sdiff.mpr ⟨hvFxy, hvnS⟩)
          exact hnoST v hvS u huT (adj_symm huv)
      · -- a ∈ S and b ∈ T: contradicts minimality of C!
        have hbT : b ∈ T := Finset.mem_sdiff.mpr ⟨hb_in_Fxy, hbS⟩
        by_cases hSC : (S ∩ C.erase x).Nonempty
        · let C₁ := S ∩ C.erase x
          have hC₁_sub_Cx : C₁ ⊆ C.erase x := Finset.inter_subset_right
          have hC₁_sub_F : C₁ ⊆ F := hC₁_sub_Cx.trans ((Finset.erase_subset x C).trans hCF)
          have hC₁_mem : C₁ ∈ Cands := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC₁_sub_F, hSC, a, haF, x, hxF,
              hxa.symm, fun h => hanC (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).2),
              fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl, ?_, ?_⟩
            · refine ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxb.symm, Finset.mem_erase.mpr ⟨hab.symm, hbF⟩⟩,
                fun h => hbS (Finset.mem_inter.mp h).1⟩⟩
            · intro u hu v hv huv
              have huS : u ∈ S := (Finset.mem_inter.mp hu).1
              have huC : u ∈ C := Finset.mem_of_mem_erase (Finset.mem_inter.mp hu).2
              have hvF : v ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)
              have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
              have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)).1
              by_cases hvy : v = y
              · exact hnoCD u huC y hyD (hvy ▸ huv)
              · have hvFxy : v ∈ (F.erase x).erase y :=
                  Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvF⟩⟩
                by_cases hvS : v ∈ S
                · have hvb : v ≠ b := fun h => hbS (h ▸ hvS)
                  have hvnC : v ∉ C := fun h =>
                    (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hvS, Finset.mem_erase.mpr ⟨hvx, h⟩⟩)
                  have hvD : v ∈ D := Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvF⟩⟩, hvnC⟩
                  exact hnoCD u huC v hvD huv
                · exact hnoST u huS v (Finset.mem_sdiff.mpr ⟨hvFxy, hvS⟩) huv
          have hle := hC_min C₁ hC₁_mem
          have hlt : C₁.card < C.card :=
            lt_of_le_of_lt (Finset.card_le_card hC₁_sub_Cx) (Finset.card_erase_lt_of_mem hxC)
          omega
        · -- S ∩ (C.erase x) = ∅, so C₂ = C.erase x ⊆ T
          let C₂ := C.erase x
          have hC₂_sub_T : C₂ ⊆ T := by
            intro z hz
            have hzC : z ∈ C := Finset.mem_of_mem_erase hz
            have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
            have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hyD).2 (h ▸ hzC)
            have hzFxy : z ∈ (F.erase x).erase y :=
              Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hCF hzC⟩⟩
            exact Finset.mem_sdiff.mpr ⟨hzFxy, fun hzS => hSC ⟨z, Finset.mem_inter.mpr ⟨hzS, hz⟩⟩⟩
          have hC₂_mem : C₂ ∈ Cands := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x C).trans hCF),
              hCx_ne, b, hbF, x, hxF, hxb.symm,
              fun h => hbnC (Finset.mem_of_mem_erase h),
              fun h => (Finset.mem_erase.mp h).1 rfl, ?_, ?_⟩
            · refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_erase.mpr ⟨hab, haF⟩⟩,
                fun h => hanC (Finset.mem_of_mem_erase h)⟩⟩
            · intro u hu v hv huv
              have huC : u ∈ C := Finset.mem_of_mem_erase hu
              have huT : u ∈ T := hC₂_sub_T hu
              have hvF : v ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)
              have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
              have hvb : v ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1)).1
              by_cases hvy : v = y
              · exact hnoCD u huC y hyD (hvy ▸ huv)
              · have hvFxy : v ∈ (F.erase x).erase y :=
                  Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvF⟩⟩
                by_cases hvS : v ∈ S
                · exact hnoST v hvS u huT (adj_symm huv)
                · have hva : v ≠ a := fun h => hvS (h ▸ haS)
                  have hvnC : v ∉ C := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_erase.mpr ⟨hvx, h⟩)
                  have hvD : v ∈ D := Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvF⟩⟩, hvnC⟩
                  exact hnoCD u huC v hvD huv
          have hle := hC_min C₂ hC₂_mem
          have hlt : C₂.card < C.card := Finset.card_erase_lt_of_mem hxC
          omega
    refine ⟨a, haF, x, hxF, y, hyF, hxy_ne, hxy_nadj, hax, hay, ?_⟩
    intro S hSsub hSne hTne
    by_contra hno
    push Not at hno
    have haFxy : a ∈ (F.erase x).erase y :=
      Finset.mem_erase.mpr ⟨adj_ne hay, Finset.mem_erase.mpr ⟨adj_ne hax, haF⟩⟩
    by_cases haS : a ∈ S
    · exact hno_sep_a S hSsub hSne hTne haS hno
    · let T := ((F.erase x).erase y) \ S
      have hTsub : T ⊆ (F.erase x).erase y := Finset.sdiff_subset
      have hS_eq : ((F.erase x).erase y) \ T = S := by
        ext z
        simp only [T, Finset.mem_sdiff]
        constructor
        · rintro ⟨hz, hnot⟩
          by_contra hznS
          exact hnot ⟨hz, hznS⟩
        · intro hzS
          exact ⟨hSsub hzS, fun h => h.2 hzS⟩
      have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨haFxy, haS⟩
      apply hno_sep_a T hTsub hTne (hS_eq ▸ hSne) haT
      intro u hu v hv
      rw [hS_eq] at hv
      exact fun h => hno v hv u hu (adj_symm h)

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1.H3 := by
  open Metric Finset OMA.S_mo_196319 OMA.P_mo_196319_R1_H4_R1_H3_R1_H3 in
  open scoped Classical in
  intro F
  induction hN : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hdeg hclique
    by_cases hemp : F = ∅
    · subst hemp
      exact ⟨fun _ => 0, by simp⟩
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    -- Case 1: disconnected
    by_cases hconn : IsConn F
    · -- Case 2: some vertex has degree < 10
      by_cases hlt10 : ∃ r ∈ F, (F.filter (fun y => Adj r y)).card < 10
      · rcases hlt10 with ⟨r, hrF, hrdeg⟩
        obtain ⟨c, -, hc⟩ := greedy_extend F hdeg r F Subset.rfl hrF hconn (fun _ => 0)
          (by simp) (fun c _ => lt_of_le_of_lt Finset.card_image_le hrdeg)
        exact ⟨c, hc⟩
      · have hreg : ∀ x ∈ F, (F.filter (fun y => Adj x y)).card = 10 := by
          intro x hx
          have h1 : (F.filter (fun y => Adj x y)).card ≤ 10 := hdeg x hx
          have h2 : ¬ (F.filter (fun y => Adj x y)).card < 10 := fun h => hlt10 ⟨x, hx, h⟩
          omega
        -- Case 3: has a cut-vertex u
        by_cases h2conn : ∀ u ∈ F, IsConn (F.erase u)
        · -- Case 4: connected, 10-regular, 2-connected, K11-free -> cherry + greedy extension
          obtain ⟨a, haF, x, hxF, y, hyF, hxy_ne, hxy_nadj, hax, hay, hUconn⟩ :=
            exists_cherry_of_two_conn F hFne hconn hreg hclique h2conn
          let U := (F.erase x).erase y
          have hUF : U ⊆ F := (Finset.erase_subset y _).trans (Finset.erase_subset x F)
          have haU : a ∈ U :=
            Finset.mem_erase.mpr ⟨adj_ne hay, Finset.mem_erase.mpr ⟨adj_ne hax, haF⟩⟩
          have hc₀ : ∀ u ∈ F \ U, ∀ v ∈ F \ U, Adj u v → (0 : Fin 10) ≠ 0 := by
            intro u hu v hv huv
            have hFU_sub : ∀ z ∈ F \ U, z = x ∨ z = y := by
              intro z hz
              have hzF := (Finset.mem_sdiff.mp hz).1
              have hznU := (Finset.mem_sdiff.mp hz).2
              by_cases hzx : z = x
              · exact Or.inl hzx
              · by_cases hzy : z = y
                · exact Or.inr hzy
                · exact False.elim (hznU (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzF⟩⟩))
            rcases hFU_sub u hu with rfl | rfl <;> rcases hFU_sub v hv with rfl | rfl
            · exact False.elim (adj_irrefl _ huv)
            · exact False.elim (hxy_nadj huv)
            · exact False.elim (hxy_nadj (adj_symm huv))
            · exact False.elim (adj_irrefl _ huv)
          have ha_spare : ∀ c : Space 9 → Fin 10,
              (∀ z ∈ F \ U, c z = 0) →
              ((F.filter (fun z => Adj a z)).image c).card < 10 := by
            intro c hc
            have hxFU : x ∈ F \ U := Finset.mem_sdiff.mpr ⟨hxF, fun h =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl⟩
            have hyFU : y ∈ F \ U := Finset.mem_sdiff.mpr ⟨hyF, fun h => (Finset.mem_erase.mp h).1 rfl⟩
            have hcx : c x = 0 := hc x hxFU
            have hcy : c y = 0 := hc y hyFU
            have hxNa : x ∈ F.filter (fun z => Adj a z) := Finset.mem_filter.mpr ⟨hxF, hax⟩
            have hyNa : y ∈ F.filter (fun z => Adj a z) := Finset.mem_filter.mpr ⟨hyF, hay⟩
            have himg_eq : (F.filter (fun z => Adj a z)).image c =
                ((F.filter (fun z => Adj a z)).erase y).image c := by
              ext col
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨z, hz, rfl⟩
                by_cases hzy : z = y
                · subst hzy
                  exact ⟨x, ⟨hxy_ne, hxNa⟩, hcx.trans hcy.symm⟩
                · exact ⟨z, ⟨hzy, hz⟩, rfl⟩
              · rintro ⟨z, ⟨_, hz⟩, rfl⟩
                exact ⟨z, hz, rfl⟩
            rw [himg_eq]
            calc
              (((F.filter (fun z => Adj a z)).erase y).image c).card
                  ≤ ((F.filter (fun z => Adj a z)).erase y).card := Finset.card_image_le
              _ = (F.filter (fun z => Adj a z)).card - 1 := Finset.card_erase_of_mem hyNa
              _ < 10 := by rw [hreg a haF]; omega
          obtain ⟨c, -, hc⟩ := greedy_extend F hdeg a U hUF haU hUconn (fun _ => 0) hc₀ ha_spare
          exact ⟨c, hc⟩
        · push Not at h2conn
          rcases h2conn with ⟨u, huF, hdis⟩
          unfold IsConn at hdis
          push Not at hdis
          rcases hdis with ⟨S, hSsub, hSne, hTne, hnoST⟩
          let T := (F.erase u) \ S
          let A := insert u S
          let B := insert u T
          have hunS : u ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
          have hunT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
          have hAF : A ⊆ F := Finset.insert_subset_iff.mpr ⟨huF, hSsub.trans (Finset.erase_subset u F)⟩
          have hBF : B ⊆ F := Finset.insert_subset_iff.mpr ⟨huF, Finset.sdiff_subset.trans (Finset.erase_subset u F)⟩
          have hA_lt : A.card < n := by
            obtain ⟨t, htT⟩ := hTne
            have htF : t ∈ F := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp htT).1
            have htnA : t ∉ A := by
              simp only [A, Finset.mem_insert, not_or]
              exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp htT).1).1, (Finset.mem_sdiff.mp htT).2⟩
            rw [← hN]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAF, fun h => htnA (h ▸ htF)⟩)
          have hB_lt : B.card < n := by
            obtain ⟨s, hsS⟩ := hSne
            have hsF : s ∈ F := Finset.mem_of_mem_erase (hSsub hsS)
            have hsnB : s ∉ B := by
              simp only [B, T, Finset.mem_insert, Finset.mem_sdiff, not_or]
              exact ⟨(Finset.mem_erase.mp (hSsub hsS)).1, fun h => h.2 hsS⟩
            rw [← hN]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBF, fun h => hsnB (h ▸ hsF)⟩)
          have hdegA : ∀ x ∈ A, (A.filter (fun y => dist x y = 1)).card ≤ 10 := fun x hx =>
            (Finset.card_le_card (Finset.filter_subset_filter _ hAF)).trans (hdeg x (hAF hx))
          have hdegB : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card ≤ 10 := fun x hx =>
            (Finset.card_le_card (Finset.filter_subset_filter _ hBF)).trans (hdeg x (hBF hx))
          obtain ⟨cA, hcA⟩ := ih A.card hA_lt A rfl hdegA (fun K hK => hclique K (hK.trans hAF))
          obtain ⟨cB, hcB⟩ := ih B.card hB_lt B rfl hdegB (fun K hK => hclique K (hK.trans hBF))
          let σ : Equiv.Perm (Fin 10) := Equiv.swap (cB u) (cA u)
          refine ⟨fun z => if z ∈ A then cA z else σ (cB z), ?_⟩
          intro x hx y hy hxy
          have hmemAB : ∀ z ∈ F, z ∈ A ∨ z ∈ B := by
            intro z hz
            by_cases hzu : z = u
            · exact Or.inl (hzu ▸ Finset.mem_insert_self u S)
            · by_cases hzS : z ∈ S
              · exact Or.inl (Finset.mem_insert_of_mem hzS)
              · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hz⟩, hzS⟩))
          by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
          · simp only [if_pos hxA, if_pos hyA]
            exact hcA x hxA y hyA hxy
          · simp only [if_pos hxA, if_neg hyA]
            have hyB : y ∈ B := (hmemAB y hy).resolve_left hyA
            by_cases hxu : x = u
            · subst hxu
              have hσu : σ (cB x) = cA x := Equiv.swap_apply_left (cB x) (cA x)
              rw [← hσu]
              exact fun h => hcB x (Finset.mem_insert_self x T) y hyB hxy (σ.injective h)
            · have hxS : x ∈ S := (Finset.mem_insert.mp hxA).resolve_left hxu
              have hyu : y ≠ u := fun h => hyA (h ▸ Finset.mem_insert_self u S)
              have hyT : y ∈ T := (Finset.mem_insert.mp hyB).resolve_left hyu
              exact False.elim (hnoST x hxS y hyT hxy)
          · simp only [if_neg hxA, if_pos hyA]
            have hxB : x ∈ B := (hmemAB x hx).resolve_left hxA
            by_cases hyu : y = u
            · subst hyu
              have hσu : σ (cB y) = cA y := Equiv.swap_apply_left (cB y) (cA y)
              rw [← hσu]
              exact fun h => hcB x hxB y (Finset.mem_insert_self y T) hxy (σ.injective h)
            · have hyS : y ∈ S := (Finset.mem_insert.mp hyA).resolve_left hyu
              have hxu : x ≠ u := fun h => hxA (h ▸ Finset.mem_insert_self u S)
              have hxT : x ∈ T := (Finset.mem_insert.mp hxB).resolve_left hxu
              exact False.elim (hnoST y hyS x hxT (adj_symm hxy))
          · simp only [if_neg hxA, if_neg hyA]
            have hxB : x ∈ B := (hmemAB x hx).resolve_left hxA
            have hyB : y ∈ B := (hmemAB y hy).resolve_left hyA
            exact fun h => hcB x hxB y hyB hxy (σ.injective h)
    · -- Disconnected case
      unfold IsConn at hconn
      push Not at hconn
      rcases hconn with ⟨S, hSF, hSne, hTne, hnoST⟩
      let T := F \ S
      have hTF : T ⊆ F := Finset.sdiff_subset
      have hS_lt : S.card < n := by
        obtain ⟨t, ht⟩ := hTne
        rw [← hN]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSF, fun h => (Finset.mem_sdiff.mp ht).2 (h ▸ (Finset.mem_sdiff.mp ht).1)⟩)
      have hT_lt : T.card < n := by
        obtain ⟨s, hs⟩ := hSne
        rw [← hN]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hTF, fun h => (Finset.mem_sdiff.mp (h ▸ hSF hs)).2 hs⟩)
      have hdegS : ∀ x ∈ S, (S.filter (fun y => dist x y = 1)).card ≤ 10 := fun x hx =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hSF)).trans (hdeg x (hSF hx))
      have hdegT : ∀ x ∈ T, (T.filter (fun y => dist x y = 1)).card ≤ 10 := fun x hx =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hTF)).trans (hdeg x (hTF hx))
      obtain ⟨cS, hcS⟩ := ih S.card hS_lt S rfl hdegS (fun K hK => hclique K (hK.trans hSF))
      obtain ⟨cT, hcT⟩ := ih T.card hT_lt T rfl hdegT (fun K hK => hclique K (hK.trans hTF))
      refine ⟨fun z => if z ∈ S then cS z else cT z, ?_⟩
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [if_pos hxS, if_pos hyS]; exact hcS x hxS y hyS hxy
      · exact False.elim (hnoST x hxS y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩) hxy)
      · exact False.elim (hnoST y hyS x (Finset.mem_sdiff.mpr ⟨hx, hxS⟩) (adj_symm hxy))
      · simp only [if_neg hxS, if_neg hyS]
        exact hcT x (Finset.mem_sdiff.mpr ⟨hx, hxS⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩) hxy
