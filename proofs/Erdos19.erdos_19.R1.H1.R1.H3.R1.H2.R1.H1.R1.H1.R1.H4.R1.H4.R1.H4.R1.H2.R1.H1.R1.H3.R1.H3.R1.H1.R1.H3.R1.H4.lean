import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H4`

Pure graph-theoretic closure of `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 0`:
1. Every `q ∈ Q` (`|Q| = 6`) has `d_3(q) = 4` (`deg_{G_2}(q) = 4`), so `Q ∩ B = ∅`,
   `a_3 ≤ 3`, and `∑_{t ∈ L_3} C(|t ∩ P|, 2) ≤ 3`, hence `nonP(v) ≤ 2` for every `v ∈ P`.
2. Subcase `(1, 0, 6)` (`d_3(v*) = 0`): `G_2[P_2]` has a `C_6` (Dirac on `Fin 6`); pre-cover
   `S(5) ∩ P_2` by `{v*, u}` in `Fin 7 \ {5}`, 2-list-color `C_6`, add `≥ 6 - w_5` Hall edges
   `{v*, q}` (`φ : Q → Fin 7`), and maximize `M_5` on `P_2 \ S(5)`.
3. Subcase `(0, 2, 5)` (`d_3(v_1) = d_3(v_2) = 1`):
   - `{c_1, c_2} = {5, 6}`: `C_6` on `P \ {v_out}` with Hall matching on `W_5 = Q_4 ∪ {v_in} → Fin 7 \ {c_out}`.
   - `∃ c5 ∈ {5, 6}, v_1, v_2 ∉ S(c5)` with `v_2 ∉ T_1` or `T_1 = {v_1, v_2, x_0}` (`x_0 ∈ Q, w_5 ≥ 1`):
     `C_6` on `P \ {v_1}` with Hall-defect matching on `U_adj ∪ Q_rem → Fin 7 \ {c5, c_1}` and `M_5` edges at `v_1, v_2`.
   - `T_1 = {v_1, v_2, x_0}` with `x_0 ∈ P_2` or (`x_0 ∈ Q ∧ w_5 = 0`): `C_7` on `P`, `N_0` + swapped `M_5`
     at `v_1, v_2`, and maximum matching `M_5_rest` on `P_2 \ S(c5)` leaves `|B \ {v_1, v_2}| ≤ 1` with `{v_1, v_2} ∉ G_2`.
-/

namespace E19H1R1H3H4

open Finset
open scoped Classical

private lemma chvatal_ham_cycle_fin7 (adj : Fin 7 → Fin 7 → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (hmin2 : ∀ v : Fin 7, 2 ≤ (univ.filter fun u => adj v u).card)
    (hcnt2 : (univ.filter fun v : Fin 7 => (univ.filter fun u => adj v u).card ≤ 2).card ≤ 1)
    (hcnt3 : (univ.filter fun v : Fin 7 => (univ.filter fun u => adj v u).card ≤ 3).card ≤ 3) :
    ∃ cyc : Fin 7 ≃ Fin 7, ∀ i : Fin 7, adj (cyc i) (cyc ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
  let nonEdges (g : Fin 7 → Fin 7 → Prop) : ℕ :=
    (univ.filter fun p : Fin 7 × Fin 7 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2).card
  suffices h : ∀ m : ℕ, ∀ (g : Fin 7 → Fin 7 → Prop),
      nonEdges g = m →
      (∀ u v, g u v → g v u) → (∀ v, ¬ g v v) →
      (∀ v : Fin 7, 2 ≤ (univ.filter fun u => g v u).card) →
      (univ.filter fun v : Fin 7 => (univ.filter fun u => g v u).card ≤ 2).card ≤ 1 →
      (univ.filter fun v : Fin 7 => (univ.filter fun u => g v u).card ≤ 3).card ≤ 3 →
      ∃ cyc : Fin 7 ≃ Fin 7, ∀ i : Fin 7, g (cyc i) (cyc ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩) by
    exact h (nonEdges adj) adj rfl hsym hirr hmin2 hcnt2 hcnt3
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g hm hgsym hgirr hgmin2 hgcnt2 hgcnt3
    let NE := univ.filter fun p : Fin 7 × Fin 7 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2
    by_cases hNE : NE.Nonempty
    · let deg := fun v : Fin 7 => (univ.filter fun u => g v u).card
      obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := exists_max_image NE (fun p => deg p.1 + deg p.2) hNE
      have huv_ne : u ≠ v := (mem_filter.mp huv_mem).2.1
      have huv_notg : ¬ g u v := (mem_filter.mp huv_mem).2.2
      let g' : Fin 7 → Fin 7 → Prop := fun a b => g a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      have hg'_sym : ∀ a b, g' a b → g' b a := by
        intro a b hab; rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (hgsym _ _ h)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hg'_irr : ∀ a, ¬ g' a a := by
        intro a ha; rcases ha with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hgirr a h
        · exact huv_ne h
        · exact huv_ne h.symm
      have hg'_deg_ge : ∀ a, deg a ≤ (univ.filter fun b => g' a b).card := fun a =>
        card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hb).2⟩
      have hg'_lt : nonEdges g' < m := by
        rw [← hm]
        refine card_lt_card ⟨?_, ?_⟩
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun hg => hp.2 (Or.inl hg)⟩
        · intro hsub
          have h1 := hsub huv_mem
          simp only [mem_filter, mem_univ, true_and] at h1
          exact h1.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hg'_min2 : ∀ a, 2 ≤ (univ.filter fun b => g' a b).card := fun a =>
        (hgmin2 a).trans (hg'_deg_ge a)
      have hg'_cnt2 : (univ.filter fun a : Fin 7 => (univ.filter fun b => g' a b).card ≤ 2).card ≤ 1 :=
        (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (hg'_deg_ge a).trans (mem_filter.mp ha).2⟩).trans hgcnt2
      have hg'_cnt3 : (univ.filter fun a : Fin 7 => (univ.filter fun b => g' a b).card ≤ 3).card ≤ 3 :=
        (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (hg'_deg_ge a).trans (mem_filter.mp ha).2⟩).trans hgcnt3
      obtain ⟨cyc', hcyc'⟩ := ih (nonEdges g') hg'_lt g' rfl hg'_sym hg'_irr
        (by convert hg'_min2) (by convert hg'_cnt2) (by convert hg'_cnt3)
      by_cases hall : ∀ i : Fin 7, g (cyc' i) (cyc' ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩)
      · exact ⟨cyc', hall⟩
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hstep := hcyc' i0
        have hi0_uv : (cyc' i0 = u ∧ cyc' ⟨(i0.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = v) ∨
            (cyc' i0 = v ∧ cyc' ⟨(i0.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ = u) :=
          hstep.resolve_left hi0
        let rot : Fin 7 ≃ Fin 7 :=
          { toFun := fun j => cyc' ⟨(i0.1 + 1 + j.1) % 7, Nat.mod_lt _ (by decide)⟩
            invFun := fun x => ⟨((cyc'.symm x).1 + 6 - i0.1) % 7, Nat.mod_lt _ (by decide)⟩
            left_inv := fun j => by ext; dsimp; rw [Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun x => by
              dsimp; have h := Equiv.apply_symm_apply cyc' x
              have hidx : (i0.1 + 1 + ((cyc'.symm x).1 + 6 - i0.1) % 7) % 7 = (cyc'.symm x).1 := by omega
              rw [show (⟨(i0.1 + 1 + ((cyc'.symm x).1 + 6 - i0.1) % 7) % 7, _⟩ : Fin 7) = cyc'.symm x from Fin.ext hidx, h] }
        have hrot_edge : ∀ j : Fin 6, g (rot ⟨j.1, by omega⟩) (rot ⟨j.1 + 1, by omega⟩) := by
          intro j
          let idx : Fin 7 := ⟨(i0.1 + 1 + j.1) % 7, Nat.mod_lt _ (by decide)⟩
          have hnxt : (⟨(idx.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
              ⟨(i0.1 + 1 + (j.1 + 1)) % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp [idx]; omega)
          have hedge := hcyc' idx
          rw [hnxt] at hedge
          have hj6 := j.2
          rcases hedge with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exfalso
            have hne_i0 : idx ≠ i0 := by intro heq; have := congrArg Fin.val heq; dsimp [idx] at this; omega
            rcases hi0_uv with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hne_i0 (cyc'.injective (h1.trans ha.symm))
            · have ha' := congrArg Fin.val (cyc'.injective (h1.trans hb.symm))
              have hb' := congrArg Fin.val (cyc'.injective (h2.trans ha.symm))
              dsimp [idx] at ha' hb'; omega
          · exfalso
            have hne_i0 : idx ≠ i0 := by intro heq; have := congrArg Fin.val heq; dsimp [idx] at this; omega
            rcases hi0_uv with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have ha' := congrArg Fin.val (cyc'.injective (h1.trans hb.symm))
              have hb' := congrArg Fin.val (cyc'.injective (h2.trans ha.symm))
              dsimp [idx] at ha' hb'; omega
            · exact hne_i0 (cyc'.injective (h1.trans ha.symm))
        have hrot_ends : (rot 0 = v ∧ rot 6 = u) ∨ (rot 0 = u ∧ rot 6 = v) := by
          have h0 : rot 0 = cyc' ⟨(i0.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := rfl
          have h6 : rot 6 = cyc' i0 := by dsimp [rot]; congr 1; ext; dsimp; omega
          rw [h0, h6]; rcases hi0_uv with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨hb, ha⟩
          · exact Or.inr ⟨hb, ha⟩
        by_cases hcross : ∃ j : Fin 6, g (rot 0) (rot ⟨j.1 + 1, by omega⟩) ∧ g (rot ⟨j.1, by omega⟩) (rot 6)
        · obtain ⟨j, hj1, hj2⟩ := hcross
          let sw : Fin 7 → Fin 7 := fun k =>
            if hk : k.1 ≤ j.1 then k else ⟨6 + j.1 + 1 - k.1, by omega⟩
          have hsw_inv : ∀ k : Fin 7, sw (sw k) = k := by
            intro k; dsimp only [sw]
            by_cases hk : k.1 ≤ j.1
            · rw [dif_pos hk, dif_pos hk]
            · rw [dif_neg hk, dif_neg (by dsimp; omega)]; ext; dsimp; omega
          let swE : Fin 7 ≃ Fin 7 := ⟨sw, sw, hsw_inv, hsw_inv⟩
          refine ⟨swE.trans rot, ?_⟩
          intro k
          dsimp only [Equiv.trans_apply, swE, Equiv.coe_fn_mk, sw]
          by_cases hk1 : k.1 < j.1
          · have h1 : k.1 ≤ j.1 := by omega
            have h2 : (k.1 + 1) % 7 ≤ j.1 := by omega
            rw [dif_pos h1, dif_pos h2]
            have heq : (⟨(k.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact hrot_edge ⟨k.1, by omega⟩
          · by_cases hk2 : k.1 = j.1
            · have h1 : k.1 ≤ j.1 := by omega
              have h2 : ¬ ((k.1 + 1) % 7 ≤ j.1) := by omega
              rw [dif_pos h1, dif_neg h2]
              have heq1 : k = ⟨j.1, by omega⟩ := Fin.ext hk2
              have heq2 : (⟨6 + j.1 + 1 - (k.1 + 1) % 7, by omega⟩ : Fin 7) = 6 := Fin.ext (by dsimp; omega)
              rw [heq2, heq1]; exact hj2
            · by_cases hk3 : k.1 < 6
              · have h1 : ¬ (k.1 ≤ j.1) := by omega
                have h2 : ¬ ((k.1 + 1) % 7 ≤ j.1) := by omega
                rw [dif_neg h1, dif_neg h2]
                have hstep' := hrot_edge ⟨6 + j.1 - k.1, by omega⟩
                have heq1 : (⟨6 + j.1 + 1 - (k.1 + 1) % 7, by omega⟩ : Fin 7) = ⟨6 + j.1 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
                have heq2 : (⟨6 + j.1 + 1 - k.1, by omega⟩ : Fin 7) = ⟨6 + j.1 - k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]; exact hgsym _ _ hstep'
              · have hk6 : k.1 = 6 := by omega
                have h1 : ¬ (k.1 ≤ j.1) := by omega
                have h2 : (k.1 + 1) % 7 ≤ j.1 := by omega
                rw [dif_neg h1, dif_pos h2]
                have heq1 : (⟨6 + j.1 + 1 - k.1, by omega⟩ : Fin 7) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have heq2 : (⟨(k.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = 0 := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]; exact hgsym _ _ hj1
        · exfalso
          let S0 : Finset (Fin 6) := univ.filter fun j : Fin 6 => g (rot 0) (rot ⟨j.1 + 1, by omega⟩)
          let S6 : Finset (Fin 6) := univ.filter fun j : Fin 6 => g (rot ⟨j.1, by omega⟩) (rot 6)
          have hS06_disj : Disjoint S0 S6 := disjoint_left.mpr fun j h0 h6 =>
            hcross ⟨j, (mem_filter.mp h0).2, (mem_filter.mp h6).2⟩
          have hS0_eq : S0.card = deg (rot 0) := by
            refine card_bij (fun j _ => rot ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
            · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val (rot.injective h); dsimp at this; omega)
            · intro w hw
              have hgw : g (rot 0) w := (mem_filter.mp hw).2
              let idx := rot.symm w
              have hpos : 0 < idx.1 := by
                by_contra h0
                have : idx = 0 := Fin.ext (by omega)
                have : w = rot 0 := by rw [← Equiv.apply_symm_apply rot w]; exact congrArg rot this
                exact hgirr (rot 0) (this ▸ hgw)
              refine ⟨⟨idx.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · have : (⟨idx.1 - 1 + 1, by omega⟩ : Fin 7) = idx := Fin.ext (by dsimp; omega)
                rw [this, Equiv.apply_symm_apply]; exact hgw
              · have : (⟨idx.1 - 1 + 1, by omega⟩ : Fin 7) = idx := Fin.ext (by dsimp; omega)
                rw [this, Equiv.apply_symm_apply]
          have hS6_eq : S6.card = deg (rot 6) := by
            refine card_bij (fun j _ => rot ⟨j.1, by omega⟩) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, hgsym _ _ (mem_filter.mp hj).2⟩
            · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val (rot.injective h); dsimp at this; omega)
            · intro w hw
              have hgw : g (rot 6) w := (mem_filter.mp hw).2
              let idx := rot.symm w
              have hlt6 : idx.1 < 6 := by
                by_contra h6
                have : idx = 6 := Fin.ext (by omega)
                have : w = rot 6 := by rw [← Equiv.apply_symm_apply rot w]; exact congrArg rot this
                exact hgirr (rot 6) (this ▸ hgw)
              refine ⟨⟨idx.1, hlt6⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · have : (⟨idx.1, by omega⟩ : Fin 7) = idx := Fin.ext rfl
                rw [this, Equiv.apply_symm_apply]; exact hgsym _ _ hgw
              · have : (⟨idx.1, by omega⟩ : Fin 7) = idx := Fin.ext rfl
                rw [this, Equiv.apply_symm_apply]
          have hsum_le6 : deg u + deg v ≤ 6 := by
            have hle : S0.card + S6.card ≤ 6 := by
              rw [← card_union_of_disjoint hS06_disj]
              exact (card_le_univ _).trans (by rw [Fintype.card_fin])
            rw [hS0_eq, hS6_eq] at hle
            rcases hrot_ends with ⟨h0, h6⟩ | ⟨h0, h6⟩ <;> rw [h0, h6] at hle <;> omega
          have hab : ∃ a b : Fin 7, a ≠ b ∧ ¬ g a b ∧ deg a ≤ deg b ∧ deg a + deg b ≤ 6 ∧
              ∀ p ∈ NE, deg p.1 + deg p.2 ≤ deg a + deg b := by
            by_cases hle : deg u ≤ deg v
            · exact ⟨u, v, huv_ne, huv_notg, hle, hsum_le6, huv_max⟩
            · exact ⟨v, u, huv_ne.symm, fun h => huv_notg (hgsym _ _ h), by omega, by omega,
                fun p hp => by have := huv_max p hp; dsimp only at this ⊢; omega⟩
          obtain ⟨a, b, hab_ne, hab_ng, hda_le_db, hsum6, hmax⟩ := hab
          have hda_ge2 : 2 ≤ deg a := hgmin2 a
          have hda_le3 : deg a ≤ 3 := by omega
          have hnb_sub : (univ.filter fun w : Fin 7 => w ≠ b ∧ ¬ g b w) ⊆
              univ.filter fun w : Fin 7 => deg w ≤ deg a := by
            intro w hw
            obtain ⟨_, hwb, hngbw⟩ := mem_filter.mp hw
            have hmem : (w, b) ∈ NE := mem_filter.mpr ⟨mem_univ _, hwb, fun h => hngbw (hgsym _ _ h)⟩
            have := hmax (w, b) hmem; dsimp only at this
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hnb_card : (univ.filter fun w : Fin 7 => w ≠ b ∧ ¬ g b w).card = 6 - deg b := by
            have hdisj : Disjoint (univ.filter fun w : Fin 7 => g b w)
                (univ.filter fun w : Fin 7 => w ≠ b ∧ ¬ g b w) :=
              disjoint_filter.mpr fun w _ h1 h2 => h2.2 h1
            have hun : (univ.filter fun w : Fin 7 => g b w) ∪
                (univ.filter fun w : Fin 7 => w ≠ b ∧ ¬ g b w) = univ.erase b := by
              ext w; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
              constructor
              · rintro (h | ⟨hne, _⟩)
                · exact fun hwb => hgirr b (hwb ▸ h)
                · exact hne
              · intro hne; by_cases h : g b w; exact Or.inl h; exact Or.inr ⟨hne, h⟩
            have hcu := card_union_of_disjoint hdisj
            rw [hun, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin] at hcu
            dsimp only [deg]; omega
          by_cases hda2 : deg a = 2
          · have h2le : 2 ≤ (univ.filter fun w : Fin 7 => deg w ≤ 2).card := by
              have := card_le_card hnb_sub; rw [hnb_card, hda2] at this; omega
            change 2 ≤ (univ.filter fun w : Fin 7 => (univ.filter fun x => g w x).card ≤ 2).card at h2le
            omega
          · have hda3 : deg a = 3 := by omega
            have hdb3 : deg b = 3 := by omega
            have hnb_all_sub : (univ.filter fun w : Fin 7 => ¬ g b w) ⊆
                univ.filter fun w : Fin 7 => deg w ≤ 3 := by
              intro w hw
              have hngbw : ¬ g b w := (mem_filter.mp hw).2
              by_cases hwb : w = b
              · subst hwb; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
              · have hmem : (w, b) ∈ NE := mem_filter.mpr ⟨mem_univ _, hwb, fun h => hngbw (hgsym _ _ h)⟩
                have := hmax (w, b) hmem; dsimp only at this
                exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            have hnb_all_card : (univ.filter fun w : Fin 7 => ¬ g b w).card = 7 - deg b := by
              have hdisj : Disjoint (univ.filter fun w : Fin 7 => g b w)
                  (univ.filter fun w : Fin 7 => ¬ g b w) :=
                disjoint_filter.mpr fun w _ h1 h2 => h2 h1
              have hun : (univ.filter fun w : Fin 7 => g b w) ∪
                  (univ.filter fun w : Fin 7 => ¬ g b w) = univ := by
                ext w; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
              have hcu := card_union_of_disjoint hdisj
              rw [hun, card_univ, Fintype.card_fin] at hcu; dsimp only [deg]; omega
            have h4le : 4 ≤ (univ.filter fun w : Fin 7 => deg w ≤ 3).card := by
              have := card_le_card hnb_all_sub; rw [hnb_all_card, hdb3] at this; omega
            change 4 ≤ (univ.filter fun w : Fin 7 => (univ.filter fun x => g w x).card ≤ 3).card at h4le
            omega
    · refine ⟨Equiv.refl (Fin 7), ?_⟩
      intro i; by_contra hng
      have hne : i ≠ ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact hNE ⟨(i, ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩), mem_filter.mpr ⟨mem_univ _, hne, hng⟩⟩

private lemma list_color_odd_cycle7 (c5 : Fin 7) (F : Fin 7 → Finset (Fin 7))
    (hF : ∀ i : Fin 7, (F i).card ≤ 2) (h5 : ∀ i : Fin 7, c5 ∉ F i) :
    ∃ col : Fin 7 → Fin 7,
      (∀ i : Fin 7, col i ∈ (univ.erase c5) \ (F i ∪ F ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩)) ∧
      (∀ i : Fin 7, col i ≠ col ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩) := by
  let nxt (i : Fin 7) : Fin 7 := ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
  let L (i : Fin 7) : Finset (Fin 7) := (univ.erase c5) \ (F i ∪ F (nxt i))
  have hF_sub : ∀ i : Fin 7, F i ⊆ univ.erase c5 := fun i c hc =>
    mem_erase.mpr ⟨fun h => h5 i (h ▸ hc), mem_univ _⟩
  have hL_ge2 : ∀ i : Fin 7, 2 ≤ (L i).card := fun i => by
    have hsd := card_sdiff_add_card_inter (univ.erase c5) (F i ∪ F (nxt i))
    have hin : (univ.erase c5 ∩ (F i ∪ F (nxt i))).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by have := hF i; have := hF (nxt i); omega))
    rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd
    change 2 ≤ ((univ.erase c5) \ (F i ∪ F (nxt i))).card; omega
  by_cases hall_eq : ∀ i : Fin 7, L i = L 0
  · -- Prove (L 0).card >= 3 by odd-cycle parity contradiction if (L 0).card = 2!
    have hL0_ge3 : 3 ≤ (L 0).card := by
      by_contra hlt3
      have hL0_eq2 : (L 0).card = 2 := by have := hL_ge2 0; omega
      let R := (univ.erase c5) \ L 0
      have hR_card : R.card = 4 := by
        have hsd := card_sdiff_add_card_inter (univ.erase c5) (L 0)
        rw [inter_eq_right.mpr sdiff_subset, card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin, hL0_eq2] at hsd
        change R.card + 2 = 6 at hsd; omega
      have hun_eq : ∀ i : Fin 7, F i ∪ F (nxt i) = R := fun i => by
        have hsub : F i ∪ F (nxt i) ⊆ univ.erase c5 := union_subset (hF_sub i) (hF_sub (nxt i))
        ext c; constructor
        · intro hc
          refine mem_sdiff.mpr ⟨hsub hc, ?_⟩
          rw [← hall_eq i]; exact fun hL => (mem_sdiff.mp hL).2 hc
        · intro hc
          obtain ⟨hc5, hnotL0⟩ := mem_sdiff.mp hc
          rw [← hall_eq i] at hnotL0
          by_contra hnotU; exact hnotL0 (mem_sdiff.mpr ⟨hc5, hnotU⟩)
      have hcomp : ∀ i : Fin 7, F (nxt i) = R \ F i := fun i => by
        have h1 := hun_eq i
        have hle := card_union_le (F i) (F (nxt i))
        rw [h1, hR_card] at hle
        have hFi2 : (F i).card = 2 := by have := hF i; have := hF (nxt i); omega
        have hFni2 : (F (nxt i)).card = 2 := by have := hF i; have := hF (nxt i); omega
        have hdisj : Disjoint (F i) (F (nxt i)) := by
          rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
          have := card_union_add_card_inter (F i) (F (nxt i))
          rw [h1, hR_card, hFi2, hFni2] at this; omega
        ext c; constructor
        · intro hc; exact mem_sdiff.mpr ⟨h1 ▸ mem_union_right _ hc, disjoint_right.mp hdisj hc⟩
        · intro hc
          obtain ⟨hcR, hnoti⟩ := mem_sdiff.mp hc
          rw [← h1] at hcR
          exact (mem_union.mp hcR).resolve_left hnoti
      have hstep2 : ∀ i : Fin 7, F (nxt (nxt i)) = F i := fun i => by
        rw [hcomp (nxt i), hcomp i]
        have hFiR : F i ⊆ R := (hun_eq i) ▸ subset_union_left
        ext c; simp only [mem_sdiff]
        constructor
        · rintro ⟨hcR, hnot⟩; by_contra hnoti; exact hnot ⟨hcR, hnoti⟩
        · intro hci; exact ⟨hFiR hci, fun ⟨_, hn⟩ => hn hci⟩
      have h02 : F 2 = F 0 := hstep2 0
      have h24 : F 4 = F 2 := hstep2 2
      have h46 : F 6 = F 4 := hstep2 4
      have h60 : F 0 = R \ F 6 := by change F (nxt 6) = R \ F 6; exact hcomp 6
      have hF0_eq : F 0 = R \ F 0 := by calc F 0 = R \ F 6 := h60
        _ = R \ F 0 := by rw [h46, h24, h02]
      have hF0_pos : 0 < (F 0).card := by
        have hle := card_union_le (F 0) (F (nxt 0))
        rw [hun_eq 0, hR_card] at hle; have := hF (nxt 0); omega
      obtain ⟨c, hc0⟩ := card_pos.mp hF0_pos
      have := hF0_eq ▸ hc0
      exact (mem_sdiff.mp this).2 hc0
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (L 0).card)
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < ((L 0).erase a).card)
    obtain ⟨hba, hbL⟩ := mem_erase.mp hb
    obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < (((L 0).erase a).erase b).card)
    obtain ⟨hcb, hc'⟩ := mem_erase.mp hc
    obtain ⟨hca, hcL⟩ := mem_erase.mp hc'
    refine ⟨fun i => if i.1 = 6 then c else if i.1 % 2 = 0 then a else b, ?_, ?_⟩
    · intro i; dsimp only; rw [← show L i = L 0 from hall_eq i] at ha hbL hcL
      split_ifs <;> assumption
    · intro i; dsimp only
      fin_cases i <;> simp [hba, hba.symm, hcb.symm, hca]
  · have hex_diff : ∃ i0 : Fin 7, ∃ c ∈ L i0,
        c ∉ L (nxt i0) ∨ c ∉ L ⟨(i0.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩ := by
      push Not at hall_eq
      obtain ⟨j, hj⟩ := hall_eq
      have hex_adj : ∃ i : Fin 7, L i ≠ L (nxt i) := by
        by_contra hno; push Not at hno
        have hstep : ∀ k : ℕ, (hk : k < 7) → L ⟨k, hk⟩ = L 0 := by
          intro k hk; induction k with
          | zero => rfl
          | succ k' ih =>
            have hprev := ih (by omega)
            have hcur := hno ⟨k', by omega⟩
            have heq : nxt ⟨k', by omega⟩ = ⟨k' + 1, hk⟩ := Fin.ext (by dsimp [nxt]; omega)
            rw [heq] at hcur; exact hcur.symm.trans hprev
        exact hj (hstep j.1 j.2)
      obtain ⟨i, hne⟩ := hex_adj
      by_cases hsub : L i ⊆ L (nxt i)
      · have hnot : ¬ (L (nxt i) ⊆ L i) := fun h2 => hne (Subset.antisymm hsub h2)
        rw [Finset.not_subset] at hnot
        obtain ⟨c, hc1, hc2⟩ := hnot
        refine ⟨nxt i, c, hc1, Or.inr ?_⟩
        have heq : (⟨((nxt i).1 + 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i := Fin.ext (by dsimp [nxt]; omega)
        rw [heq]; exact hc2
      · rw [Finset.not_subset] at hsub
        obtain ⟨c, hc1, hc2⟩ := hsub
        exact ⟨i, c, hc1, Or.inl hc2⟩
    have hgreed : ∀ (start : Fin 7) (step : ℕ) (hstep : step = 1 ∨ step = 6)
        (c0 : Fin 7), c0 ∈ L start → c0 ∉ L ⟨(start.1 + 6 * step) % 7, Nat.mod_lt _ (by decide)⟩ →
        ∃ col : Fin 7 → Fin 7,
          (∀ i : Fin 7, col i ∈ L i) ∧ (∀ i : Fin 7, col i ≠ col (nxt i)) := by
      intro start step hstep c0 hc0 hc0_not
      let pos (k : ℕ) : Fin 7 := ⟨(start.1 + k * step) % 7, Nat.mod_lt _ (by decide)⟩
      have hbuild : ∀ k : ℕ, k ≤ 6 →
          ∃ f : Fin 7 → Fin 7,
            f (pos 0) = c0 ∧
            (∀ t ≤ k, f (pos t) ∈ L (pos t)) ∧
            (∀ t < k, f (pos t) ≠ f (pos (t + 1))) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨fun _ => c0, rfl, fun t ht => ?_, fun t ht => by omega⟩
          have ht0 : t = 0 := by omega
          subst ht0; have hp0 : pos 0 = start := Fin.ext (by dsimp [pos]; omega)
          rw [hp0]; exact hc0
        | succ k' ih =>
          obtain ⟨f, hf0, hfm, hfn⟩ := ih (by omega)
          have hpos_ne : ∀ t ≤ k', pos t ≠ pos (k' + 1) := by
            intro t ht heq
            have hv := congrArg Fin.val heq; dsimp [pos] at hv
            rcases hstep with rfl | rfl <;> omega
          have hcard_ge : 1 ≤ ((L (pos (k' + 1))).erase (f (pos k'))).card := by
            have hge := hL_ge2 (pos (k' + 1))
            by_cases hmem : f (pos k') ∈ L (pos (k' + 1))
            · rw [card_erase_of_mem hmem]; omega
            · rw [erase_eq_of_notMem hmem]; omega
          obtain ⟨cnew, hcnew⟩ := card_pos.mp (by omega : 0 < ((L (pos (k' + 1))).erase (f (pos k'))).card)
          obtain ⟨hcnew_ne, hcnew_mem⟩ := mem_erase.mp hcnew
          let f' : Fin 7 → Fin 7 := fun x => if x = pos (k' + 1) then cnew else f x
          refine ⟨f', ?_, ?_, ?_⟩
          · dsimp only [f']; rw [if_neg (hpos_ne 0 (Nat.zero_le _))]; exact hf0
          · intro t ht
            by_cases htk : t = k' + 1
            · rw [htk]; dsimp only [f']; rw [if_pos rfl]; exact hcnew_mem
            · dsimp only [f']; rw [if_neg (hpos_ne t (by omega))]; exact hfm t (by omega)
          · intro t ht
            by_cases htk : t = k'
            · rw [htk]; dsimp only [f']
              rw [if_neg (hpos_ne k' le_rfl), if_pos rfl]; exact hcnew_ne.symm
            · dsimp only [f']
              rw [if_neg (hpos_ne t (by omega)), if_neg (hpos_ne (t + 1) (by omega))]
              exact hfn t (by omega)
      obtain ⟨f, hf0, hfm, hfn⟩ := hbuild 6 le_rfl
      have hpos_surj : ∀ i : Fin 7, ∃ t ≤ 6, pos t = i := by
        intro i
        rcases hstep with rfl | rfl
        · refine ⟨(i.1 + 7 - start.1) % 7, by omega, Fin.ext ?_⟩; dsimp [pos]; omega
        · refine ⟨(start.1 + 7 - i.1) % 7, by omega, Fin.ext ?_⟩; dsimp [pos]; omega
      have hwrap : f (pos 6) ≠ f (pos 0) := by
        rw [hf0]; intro heq; exact hc0_not (heq ▸ hfm 6 le_rfl)
      refine ⟨f, ?_, ?_⟩
      · intro i; obtain ⟨t, ht, rfl⟩ := hpos_surj i; exact hfm t ht
      · intro i
        obtain ⟨t, ht, rfl⟩ := hpos_surj i
        rcases hstep with rfl | rfl
        · by_cases ht6 : t = 6
          · subst ht6
            have heq : nxt (pos 6) = pos 0 := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq]; exact hwrap
          · have heq : nxt (pos t) = pos (t + 1) := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq]; exact hfn t (by omega)
        · by_cases ht0 : t = 0
          · subst ht0
            have heq : nxt (pos 0) = pos 6 := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq]; exact hwrap.symm
          · have heq : nxt (pos t) = pos (t - 1) := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq]
            have h1 := hfn (t - 1) (by omega)
            have h2 : t - 1 + 1 = t := by omega
            rw [h2] at h1; exact h1.symm
    obtain ⟨i0, c, hcL, hc_not⟩ := hex_diff
    rcases hc_not with hnot_next | hnot_prev
    · exact hgreed i0 6 (Or.inr rfl) c hcL (by
        have heq : (⟨(i0.1 + 6 * 6) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = nxt i0 := Fin.ext (by dsimp [nxt]; omega)
        rw [heq]; exact hnot_next)
    · exact hgreed i0 1 (Or.inl rfl) c hcL hnot_prev


private lemma dirac_ham_cycle_fin6 (adj : Fin 6 → Fin 6 → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (hmin3 : ∀ v : Fin 6, 3 ≤ (univ.filter fun u => adj v u).card) :
    ∃ cyc : Fin 6 ≃ Fin 6, ∀ i : Fin 6, adj (cyc i) (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
  let nonEdges (g : Fin 6 → Fin 6 → Prop) : ℕ :=
    (univ.filter fun p : Fin 6 × Fin 6 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2).card
  suffices h : ∀ m : ℕ, ∀ (g : Fin 6 → Fin 6 → Prop),
      nonEdges g = m →
      (∀ u v, g u v → g v u) → (∀ v, ¬ g v v) →
      (∀ v : Fin 6, 3 ≤ (univ.filter fun u => g v u).card) →
      ∃ cyc : Fin 6 ≃ Fin 6, ∀ i : Fin 6, g (cyc i) (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) by
    exact h (nonEdges adj) adj rfl hsym hirr hmin3
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g hm hgsym hgirr hgmin3
    let NE := univ.filter fun p : Fin 6 × Fin 6 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2
    by_cases hNE : NE.Nonempty
    · obtain ⟨⟨u, v⟩, huv_mem⟩ := hNE
      have huv_ne : u ≠ v := (mem_filter.mp huv_mem).2.1
      have huv_notg : ¬ g u v := (mem_filter.mp huv_mem).2.2
      let g' : Fin 6 → Fin 6 → Prop := fun a b => g a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      have hg'_sym : ∀ a b, g' a b → g' b a := by
        intro a b hab; rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (hgsym _ _ h)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hg'_irr : ∀ a, ¬ g' a a := by
        intro a ha; rcases ha with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hgirr a h
        · exact huv_ne h
        · exact huv_ne h.symm
      have hg'_deg_ge : ∀ a, (univ.filter fun u => g a u).card ≤ (univ.filter fun u => g' a u).card := fun a =>
        card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hb).2⟩
      have hNE_lt : nonEdges g' < m := by
        rw [← hm]
        refine card_lt_card ⟨?_, ?_⟩
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun hg => hp.2 (Or.inl hg)⟩
        · intro hsub
          have h1 := hsub huv_mem
          simp only [mem_filter, mem_univ, true_and] at h1
          exact h1.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hg'_min3 : ∀ a, 3 ≤ (univ.filter fun u => g' a u).card := fun a =>
        (hgmin3 a).trans (hg'_deg_ge a)
      obtain ⟨cyc, hcyc⟩ := ih (nonEdges g') hNE_lt g' rfl hg'_sym hg'_irr (by convert hg'_min3)
      by_cases hall : ∀ i : Fin 6, g (cyc i) (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩)
      · exact ⟨cyc, hall⟩
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hi0' := hcyc i0
        rcases hi0' with h | ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
        · exact absurd h hi0
        · let rot : Fin 6 ≃ Fin 6 :=
            { toFun := fun k => ⟨(i0.1 + 1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩
              invFun := fun k => ⟨(k.1 + 6 - (i0.1 + 1) % 6) % 6, Nat.mod_lt _ (by decide)⟩
              left_inv := fun k => Fin.ext (by dsimp; omega)
              right_inv := fun k => Fin.ext (by dsimp; omega) }
          let p : Fin 6 ≃ Fin 6 := rot.trans cyc
          have hp0 : p 0 = v := by
            dsimp [p, rot]; convert hv0 using 2
          have hp5 : p 5 = u := by
            dsimp [p, rot]; convert hu0 using 2; exact Fin.ext (by dsimp; omega)
          have hpath : ∀ k : Fin 5, g (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩) := by
            intro k
            let j : Fin 6 := rot ⟨k.1, by omega⟩
            have hj_ne : j ≠ i0 := by
              intro heq; have := congrArg Fin.val heq; dsimp [j, rot] at this; omega
            have hnxt : rot ⟨k.1 + 1, by omega⟩ = ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
              Fin.ext (by dsimp [j, rot]; omega)
            have h1 : g' (cyc j) (cyc ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) := hcyc j
            have h2 : cyc j = p ⟨k.1, by omega⟩ := rfl
            have h3 : cyc ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ = p ⟨k.1 + 1, by omega⟩ := by
              dsimp [p]; rw [hnxt]
            rw [h2, h3] at h1
            rcases h1 with h | ⟨hju, hnv⟩ | ⟨hjv, hnu⟩
            · exact h
            · have : (⟨k.1, by omega⟩ : Fin 6) = 5 := p.injective (hju.trans hp5.symm)
              have hk := k.isLt; have := congrArg Fin.val this; dsimp at this; omega
            · have : (⟨k.1, by omega⟩ : Fin 6) = 0 := p.injective (hjv.trans hp0.symm)
              have h5 : (⟨k.1 + 1, by omega⟩ : Fin 6) = 5 := p.injective (hnu.trans hp5.symm)
              have h0v := congrArg Fin.val this; have h5v := congrArg Fin.val h5; dsimp at h0v h5v; omega
          -- Pigeonhole on {1, 2, 3, 4} (4 indices): |N_g(p 0) ∩ {p 1..p 4}| + |N_g(p 5) ∩ {p 1..p 4}| >= 3 + 3 = 6 > 4
          let A : Finset (Fin 4) := univ.filter fun j : Fin 4 => g (p 0) (p ⟨j.1 + 1, by omega⟩)
          let B : Finset (Fin 4) := univ.filter fun j : Fin 4 => g (p 5) (p ⟨j.1 + 1, by omega⟩)
          have hA_card : 3 ≤ A.card := by
            have hsub : (univ.filter fun w => g (p 0) w) ⊆ A.image (fun j : Fin 4 => p ⟨j.1 + 1, by omega⟩) := by
              intro w hw
              have hgw : g (p 0) w := (mem_filter.mp hw).2
              let k := p.symm w
              have hk0 : k ≠ 0 := fun h => hgirr (p 0) (by rw [← p.apply_symm_apply w, show p.symm w = 0 from h] at hgw; exact hgw)
              have hk5 : k ≠ 5 := fun h => huv_notg (by
                have hw_eq : w = u := by rw [← p.apply_symm_apply w, show p.symm w = 5 from h, hp5]
                exact hgsym _ _ (by rw [hp0, hw_eq] at hgw; exact hgw))
              have h1 : 1 ≤ k.1 ∧ k.1 ≤ 4 := by omega
              have hkw : p ⟨(k.1 - 1) + 1, by omega⟩ = w := by
                have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin 6) = p.symm w := Fin.ext (by dsimp [k]; omega)
                rw [hk_eq, p.apply_symm_apply]
              refine mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hkw⟩
              dsimp only; rwa [hkw]
            exact (hgmin3 (p 0)).trans ((card_le_card hsub).trans card_image_le)
          have hB_card : 3 ≤ B.card := by
            have hsub : (univ.filter fun w => g (p 5) w) ⊆ B.image (fun j : Fin 4 => p ⟨j.1 + 1, by omega⟩) := by
              intro w hw
              have hgw : g (p 5) w := (mem_filter.mp hw).2
              let k := p.symm w
              have hk5 : k ≠ 5 := fun h => hgirr (p 5) (by rw [← p.apply_symm_apply w, show p.symm w = 5 from h] at hgw; exact hgw)
              have hk0 : k ≠ 0 := fun h => huv_notg (by
                have hw_eq : w = v := by rw [← p.apply_symm_apply w, show p.symm w = 0 from h, hp0]
                rw [hp5, hw_eq] at hgw; exact hgw)
              have h1 : 1 ≤ k.1 ∧ k.1 ≤ 4 := by omega
              have hkw : p ⟨(k.1 - 1) + 1, by omega⟩ = w := by
                have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin 6) = p.symm w := Fin.ext (by dsimp [k]; omega)
                rw [hk_eq, p.apply_symm_apply]
              refine mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hkw⟩
              dsimp only; rwa [hkw]
            exact (hgmin3 (p 5)).trans ((card_le_card hsub).trans card_image_le)
          -- Shift B by 1: let A' = {i in Fin 3 | g (p 0) (p (i+2))}, B' = {i in Fin 3 | g (p 5) (p (i+1))}
          -- Wait: A ⊆ {0,1,2,3} with |A| >= 3 => A' = A \ {0} has |A'| >= 2; B' = B \ {3} has |B'| >= 2 inside 3 indices {0,1,2}!
          let A' : Finset (Fin 3) := univ.filter fun i : Fin 3 => g (p 0) (p ⟨i.1 + 2, by omega⟩)
          let B' : Finset (Fin 3) := univ.filter fun i : Fin 3 => g (p 5) (p ⟨i.1 + 1, by omega⟩)
          have hA'_ge2 : 2 ≤ A'.card := by
            have hsub : A.erase 0 ⊆ A'.image (fun i : Fin 3 => ⟨i.1 + 1, by omega⟩) := by
              intro j hj; obtain ⟨hj0, hjA⟩ := mem_erase.mp hj
              have hj1 : 1 ≤ j.1 := by have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h); omega
              refine mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
              have := (mem_filter.mp hjA).2; convert this using 2; exact Fin.ext (by dsimp; omega)
            have her : 2 ≤ (A.erase 0).card := by
              by_cases h0 : (0 : Fin 4) ∈ A
              · rw [card_erase_of_mem h0]; omega
              · rw [erase_eq_of_notMem h0]; omega
            exact her.trans ((card_le_card hsub).trans card_image_le)
          have hB'_ge2 : 2 ≤ B'.card := by
            have hsub : B.erase 3 ⊆ B'.image (fun i : Fin 3 => ⟨i.1, by omega⟩) := by
              intro j hj; obtain ⟨hj3, hjB⟩ := mem_erase.mp hj
              have hj2 : j.1 ≤ 2 := by have : j.1 ≠ 3 := fun h => hj3 (Fin.ext h); omega
              refine mem_image.mpr ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
              exact (mem_filter.mp hjB).2
            have her : 2 ≤ (B.erase 3).card := by
              by_cases h3 : (3 : Fin 4) ∈ B
              · rw [card_erase_of_mem h3]; omega
              · rw [erase_eq_of_notMem h3]; omega
            exact her.trans ((card_le_card hsub).trans card_image_le)
          have hinter : (A' ∩ B').Nonempty := card_pos.mp (by
            have hu := card_union_add_card_inter A' B'
            have hle3 : (A' ∪ B').card ≤ 3 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
            omega)
          obtain ⟨i, hi⟩ := hinter
          have hg0 : g (p 0) (p ⟨i.1 + 2, by omega⟩) := (mem_filter.mp (mem_inter.mp hi).1).2
          have hg5 : g (p 5) (p ⟨i.1 + 1, by omega⟩) := (mem_filter.mp (mem_inter.mp hi).2).2
          let rev : Fin 6 ≃ Fin 6 :=
            { toFun := fun k => if hk : k.1 ≤ i.1 + 1 then k else ⟨i.1 + 7 - k.1, by omega⟩
              invFun := fun k => if hk : k.1 ≤ i.1 + 1 then k else ⟨i.1 + 7 - k.1, by omega⟩
              left_inv := fun k => by
                dsimp; by_cases h1 : k.1 ≤ i.1 + 1
                · rw [dif_pos h1, dif_pos h1]
                · rw [dif_neg h1, dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
              right_inv := fun k => by
                dsimp; by_cases h1 : k.1 ≤ i.1 + 1
                · rw [dif_pos h1, dif_pos h1]
                · rw [dif_neg h1, dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega) }
          refine ⟨rev.trans p, fun k => ?_⟩
          dsimp [rev]
          by_cases hk1 : k.1 < i.1 + 1
          · rw [dif_pos (by omega), dif_pos (by omega)]
            convert hpath ⟨k.1, by omega⟩ using 2; exact Fin.ext (by dsimp; omega)
          · by_cases hk2 : k.1 = i.1 + 1
            · rw [dif_pos (by omega), dif_neg (by omega)]
              have h1 : k = ⟨i.1 + 1, by omega⟩ := Fin.ext hk2
              have h2 : (⟨i.1 + 7 - (k.1 + 1) % 6, by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp; omega)
              rw [h2, h1]; exact hgsym _ _ hg5
            · by_cases hk3 : k.1 = 5
              · rw [dif_neg (by omega), dif_pos (by omega)]
                have h1 : (⟨i.1 + 7 - k.1, by omega⟩ : Fin 6) = ⟨i.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨(k.1 + 1) % 6, by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
                rw [h1, h2]; exact hgsym _ _ hg0
              · rw [dif_neg (by omega), dif_neg (by omega)]
                have ha := hpath ⟨i.1 + 6 - k.1, by omega⟩
                exact hgsym _ _ (by
                  convert ha using 2
                  · exact Fin.ext (by dsimp; omega)
                  · exact Fin.ext (by dsimp; omega))
        · -- Symmetric case: cyc i0 = v, cyc (i0+1) = u
          let rot : Fin 6 ≃ Fin 6 :=
            { toFun := fun k => ⟨(i0.1 + 1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩
              invFun := fun k => ⟨(k.1 + 6 - (i0.1 + 1) % 6) % 6, Nat.mod_lt _ (by decide)⟩
              left_inv := fun k => Fin.ext (by dsimp; omega)
              right_inv := fun k => Fin.ext (by dsimp; omega) }
          let p : Fin 6 ≃ Fin 6 := rot.trans cyc
          have hp0 : p 0 = u := by
            dsimp [p, rot]; convert hu0 using 2
          have hp5 : p 5 = v := by
            dsimp [p, rot]; convert hv0 using 2; exact Fin.ext (by dsimp; omega)
          have hpath : ∀ k : Fin 5, g (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩) := by
            intro k
            let j : Fin 6 := rot ⟨k.1, by omega⟩
            have hnxt : rot ⟨k.1 + 1, by omega⟩ = ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
              Fin.ext (by dsimp [j, rot]; omega)
            have h1 : g' (cyc j) (cyc ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) := hcyc j
            have h2 : cyc j = p ⟨k.1, by omega⟩ := rfl
            have h3 : cyc ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ = p ⟨k.1 + 1, by omega⟩ := by
              dsimp [p]; rw [hnxt]
            rw [h2, h3] at h1
            rcases h1 with h | ⟨hju, hnv⟩ | ⟨hjv, hnu⟩
            · exact h
            · have h0 : (⟨k.1, by omega⟩ : Fin 6) = 0 := p.injective (hju.trans hp0.symm)
              have h5 : (⟨k.1 + 1, by omega⟩ : Fin 6) = 5 := p.injective (hnv.trans hp5.symm)
              have h0v := congrArg Fin.val h0; have h5v := congrArg Fin.val h5; dsimp at h0v h5v; omega
            · have : (⟨k.1, by omega⟩ : Fin 6) = 5 := p.injective (hjv.trans hp5.symm)
              have hk := k.isLt; have := congrArg Fin.val this; dsimp at this; omega
          let A : Finset (Fin 4) := univ.filter fun j : Fin 4 => g (p 0) (p ⟨j.1 + 1, by omega⟩)
          let B : Finset (Fin 4) := univ.filter fun j : Fin 4 => g (p 5) (p ⟨j.1 + 1, by omega⟩)
          have hA_card : 3 ≤ A.card := by
            have hsub : (univ.filter fun w => g (p 0) w) ⊆ A.image (fun j : Fin 4 => p ⟨j.1 + 1, by omega⟩) := by
              intro w hw; have hgw : g (p 0) w := (mem_filter.mp hw).2
              let k := p.symm w
              have hk0 : k ≠ 0 := fun h => hgirr (p 0) (by rw [← p.apply_symm_apply w, show p.symm w = 0 from h] at hgw; exact hgw)
              have hk5 : k ≠ 5 := fun h => huv_notg (by
                have hw_eq : w = v := by rw [← p.apply_symm_apply w, show p.symm w = 5 from h, hp5]
                rw [hp0, hw_eq] at hgw; exact hgw)
              have h1 : 1 ≤ k.1 ∧ k.1 ≤ 4 := by omega
              have hkw : p ⟨(k.1 - 1) + 1, by omega⟩ = w := by
                have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin 6) = p.symm w := Fin.ext (by dsimp [k]; omega)
                rw [hk_eq, p.apply_symm_apply]
              refine mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hkw⟩
              dsimp only; rwa [hkw]
            exact (hgmin3 (p 0)).trans ((card_le_card hsub).trans card_image_le)
          have hB_card : 3 ≤ B.card := by
            have hsub : (univ.filter fun w => g (p 5) w) ⊆ B.image (fun j : Fin 4 => p ⟨j.1 + 1, by omega⟩) := by
              intro w hw; have hgw : g (p 5) w := (mem_filter.mp hw).2
              let k := p.symm w
              have hk5 : k ≠ 5 := fun h => hgirr (p 5) (by rw [← p.apply_symm_apply w, show p.symm w = 5 from h] at hgw; exact hgw)
              have hk0 : k ≠ 0 := fun h => huv_notg (by
                have hw_eq : w = u := by rw [← p.apply_symm_apply w, show p.symm w = 0 from h, hp0]
                exact hgsym _ _ (by rw [hp5, hw_eq] at hgw; exact hgw))
              have h1 : 1 ≤ k.1 ∧ k.1 ≤ 4 := by omega
              have hkw : p ⟨(k.1 - 1) + 1, by omega⟩ = w := by
                have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin 6) = p.symm w := Fin.ext (by dsimp [k]; omega)
                rw [hk_eq, p.apply_symm_apply]
              refine mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hkw⟩
              dsimp only; rwa [hkw]
            exact (hgmin3 (p 5)).trans ((card_le_card hsub).trans card_image_le)
          let A' : Finset (Fin 3) := univ.filter fun i : Fin 3 => g (p 0) (p ⟨i.1 + 2, by omega⟩)
          let B' : Finset (Fin 3) := univ.filter fun i : Fin 3 => g (p 5) (p ⟨i.1 + 1, by omega⟩)
          have hA'_ge2 : 2 ≤ A'.card := by
            have hsub : A.erase 0 ⊆ A'.image (fun i : Fin 3 => ⟨i.1 + 1, by omega⟩) := by
              intro j hj; obtain ⟨hj0, hjA⟩ := mem_erase.mp hj
              have hj1 : 1 ≤ j.1 := by have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h); omega
              refine mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
              have := (mem_filter.mp hjA).2; convert this using 2; exact Fin.ext (by dsimp; omega)
            have her : 2 ≤ (A.erase 0).card := by
              by_cases h0 : (0 : Fin 4) ∈ A
              · rw [card_erase_of_mem h0]; omega
              · rw [erase_eq_of_notMem h0]; omega
            exact her.trans ((card_le_card hsub).trans card_image_le)
          have hB'_ge2 : 2 ≤ B'.card := by
            have hsub : B.erase 3 ⊆ B'.image (fun i : Fin 3 => ⟨i.1, by omega⟩) := by
              intro j hj; obtain ⟨hj3, hjB⟩ := mem_erase.mp hj
              have hj2 : j.1 ≤ 2 := by have : j.1 ≠ 3 := fun h => hj3 (Fin.ext h); omega
              refine mem_image.mpr ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
              exact (mem_filter.mp hjB).2
            have her : 2 ≤ (B.erase 3).card := by
              by_cases h3 : (3 : Fin 4) ∈ B
              · rw [card_erase_of_mem h3]; omega
              · rw [erase_eq_of_notMem h3]; omega
            exact her.trans ((card_le_card hsub).trans card_image_le)
          have hinter : (A' ∩ B').Nonempty := card_pos.mp (by
            have hu := card_union_add_card_inter A' B'
            have hle3 : (A' ∪ B').card ≤ 3 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
            omega)
          obtain ⟨i, hi⟩ := hinter
          have hg0 : g (p 0) (p ⟨i.1 + 2, by omega⟩) := (mem_filter.mp (mem_inter.mp hi).1).2
          have hg5 : g (p 5) (p ⟨i.1 + 1, by omega⟩) := (mem_filter.mp (mem_inter.mp hi).2).2
          let rev : Fin 6 ≃ Fin 6 :=
            { toFun := fun k => if hk : k.1 ≤ i.1 + 1 then k else ⟨i.1 + 7 - k.1, by omega⟩
              invFun := fun k => if hk : k.1 ≤ i.1 + 1 then k else ⟨i.1 + 7 - k.1, by omega⟩
              left_inv := fun k => by
                dsimp; by_cases h1 : k.1 ≤ i.1 + 1
                · rw [dif_pos h1, dif_pos h1]
                · rw [dif_neg h1, dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
              right_inv := fun k => by
                dsimp; by_cases h1 : k.1 ≤ i.1 + 1
                · rw [dif_pos h1, dif_pos h1]
                · rw [dif_neg h1, dif_neg (by dsimp; omega)]; exact Fin.ext (by dsimp; omega) }
          refine ⟨rev.trans p, fun k => ?_⟩
          dsimp [rev]
          by_cases hk1 : k.1 < i.1 + 1
          · rw [dif_pos (by omega), dif_pos (by omega)]
            convert hpath ⟨k.1, by omega⟩ using 2; exact Fin.ext (by dsimp; omega)
          · by_cases hk2 : k.1 = i.1 + 1
            · rw [dif_pos (by omega), dif_neg (by omega)]
              have h1 : k = ⟨i.1 + 1, by omega⟩ := Fin.ext hk2
              have h2 : (⟨i.1 + 7 - (k.1 + 1) % 6, by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp; omega)
              rw [h2, h1]; exact hgsym _ _ hg5
            · by_cases hk3 : k.1 = 5
              · rw [dif_neg (by omega), dif_pos (by omega)]
                have h1 : (⟨i.1 + 7 - k.1, by omega⟩ : Fin 6) = ⟨i.1 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨(k.1 + 1) % 6, by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
                rw [h1, h2]; exact hgsym _ _ hg0
              · rw [dif_neg (by omega), dif_neg (by omega)]
                have ha := hpath ⟨i.1 + 6 - k.1, by omega⟩
                exact hgsym _ _ (by
                  convert ha using 2
                  · exact Fin.ext (by dsimp; omega)
                  · exact Fin.ext (by dsimp; omega))
    · refine ⟨Equiv.refl _, fun i => ?_⟩
      by_contra hng
      have hne : i ≠ ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact hNE ⟨(i, ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩), mem_filter.mpr ⟨mem_univ _, hne, hng⟩⟩

private lemma list_color_even_cycle6 (c5 : Fin 7) (F : Fin 6 → Finset (Fin 7))
    (hF : ∀ i : Fin 6, (F i).card ≤ 2) (_hF5 : ∀ i : Fin 6, c5 ∉ F i) :
    ∃ col : Fin 6 → Fin 7,
      (∀ i : Fin 6, col i ∈ (univ.erase c5) \ (F i ∪ F ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩)) ∧
      (∀ i : Fin 6, col i ≠ col ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
  let R : Finset (Fin 7) := univ.erase c5
  let nxt (i : Fin 6) : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
  let L (i : Fin 6) : Finset (Fin 7) := R \ (F i ∪ F (nxt i))
  have hR6 : R.card = 6 := by rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin]
  have hL_ge2 : ∀ i : Fin 6, 2 ≤ (L i).card := fun i => by
    dsimp only [L]
    have h1 := card_sdiff_add_card_inter R (F i ∪ F (nxt i))
    have h2 : (R ∩ (F i ∪ F (nxt i))).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (Nat.add_le_add (hF i) (hF (nxt i))))
    omega
  by_cases hall : ∀ i : Fin 6, L i = L 0
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by have := hL_ge2 0; omega : 1 < (L 0).card)
    refine ⟨fun i => if i.1 % 2 = 0 then a else b, fun i => ?_, fun i => ?_⟩
    · change (if i.1 % 2 = 0 then a else b) ∈ L i; rw [hall i]; split_ifs <;> assumption
    · dsimp only
      have hpar : i.1 % 2 = 0 ↔ ¬ ((i.1 + 1) % 6 % 2 = 0) := by omega
      split_ifs with h1 h2
      · exact absurd h2 (hpar.mp h1)
      · exact hab
      · exact hab.symm
      · exact absurd (by omega : i.1 % 2 = 0) h1
  · push Not at hall
    have hex_diff : ∃ i : Fin 6, ∃ c ∈ L i, c ∉ L (nxt i) ∨ c ∉ L ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩ := by
      by_contra hnone; push Not at hnone
      have heq_step : ∀ i : Fin 6, L i = L (nxt i) := fun i => by
        refine Subset.antisymm (fun c hc => (hnone i c hc).1) (fun c hc => ?_)
        have := (hnone (nxt i) c hc).2
        have hp : (⟨((nxt i).1 + 5) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := Fin.ext (by dsimp [nxt]; omega)
        rwa [hp] at this
      have h01 := heq_step 0; have h12 := heq_step 1; have h23 := heq_step 2
      have h34 := heq_step 3; have h45 := heq_step 4
      obtain ⟨i, hi⟩ := hall
      fin_cases i
      · exact hi rfl
      · exact hi h01.symm
      · exact hi (h01.trans h12).symm
      · exact hi ((h01.trans h12).trans h23).symm
      · exact hi (((h01.trans h12).trans h23).trans h34).symm
      · exact hi ((((h01.trans h12).trans h23).trans h34).trans h45).symm
    have hgreed : ∀ (i0 : Fin 6) (step : ℕ), (step = 1 ∨ step = 5) → ∀ c0 ∈ L i0,
        c0 ∉ L ⟨(i0.1 + 5 * step) % 6, Nat.mod_lt _ (by decide)⟩ →
        ∃ col : Fin 6 → Fin 7, (∀ i, col i ∈ L i) ∧ (∀ i, col i ≠ col (nxt i)) := by
      intro i0 step hstep c0 hc0 hnot_last
      let pos (t : ℕ) : Fin 6 := ⟨(i0.1 + t * step) % 6, Nat.mod_lt _ (by decide)⟩
      have hstep_build : ∀ t : ℕ, t ≤ 5 →
          ∃ f : ℕ → Fin 7, f 0 = c0 ∧ (∀ s ≤ t, f s ∈ L (pos s)) ∧ (∀ s < t, f s ≠ f (s + 1)) := by
        intro t ht
        induction t with
        | zero => exact ⟨fun _ => c0, rfl, fun s hs => by rw [Nat.le_zero.mp hs]; convert hc0 using 2; exact Fin.ext (by dsimp [pos]; omega), fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ t ih =>
          obtain ⟨f, hf0, hfL, hfn⟩ := ih (by omega)
          have hpos : 0 < ((L (pos (t + 1))).erase (f t)).card := by
            have := hL_ge2 (pos (t + 1))
            by_cases hm : f t ∈ L (pos (t + 1))
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨cnew, hcnew⟩ := card_pos.mp hpos
          obtain ⟨hcne, hcmem⟩ := mem_erase.mp hcnew
          refine ⟨fun s => if s = t + 1 then cnew else f s, by dsimp only; rw [if_neg (Nat.succ_ne_zero _).symm, hf0], ?_, ?_⟩
          · intro s hs; dsimp only
            by_cases hst : s = t + 1
            · rw [if_pos hst, hst]; exact hcmem
            · rw [if_neg hst]; exact hfL s (by omega)
          · intro s hs; dsimp only
            by_cases hst : s = t
            · subst hst; rw [if_neg (by omega), if_pos rfl]; exact hcne.symm
            · rw [if_neg (by omega), if_neg (by omega)]; exact hfn s (by omega)
      obtain ⟨f, hf0, hfL, hfn⟩ := hstep_build 5 le_rfl
      have hwrap : f 5 ≠ f 0 := fun heq => hnot_last (by rw [← hf0, ← heq]; exact hfL 5 le_rfl)
      let idx (i : Fin 6) : ℕ := if step = 1 then (i.1 + 6 - i0.1) % 6 else (i0.1 + 6 - i.1) % 6
      have hpos_idx : ∀ i : Fin 6, pos (idx i) = i := fun i => Fin.ext (by
        dsimp [pos, idx]; rcases hstep with rfl | rfl
        · rw [if_pos rfl]; omega
        · rw [if_neg (by decide)]; omega)
      have hidx_le5 : ∀ i : Fin 6, idx i ≤ 5 := fun i => by dsimp [idx]; split_ifs <;> omega
      refine ⟨fun i => f (idx i), fun i => ?_, fun i => ?_⟩
      · have := hfL (idx i) (hidx_le5 i); rwa [hpos_idx i] at this
      · have hpos_surj : ∀ j : Fin 6, ∃ t ≤ 5, pos t = j := fun j => ⟨idx j, hidx_le5 j, hpos_idx j⟩
        have hidx_pos : ∀ t ≤ 5, idx (pos t) = t := fun t ht => by
          dsimp [idx, pos]; rcases hstep with rfl | rfl
          · rw [if_pos rfl]; omega
          · rw [if_neg (by decide)]; omega
        obtain ⟨t, ht, rfl⟩ := hpos_surj i
        dsimp only; rw [hidx_pos t ht]
        rcases hstep with rfl | rfl
        · by_cases ht5 : t = 5
          · subst ht5
            have heq : nxt (pos 5) = pos 0 := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq, hidx_pos 0 (by omega)]; exact hwrap
          · have heq : nxt (pos t) = pos (t + 1) := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq, hidx_pos (t + 1) (by omega)]; exact hfn t (by omega)
        · by_cases ht0 : t = 0
          · subst ht0
            have heq : nxt (pos 0) = pos 5 := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq, hidx_pos 5 (by omega)]; exact hwrap.symm
          · have heq : nxt (pos t) = pos (t - 1) := Fin.ext (by dsimp [nxt, pos]; omega)
            rw [heq, hidx_pos (t - 1) (by omega)]
            have h1 := hfn (t - 1) (by omega)
            have h2 : t - 1 + 1 = t := by omega
            rw [h2] at h1; exact h1.symm
    obtain ⟨i0, c, hcL, hc_not⟩ := hex_diff
    rcases hc_not with hnot_next | hnot_prev
    · exact hgreed i0 5 (Or.inr rfl) c hcL (by
        have heq : (⟨(i0.1 + 5 * 5) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = nxt i0 := Fin.ext (by dsimp [nxt]; omega)
        rwa [heq])
    · exact hgreed i0 1 (Or.inl rfl) c hcL hnot_prev

private lemma hall_defect {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (X : Finset α) (t : α → Finset β) (r : ℕ)
    (h : ∀ A ⊆ X, r ≤ (X \ A).card + (A.biUnion t).card) :
    ∃ (X' : Finset α) (f : α → β), X' ⊆ X ∧ X'.card = r ∧
      (∀ x ∈ X', f x ∈ t x) ∧ (∀ x1 ∈ X', ∀ x2 ∈ X', x1 ≠ x2 → f x1 ≠ f x2) := by
  have hr_le : r ≤ X.card := by
    have := h ∅ (empty_subset X)
    rw [sdiff_empty, biUnion_empty, card_empty] at this; omega
  let d := X.card - r
  let t' : ↑X → Finset (Sum β (Fin d)) := fun x =>
    (t x.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hhall : ∀ s : Finset ↑X, s.card ≤ (s.biUnion t').card := by
    intro s
    by_cases hs : s.Nonempty
    · let A : Finset α := s.image Subtype.val
      have hAX : A ⊆ X := fun x hx => by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2
      have hAs : A.card = s.card := card_image_of_injective s Subtype.val_injective
      have hbi : s.biUnion t' = (A.biUnion t).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
        ext z; simp only [t', A, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨x, hxs, ⟨b, hbt, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨b, ⟨x.1, ⟨x, hxs, rfl⟩, hbt⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨b, ⟨a, ⟨x, hxs, rfl⟩, hbt⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨x, hxs, Or.inl ⟨b, hbt, rfl⟩⟩
          · obtain ⟨x0, hx0⟩ := hs
            exact ⟨x0, hx0, Or.inr ⟨k, rfl⟩⟩
      have hdisj : Disjoint ((A.biUnion t).image (Sum.inl : β → Sum β (Fin d)))
          ((univ : Finset (Fin d)).image Sum.inr) :=
        disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
      rw [hbi, card_union_of_disjoint hdisj,
          card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
      have hdef := h A hAX
      have hsdiff : (X \ A).card + A.card = X.card := by
        rw [← card_sdiff_add_card_inter X A, inter_eq_right.mpr hAX]
      dsimp only [d]; omega
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]; exact Nat.zero_le _
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').mp hhall
  let Xreal : Finset ↑X := univ.filter fun x : ↑X => (g x).isLeft
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, fun _ => Classical.arbitrary _, empty_subset _, card_empty, by simp, by simp⟩
  have hcomp_le : (univ \ Xreal).card ≤ d := by
    have hsub : (univ \ Xreal).image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have hnotL : ¬ (g x).isLeft := fun hl => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hl⟩)
      cases hgx : g x with
      | inl _ => rw [hgx] at hnotL; exact absurd rfl hnotL
      | inr k => exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ hginj, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at h1
    exact h1
  have hXr_ge : r ≤ Xreal.card := by
    have hsd := card_sdiff_add_card_inter (univ : Finset ↑X) Xreal
    rw [univ_inter, card_univ, Fintype.card_coe] at hsd
    dsimp only [d] at hcomp_le; omega
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hXr_ge
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < S'.card)
  have hx0L : (g x0).isLeft := (mem_filter.mp (hS'sub hx0)).2
  have hb0_ex : ∃ b0 : β, g x0 = Sum.inl b0 := by
    cases hgx : g x0 with
    | inl b => exact ⟨b, rfl⟩
    | inr _ => rw [hgx] at hx0L; simp at hx0L
  obtain ⟨b0, _⟩ := hb0_ex
  let f : α → β := fun a =>
    if ha : a ∈ X then
      match g ⟨a, ha⟩ with
      | Sum.inl b => b
      | Sum.inr _ => b0
    else b0
  refine ⟨S'.image Subtype.val, f, ?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  · rw [card_image_of_injective _ Subtype.val_injective, hS'card]
  · intro a ha
    obtain ⟨x, hxS', rfl⟩ := mem_image.mp ha
    have hxL : (g x).isLeft := (mem_filter.mp (hS'sub hxS')).2
    have hgx_mem := hgt x
    dsimp only [f]; rw [dif_pos x.2]
    cases hgx : g x with
    | inl b =>
      dsimp only
      rw [hgx] at hgx_mem
      dsimp only [t'] at hgx_mem
      rcases mem_union.mp hgx_mem with h1 | h2
      · obtain ⟨b', hb', hb'eq⟩ := mem_image.mp h1
        exact Sum.inl.inj hb'eq ▸ hb'
      · obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
    | inr _ => rw [hgx] at hxL; simp at hxL
  · intro a1 ha1 a2 ha2 hne
    obtain ⟨x1, hx1S', rfl⟩ := mem_image.mp ha1
    obtain ⟨x2, hx2S', rfl⟩ := mem_image.mp ha2
    have hx1L : (g x1).isLeft := (mem_filter.mp (hS'sub hx1S')).2
    have hx2L : (g x2).isLeft := (mem_filter.mp (hS'sub hx2S')).2
    dsimp only [f]; rw [dif_pos x1.2, dif_pos x2.2]
    cases hgx1 : g x1 with
    | inr _ => rw [hgx1] at hx1L; simp at hx1L
    | inl b1 =>
      cases hgx2 : g x2 with
      | inr _ => rw [hgx2] at hx2L; simp at hx2L
      | inl b2 =>
        dsimp only; intro hbeq
        have : g x1 = g x2 := by rw [hgx1, hgx2, hbeq]
        exact hne (congrArg Subtype.val (hginj this))

private lemma max_match_ge2_fin5 {α : Type*} [DecidableEq α]
    (V : Finset α) (hV5 : V.card = 5)
    (E : Finset (Finset α)) (hE2 : ∀ e ∈ E, e.card = 2 ∧ e ⊆ V)
    (hE5 : 5 ≤ E.card) :
    ∃ e1 ∈ E, ∃ e2 ∈ E, Disjoint e1 e2 := by
  obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨he02, he0V⟩ := hE2 e0 he0
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he02
  let R := V \ {a, b}
  have hR3 : R.card = 3 := by
    dsimp only [R]
    have h := card_sdiff_add_card_inter V {a, b}
    rw [inter_eq_right.mpr he0V, card_pair hab, hV5] at h; omega
  by_cases hexR : ∃ e ∈ E, e ⊆ R
  · obtain ⟨e, heE, heR⟩ := hexR
    exact ⟨{a, b}, he0, e, heE, disjoint_right.mpr fun x hxe => (mem_sdiff.mp (heR hxe)).2⟩
  · push Not at hexR
    let Ea := (E.erase {a, b}).filter fun e => a ∈ e
    let Eb := (E.erase {a, b}).filter fun e => b ∈ e
    have hcover : E.erase {a, b} ⊆ Ea ∪ Eb := by
      intro e he
      obtain ⟨hene, heE⟩ := mem_erase.mp he
      have hnotR := hexR e heE
      rw [subset_iff] at hnotR; push Not at hnotR
      obtain ⟨x, hxe, hxnotR⟩ := hnotR
      have hxab : x ∈ ({a, b} : Finset α) := by
        by_contra hnot; exact hxnotR (mem_sdiff.mpr ⟨(hE2 e heE).2 hxe, hnot⟩)
      simp only [mem_insert, mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨he, hxe⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, hxe⟩)
    have hdisj_ab : Disjoint Ea Eb := disjoint_filter.mpr fun e he hae hbe => by
      obtain ⟨hene, heE⟩ := mem_erase.mp he
      have hsub : ({a, b} : Finset α) ⊆ e := insert_subset hae (singleton_subset_iff.mpr hbe)
      exact hene (eq_of_subset_of_card_le hsub (by rw [card_pair hab, (hE2 e heE).1])).symm
    have hsum4 : 4 ≤ Ea.card + Eb.card := by
      have h1 := card_le_card hcover
      rw [card_union_of_disjoint hdisj_ab, card_erase_of_mem he0] at h1; omega
    have hEa_le3 : Ea.card ≤ 3 := by
      have hsub : Ea.card ≤ R.card := by
        refine card_le_card_of_injOn (fun e => if h : (e.erase a).Nonempty then h.choose else a) ?_ ?_
        · intro e he
          obtain ⟨he', hae⟩ := mem_filter.mp he
          obtain ⟨hene, heE⟩ := mem_erase.mp he'
          have hne : (e.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem hae, (hE2 e heE).1]; omega)
          simp only [hne, ↓reduceDIte]
          obtain ⟨hxa, hxe⟩ := mem_erase.mp hne.choose_spec
          refine mem_sdiff.mpr ⟨(hE2 e heE).2 hxe, fun hxab => ?_⟩
          simp only [mem_insert, mem_singleton] at hxab
          rcases hxab with h | h
          · exact hxa h
          · have hsub' : ({a, b} : Finset α) ⊆ e := insert_subset hae (singleton_subset_iff.mpr (h ▸ hxe))
            exact hene (eq_of_subset_of_card_le hsub' (by rw [card_pair hab, (hE2 e heE).1])).symm
        · intro e1 h1 e2 h2 hEq
          obtain ⟨h1', ha1⟩ := mem_filter.mp h1; obtain ⟨h2', ha2⟩ := mem_filter.mp h2
          have h12 := (hE2 e1 (mem_of_mem_erase h1')).1; have h22 := (hE2 e2 (mem_of_mem_erase h2')).1
          have hne1 : (e1.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha1, h12]; omega)
          have hne2 : (e2.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha2, h22]; omega)
          simp only [hne1, hne2, ↓reduceDIte] at hEq
          obtain ⟨hx1, hx1e⟩ := mem_erase.mp hne1.choose_spec
          obtain ⟨hx2, hx2e⟩ := mem_erase.mp hne2.choose_spec
          have he1 : e1 = {a, hne1.choose} := (eq_of_subset_of_card_le (insert_subset ha1 (singleton_subset_iff.mpr hx1e)) (by rw [card_pair hx1.symm, h12])).symm
          have he2 : e2 = {a, hne2.choose} := (eq_of_subset_of_card_le (insert_subset ha2 (singleton_subset_iff.mpr hx2e)) (by rw [card_pair hx2.symm, h22])).symm
          rw [he1, he2, hEq]
      omega
    have hEb_le3 : Eb.card ≤ 3 := by
      have hsub : Eb.card ≤ R.card := by
        refine card_le_card_of_injOn (fun e => if h : (e.erase b).Nonempty then h.choose else b) ?_ ?_
        · intro e he
          obtain ⟨he', hbe⟩ := mem_filter.mp he
          obtain ⟨hene, heE⟩ := mem_erase.mp he'
          have hne : (e.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem hbe, (hE2 e heE).1]; omega)
          simp only [hne, ↓reduceDIte]
          obtain ⟨hxb, hxe⟩ := mem_erase.mp hne.choose_spec
          refine mem_sdiff.mpr ⟨(hE2 e heE).2 hxe, fun hxab => ?_⟩
          simp only [mem_insert, mem_singleton] at hxab
          rcases hxab with h | h
          · have hsub' : ({a, b} : Finset α) ⊆ e := insert_subset (h ▸ hxe) (singleton_subset_iff.mpr hbe)
            exact hene (eq_of_subset_of_card_le hsub' (by rw [card_pair hab, (hE2 e heE).1])).symm
          · exact hxb h
        · intro e1 h1 e2 h2 hEq
          obtain ⟨h1', hb1⟩ := mem_filter.mp h1; obtain ⟨h2', hb2⟩ := mem_filter.mp h2
          have h12 := (hE2 e1 (mem_of_mem_erase h1')).1; have h22 := (hE2 e2 (mem_of_mem_erase h2')).1
          have hne1 : (e1.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem hb1, h12]; omega)
          have hne2 : (e2.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem hb2, h22]; omega)
          simp only [hne1, hne2, ↓reduceDIte] at hEq
          obtain ⟨hx1, hx1e⟩ := mem_erase.mp hne1.choose_spec
          obtain ⟨hx2, hx2e⟩ := mem_erase.mp hne2.choose_spec
          have he1 : e1 = {b, hne1.choose} := (eq_of_subset_of_card_le (insert_subset hb1 (singleton_subset_iff.mpr hx1e)) (by rw [card_pair hx1.symm, h12])).symm
          have he2 : e2 = {b, hne2.choose} := (eq_of_subset_of_card_le (insert_subset hb2 (singleton_subset_iff.mpr hx2e)) (by rw [card_pair hx2.symm, h22])).symm
          rw [he1, he2, hEq]
      omega
    have hEa_ge1 : 1 ≤ Ea.card := by omega
    have hEb_ge1 : 1 ≤ Eb.card := by omega
    -- Either |Ea| >= 2 and |Eb| >= 1, or |Eb| >= 2 and |Ea| >= 1; WLOG pick from the smaller and a disjoint one from the larger!
    have hpick : ∀ (X Y : Finset (Finset α)) (u v : α), u ≠ v →
        (∀ e ∈ X, e ∈ E ∧ e ≠ {u, v} ∧ u ∈ e) →
        (∀ e ∈ Y, e ∈ E ∧ e ≠ {u, v} ∧ v ∈ e) →
        2 ≤ X.card → 1 ≤ Y.card → ∃ e1 ∈ E, ∃ e2 ∈ E, Disjoint e1 e2 := by
      intro X Y u v huv hX hY hX2 hY1
      obtain ⟨e2, he2Y⟩ := card_pos.mp (by omega : 0 < Y.card)
      obtain ⟨he2E, he2ne, hv2⟩ := hY e2 he2Y
      have hu2 : u ∉ e2 := fun hu => he2ne (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv2)) (by rw [card_pair huv, (hE2 e2 he2E).1])).symm
      have hne2 : (e2.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv2, (hE2 e2 he2E).1]; omega)
      obtain ⟨y, hy⟩ := hne2
      obtain ⟨hyv, hye2⟩ := mem_erase.mp hy
      have he2eq : e2 = {v, y} := (eq_of_subset_of_card_le (insert_subset hv2 (singleton_subset_iff.mpr hye2)) (by rw [card_pair hyv.symm, (hE2 e2 he2E).1])).symm
      have huy : u ≠ y := fun h => hu2 (h ▸ hye2)
      have hposX : 0 < (X.erase {u, y}).card := by
        by_cases hm : ({u, y} : Finset α) ∈ X
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨e1, he1⟩ := card_pos.mp hposX
      obtain ⟨he1ne, he1X⟩ := mem_erase.mp he1
      obtain ⟨he1E, he1neuv, hu1⟩ := hX e1 he1X
      refine ⟨e1, he1E, e2, he2E, disjoint_left.mpr fun z hz1 hz2 => ?_⟩
      rw [he2eq, mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact he1neuv (eq_of_subset_of_card_le (insert_subset hu1 (singleton_subset_iff.mpr hz1)) (by rw [card_pair huv, (hE2 e1 he1E).1])).symm
      · exact he1ne (eq_of_subset_of_card_le (insert_subset hu1 (singleton_subset_iff.mpr hz1)) (by rw [card_pair huy, (hE2 e1 he1E).1])).symm
    by_cases h2 : 2 ≤ Ea.card
    · exact hpick Ea Eb a b hab
        (fun e he => ⟨mem_of_mem_erase (mem_filter.mp he).1, (mem_erase.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
        (fun e he => ⟨mem_of_mem_erase (mem_filter.mp he).1, (mem_erase.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
        h2 hEb_ge1
    · exact hpick Eb Ea b a hab.symm
        (fun e he => ⟨mem_of_mem_erase (mem_filter.mp he).1, by rw [pair_comm]; exact (mem_erase.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
        (fun e he => ⟨mem_of_mem_erase (mem_filter.mp he).1, by rw [pair_comm]; exact (mem_erase.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
        (by omega) hEa_ge1




private structure H4Ctx
    (L M L3 : Finset (Finset (Fin 13))) (d3 : Fin 13 → ℕ)
    (P Q : Finset (Fin 13)) (G2 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)) : Prop where
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  hd3_def : d3 = fun v => (L3.filter fun b => v ∈ b).card
  hP_def : P = univ.filter fun v => d3 v ≤ 2
  hQ_def : Q = univ.filter fun v => 3 ≤ d3 v
  hG2_def : G2 = L.filter fun e => e.card = 2
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb3 : ∀ b ∈ L, b.card ≤ 3
  hML : M ⊆ L
  hL3M : ∀ a ∈ L3, a ∈ M
  hno : ¬ ∃ (k : ℕ) (c3' : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3' A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
  h12 : L3.card = 12
  hd4 : ∀ v : Fin 13, d3 v ≤ 4
  hP7 : P.card = 7
  hn3 : (univ.filter fun v : Fin 13 => d3 v = 3).card = 0
  hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
  hScard : ∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3
  h3_L3 : ∀ b ∈ L3, b.card = 3
  hPQ_disj : Disjoint P Q
  hPQ_union : P ∪ Q = univ
  hQ6 : Q.card = 6
  hdQ4 : ∀ q ∈ Q, d3 q = 4
  hsumP12 : ∑ v ∈ P, d3 v = 12
  hG2_iff : ∀ u v : Fin 13, u ≠ v → ({u, v} ∈ G2 ↔ ∀ t ∈ L3, ¬ (u ∈ t ∧ v ∈ t))
  hG2_deg : ∀ v : Fin 13, (G2.filter fun e => v ∈ e).card = 12 - 2 * d3 v
  hsum_pPairs_le3 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 ≤ 3
  hnonP_le2 : ∀ v ∈ P, (P.filter fun w => w ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ w ∈ t).card ≤ 2
  hv_colors_card : ∀ v : Fin 13, (univ.filter fun c : Fin 7 => v ∈ S c).card = d3 v
  hcol_card3 : ∀ c : Fin 7, (S c).card = 3 → ∃ A : ↑L3, c3 A = c ∧ S c = A.1
  hcol_card6 : ∀ c : Fin 7, (S c).card = 6 → ∃ A B : ↑L3, A ≠ B ∧ c3 A = c ∧ c3 B = c ∧ Disjoint A.1 B.1 ∧ S c = A.1 ∪ B.1
  hno_4col_3 : ∀ A : Finset (Fin 13), A.card = 3 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3
  hno_4col_4 : ∀ A : Finset (Fin 13), A.card = 4 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3
  hno_3col_5 : ∀ A : Finset (Fin 13), A.card = 5 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 2
  hno_2col_6 : (univ.filter fun c : Fin 7 => Q ⊆ S c).card ≤ 1
  h3col_4_out_le1 : ∀ (A : Finset (Fin 13)), A.card = 4 →
      (univ.filter fun c : Fin 7 => A ⊆ S c).card = 3 →
      ∀ T : ↑L3, c3 T ∉ univ.filter (fun c : Fin 7 => A ⊆ S c) → (T.1 ∩ A).card ≤ 1
  h4sub_unique : ∀ A1 A2 : Finset (Fin 13), A1 ⊆ Q → A2 ⊆ Q → A1.card = 4 → A2.card = 4 → A1 ≠ A2 →
      ¬ ((univ.filter fun c : Fin 7 => A1 ⊆ S c).card = 3 ∧ (univ.filter fun c : Fin 7 => A2 ⊆ S c).card = 3)
  hQ_biUnion_card : ∀ (C : Finset (Fin 7)) (A : Finset (Fin 13)), A ⊆ Q →
      (A.biUnion fun q => C.filter fun c => q ∉ S c).card =
      C.card - (C.filter fun c => A ⊆ S c).card

private structure H4bCtx
    (L M L3 : Finset (Finset (Fin 13))) (d3 : Fin 13 → ℕ)
    (P Q : Finset (Fin 13)) (G2 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (P2 : Finset (Fin 13)) (v1 v2 : Fin 13) (T1 T2 : ↑L3) (c1 c2 : Fin 7) : Prop where
  hP2_def : P2 = P.filter fun v => d3 v = 2
  hc1_def : c1 = c3 T1
  hc2_def : c2 = c3 T2
  hP2_card : P2.card = 5
  hv12 : v1 ≠ v2
  hv1P : v1 ∈ P
  hv2P : v2 ∈ P
  hv1_d1 : d3 v1 = 1
  hv2_d1 : d3 v2 = 1
  hdP2 : ∀ v ∈ P2, d3 v = 2
  hP2_eq_er : P2 = (P.erase v1).erase v2
  hP2_d3 : ∀ v ∈ P, v ≠ v1 → v ≠ v2 → d3 v = 2
  hT1_eq : L3.filter (fun t => v1 ∈ t) = {T1.1}
  hT2_eq : L3.filter (fun t => v2 ∈ t) = {T2.1}
  hv1_T1 : v1 ∈ T1.1
  hv2_T2 : v2 ∈ T2.1
  hv1_S_iff : ∀ c : Fin 7, v1 ∈ S c ↔ c = c1
  hv2_S_iff : ∀ c : Fin 7, v2 ∈ S c ↔ c = c2
  hv1_G2 : ∀ x : Fin 13, x ∉ T1.1 → {v1, x} ∈ G2
  hv2_G2 : ∀ x : Fin 13, x ∉ T2.1 → {v2, x} ∈ G2
  hS5_card : (S 5).card = 3
  hS6_card : (S 6).card = 3
  hex_col_uz : ∀ (c5 : Fin 7), ∀ u ∈ S c5 ∩ P2, ∀ z ∈ Q, {u, z} ∈ G2 →
      ∃ c : Fin 7, c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c
  hQ_nbrs_u : ∀ (c5 : Fin 7), (S c5).card = 3 → ∀ u ∈ S c5 ∩ P2,
      6 - (3 - (S c5 ∩ P).card) - 2 ≤ (Q.filter fun q => {u, q} ∈ G2).card
  hex_col_q_avoid2 : ∀ (ca cb : Fin 7) (z : Fin 13), z ∈ Q →
      ∃ c : Fin 7, c ≠ ca ∧ c ≠ cb ∧ z ∉ S c
set_option maxHeartbeats 1600000 in
private lemma h4_build_ctx :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
      (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 3) →
      M ⊆ L → (∀ a ∈ L3, a ∈ M) →
      (¬ ∃ (k : ℕ) (c3' : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3' A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
      L3.card = 12 → (∀ v : Fin 13, d3 v ≤ 4) → P.card = 7 →
      (univ.filter fun v : Fin 13 => d3 v = 3).card = 0 →
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) →
      (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3) →
      H4Ctx L M L3 d3 P Q G2 c3 S := by
  intro L M L3 d3 P Q G2 c3 S hsize hlin hcov hb3 hML hL3M hno h12 hd4 hP7 hn3 hc3 hS hScard
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb =>
    le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2
  have hsum36 : ∑ v : Fin 13, d3 v = 36 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp
    rw [h1, sum_congr rfl h3_L3, sum_const, smul_eq_mul, h12]
  have hPQ_disj : Disjoint P Q := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hQ6 : Q.card = 6 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ_union, card_univ, Fintype.card_fin, hP7] at h; omega
  have hdQ4 : ∀ v ∈ Q, d3 v = 4 := fun v hv => by
    have hge3 : 3 ≤ d3 v := (mem_filter.mp hv).2
    have hle4 : d3 v ≤ 4 := hd4 v
    have hne3 : d3 v ≠ 3 := fun h3 => by
      have hpos : 0 < (univ.filter fun u : Fin 13 => d3 u = 3).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h3⟩⟩
      omega
    omega
  have hsumQ24 : ∑ v ∈ Q, d3 v = 24 := by
    rw [sum_congr rfl hdQ4, sum_const, smul_eq_mul, hQ6]
  have hsumP12 : ∑ v ∈ P, d3 v = 12 := by
    have hsp := sum_union (f := d3) hPQ_disj
    rw [hPQ_union, hsum36, hsumQ24] at hsp; omega
  -- Graph G2 characterization & degrees
  have hG2_iff : ∀ u v : Fin 13, u ≠ v →
      ({u, v} ∈ G2 ↔ ∀ t ∈ L3, ¬ (u ∈ t ∧ v ∈ t)) := by
    intro u v huv
    constructor
    · intro hG2 t ht ⟨hut, hvt⟩
      obtain ⟨huvL, _⟩ := mem_filter.mp hG2
      obtain ⟨htL, ht3⟩ := mem_filter.mp ht
      have hne : ({u, v} : Finset (Fin 13)) ≠ t := fun h => by
        have := congrArg Finset.card h; rw [card_pair huv] at this; omega
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ ({u, v} : Finset (Fin 13)) ∩ t :=
        insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hut⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hvt⟩))
      have h2 := card_le_card hsub; rw [card_pair huv] at h2
      have h1 := hlin {u, v} huvL t htL hne; omega
    · intro hno3
      obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
      have he_not3 : e.card < 3 := by
        by_contra h3; push Not at h3
        exact hno3 e (mem_filter.mpr ⟨heL, h3⟩) ⟨hue, hve⟩
      have he2 : e.card = 2 := by have := hsize e heL; omega
      have heq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hve)
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])).symm
      rw [← heq]; exact mem_filter.mpr ⟨heL, he2⟩
  have hG2_deg : ∀ v : Fin 13, (G2.filter fun e => v ∈ e).card = 12 - 2 * d3 v := by
    intro v
    have hbij : (G2.filter fun e => v ∈ e).card =
        (univ.filter fun u : Fin 13 => u ≠ v ∧ ∀ t ∈ L3, ¬ (v ∈ t ∧ u ∈ t)).card := by
      refine card_bij (fun e he => if h : (e.erase v).Nonempty then h.choose else 0) ?_ ?_ ?_
      · intro e he
        obtain ⟨heG, hve⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp heG).2
        have hne : (e.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega)
        simp only [hne, ↓reduceDIte]
        obtain ⟨huv, hue⟩ := mem_erase.mp hne.choose_spec
        have he_eq : e = {v, hne.choose} := (eq_of_subset_of_card_le
          (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair huv.symm, he2])).symm
        exact mem_filter.mpr ⟨mem_univ _, huv, (hG2_iff v hne.choose huv.symm).mp (he_eq ▸ heG)⟩
      · intro e1 he1 e2 he2 hEq
        obtain ⟨he1G, hv1⟩ := mem_filter.mp he1; obtain ⟨he2G, hv2⟩ := mem_filter.mp he2
        have hne1 : (e1.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv1, (mem_filter.mp he1G).2]; omega)
        have hne2 : (e2.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv2, (mem_filter.mp he2G).2]; omega)
        simp only [hne1, hne2, ↓reduceDIte] at hEq
        obtain ⟨hu1, hu1e⟩ := mem_erase.mp hne1.choose_spec
        obtain ⟨hu2, hu2e⟩ := mem_erase.mp hne2.choose_spec
        have h1eq : e1 = {v, hne1.choose} := (eq_of_subset_of_card_le
          (insert_subset hv1 (singleton_subset_iff.mpr hu1e)) (by rw [card_pair hu1.symm, (mem_filter.mp he1G).2])).symm
        have h2eq : e2 = {v, hne2.choose} := (eq_of_subset_of_card_le
          (insert_subset hv2 (singleton_subset_iff.mpr hu2e)) (by rw [card_pair hu2.symm, (mem_filter.mp he2G).2])).symm
        rw [h1eq, h2eq, hEq]
      · intro u hu
        obtain ⟨_, huv, hno3⟩ := mem_filter.mp hu
        have hmem : {v, u} ∈ G2.filter fun e => v ∈ e :=
          mem_filter.mpr ⟨(hG2_iff v u huv.symm).mpr hno3, mem_insert_self _ _⟩
        refine ⟨{v, u}, hmem, ?_⟩
        have hne : (({v, u} : Finset (Fin 13)).erase v).Nonempty :=
          ⟨u, mem_erase.mpr ⟨huv, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        simp only [hne, ↓reduceDIte]
        obtain ⟨h1, h2⟩ := mem_erase.mp hne.choose_spec
        simp only [mem_insert, mem_singleton] at h2
        exact h2.resolve_left h1
    have htri_nbrs : (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t).card = 2 * d3 v := by
      have hEq : (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t) =
          (L3.filter fun t => v ∈ t).biUnion (fun t => t.erase v) := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase]
        constructor
        · rintro ⟨huv, t, ht, hvt, hut⟩; exact ⟨t, ⟨ht, hvt⟩, huv, hut⟩
        · rintro ⟨t, ⟨ht, hvt⟩, huv, hut⟩; exact ⟨huv, t, ht, hvt, hut⟩
      rw [hEq, card_biUnion]
      · rw [sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, h3_L3 t (mem_filter.mp ht).1]]
        rw [sum_const, smul_eq_mul, mul_comm]
      · intro t1 ht1 t2 ht2 hne
        refine disjoint_left.mpr fun u hu1 hu2 => ?_
        obtain ⟨huv, hut1⟩ := mem_erase.mp hu1; obtain ⟨_, hut2⟩ := mem_erase.mp hu2
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hut1, hut2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩))
        have h2 := card_le_card hsub; rw [card_pair huv] at h2
        have h1 := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
        omega
    have hdisj : Disjoint (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t)
        (univ.filter fun u : Fin 13 => u ≠ v ∧ ∀ t ∈ L3, ¬ (v ∈ t ∧ u ∈ t)) :=
      disjoint_filter.mpr fun u _ ⟨_, t, ht, hvt, hut⟩ h2 => h2.2 t ht ⟨hvt, hut⟩
    have hun : (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t) ∪
        (univ.filter fun u : Fin 13 => u ≠ v ∧ ∀ t ∈ L3, ¬ (v ∈ t ∧ u ∈ t)) = univ.erase v := by
      ext u; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro huv
        by_cases h : ∃ t ∈ L3, v ∈ t ∧ u ∈ t
        · exact Or.inl ⟨huv, h⟩
        · exact Or.inr ⟨huv, fun t ht ⟨h1, h2⟩ => h ⟨t, ht, h1, h2⟩⟩
    have hcu := card_union_of_disjoint hdisj
    rw [hun, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, htri_nbrs] at hcu
    omega
  -- Pair counts: ∑ C(|t ∩ P|, 2) ≤ 3, a3 ≤ 3, nonP v ≤ 2 for every v ∈ P!
  have hqpb_le15 : ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 15 := by
    have h1 : ∀ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 = ((t ∩ Q).powersetCard 2).card := fun t _ => by
      rw [card_powersetCard, Nat.choose_two_right]
    rw [sum_congr rfl h1, ← card_biUnion]
    · have hsub : L3.biUnion (fun t => (t ∩ Q).powersetCard 2) ⊆ Q.powersetCard 2 :=
        biUnion_subset.mpr fun t _ => powersetCard_mono inter_subset_right
      exact (card_le_card hsub).trans (by rw [card_powersetCard, hQ6]; decide)
    · intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1; obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2
      have hsub : p ⊆ t1 ∩ t2 := subset_inter (hp1s.trans inter_subset_left) (hp2s.trans inter_subset_left)
      have h2 := card_le_card hsub; rw [hp1c] at h2
      have h1' := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne; omega
  have hsum_tQ : ∑ t ∈ L3, (t ∩ Q).card = 24 := by
    have h1 : ∑ v ∈ Q, d3 v = ∑ t ∈ L3, (t ∩ Q).card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp [mem_inter, and_comm]
    rw [← h1, hsumQ24]
  have hsum_tP : ∑ t ∈ L3, (t ∩ P).card = 12 := by
    have h1 : ∑ v ∈ P, d3 v = ∑ t ∈ L3, (t ∩ P).card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp [mem_inter, and_comm]
    rw [← h1, hsumP12]
  have hsum_pPairs_le3 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 ≤ 3 := by
    have hpt : ∀ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 + 2 * (t ∩ Q).card =
        (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 + 3 := by
      intro t ht
      have hsum3 : (t ∩ P).card + (t ∩ Q).card = 3 := by
        have h := card_union_of_disjoint (s := t ∩ P) (t := t ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 t ht] at h; exact h.symm
      have hfin : ∀ p q : Fin 4, p.1 + q.1 = 3 → p.1 * (p.1 - 1) / 2 + 2 * q.1 = q.1 * (q.1 - 1) / 2 + 3 := by decide
      exact hfin ⟨(t ∩ P).card, by omega⟩ ⟨(t ∩ Q).card, by omega⟩ hsum3
    have hsum := sum_congr rfl hpt
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, h12, hsum_tQ] at hsum
    omega
  have ha3_le3 : (L3.filter fun t => t ⊆ Q).card ≤ 3 := by
    have hpt : ∀ t ∈ L3, (t ∩ P).card + (if t ⊆ Q then 1 else 0) ≤
        1 + (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      intro t ht
      have hsum3 : (t ∩ P).card + (t ∩ Q).card = 3 := by
        have h := card_union_of_disjoint (s := t ∩ P) (t := t ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 t ht] at h; exact h.symm
      have hiff : t ⊆ Q ↔ (t ∩ P).card = 0 := by
        constructor
        · intro hsub; rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro x hx; exact disjoint_right.mp hPQ_disj (hsub (mem_inter.mp hx).1) (mem_inter.mp hx).2
        · intro h0 x hxt
          rcases mem_union.mp (hPQ_union.symm ▸ mem_univ x) with hxP | hxQ
          · exfalso; have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, hxP⟩⟩; omega
          · exact hxQ
      split_ifs with hq
      · rw [hiff.mp hq]
      · have hne0 : (t ∩ P).card ≠ 0 := fun h0 => hq (hiff.mpr h0)
        have hfin : ∀ p : Fin 4, p.1 ≠ 0 → p.1 ≤ 1 + p.1 * (p.1 - 1) / 2 := by decide
        have := hfin ⟨(t ∩ P).card, by omega⟩ hne0; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, h12, hsum_tP,
        ← sum_filter, sum_const, smul_eq_mul, mul_one] at hsum
    omega
  let nonP (v : Fin 13) : ℕ := (P.filter fun u => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t).card
  have hnonP_eq : ∀ v ∈ P, nonP v = ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1) := by
    intro v hvP
    have hEq : (P.filter fun u => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t) =
        (L3.filter fun t => v ∈ t).biUnion (fun t => (t ∩ P).erase v) := by
      ext u; simp only [mem_filter, mem_biUnion, mem_erase, mem_inter]
      constructor
      · rintro ⟨huP, huv, t, ht, hvt, hut⟩; exact ⟨t, ⟨ht, hvt⟩, huv, hut, huP⟩
      · rintro ⟨t, ⟨ht, hvt⟩, huv, hut, huP⟩; exact ⟨huP, huv, t, ht, hvt, hut⟩
    dsimp only [nonP]; rw [hEq, card_biUnion]
    · exact sum_congr rfl fun t ht => card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hvP⟩)
    · intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun u hu1 hu2 => ?_
      obtain ⟨huv, hu1'⟩ := mem_erase.mp hu1; obtain ⟨_, hu2'⟩ := mem_erase.mp hu2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1').1, (mem_inter.mp hu2').1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩))
      have h2 := card_le_card hsub; rw [card_pair huv] at h2
      have h1 := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
      omega
  have hnonP_le2 : ∀ v ∈ P, nonP v ≤ 2 := by
    intro v hvP; rw [hnonP_eq v hvP]
    by_cases hexP : ∃ T0 ∈ L3, T0 ⊆ P
    · obtain ⟨T0, hT0L3, hT0P⟩ := hexP
      have hT0_val : (T0 ∩ P).card * ((T0 ∩ P).card - 1) / 2 = 3 := by
        rw [inter_eq_left.mpr hT0P, h3_L3 T0 hT0L3]
      have hrest0 : ∀ t ∈ L3, t ≠ T0 → (t ∩ P).card ≤ 1 := by
        intro t htL3 hne
        by_contra hge2; push Not at hge2
        have h1 : 1 ≤ (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
          have hle3 : (t ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := t) (s₂ := P))).trans (le_of_eq (h3_L3 t htL3))
          have hfin : ∀ p : Fin 4, 2 ≤ p.1 → 1 ≤ p.1 * (p.1 - 1) / 2 := by decide
          exact hfin ⟨(t ∩ P).card, by omega⟩ hge2
        have hsub : ({T0, t} : Finset (Finset (Fin 13))) ⊆ L3 := insert_subset hT0L3 (singleton_subset_iff.mpr htL3)
        have hsum := sum_le_sum_of_subset (f := fun s => (s ∩ P).card * ((s ∩ P).card - 1) / 2) hsub
        rw [sum_pair hne.symm, hT0_val] at hsum; omega
      calc ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1)
          ≤ ∑ t ∈ L3.filter (fun t => v ∈ t), (if t = T0 then 2 else 0) := sum_le_sum fun t ht => by
            split_ifs with hEq
            · subst hEq; rw [inter_eq_left.mpr hT0P, h3_L3 t hT0L3]
            · have := hrest0 t (mem_filter.mp ht).1 hEq; omega
        _ ≤ 2 := by
            by_cases hvT0 : T0 ∈ L3.filter fun t => v ∈ t
            · rw [sum_ite_eq' _ T0, if_pos hvT0]
            · rw [sum_ite_eq' _ T0, if_neg hvT0]; omega
    · push Not at hexP
      calc ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1)
          ≤ ∑ _t ∈ L3.filter (fun t => v ∈ t), 1 := sum_le_sum fun t ht => by
            have hle3 : (t ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := t) (s₂ := P))).trans (le_of_eq (h3_L3 t (mem_filter.mp ht).1))
            have hlt3 : (t ∩ P).card ≠ 3 := fun heq3 =>
              hexP t (mem_filter.mp ht).1 ((eq_of_subset_of_card_le inter_subset_left
                (by rw [h3_L3 t (mem_filter.mp ht).1, heq3])) ▸ inter_subset_right)
            omega
        _ = d3 v := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ 2 := (mem_filter.mp hvP).2
  -- Color properties
  have hv_colors_card : ∀ v : Fin 13, (univ.filter fun c : Fin 7 => v ∈ S c).card = d3 v := by
    intro v
    refine card_bij (fun c hc => ((hS c v).mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
    · intro c hc
      have hsp := ((hS c v).mp (mem_filter.mp hc).2).choose_spec
      exact mem_filter.mpr ⟨((hS c v).mp (mem_filter.mp hc).2).choose.2, hsp.2⟩
    · intro c1 hc1 c2 hc2 heq
      have hsp1 := ((hS c1 v).mp (mem_filter.mp hc1).2).choose_spec
      have hsp2 := ((hS c2 v).mp (mem_filter.mp hc2).2).choose_spec
      exact hsp1.1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hsp2.1)
    · intro b hb
      obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
      let c := c3 ⟨b, hbL3⟩
      have hvc : v ∈ S c := (hS c v).mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
      refine ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩, ?_⟩
      have hsp := ((hS c v).mp hvc).choose_spec
      by_contra hne
      exact hc3 _ _ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hsp.2, hvb⟩⟩ hsp.1
  have hcol_card3 : ∀ c : Fin 7, (S c).card = 3 → ∃ A : ↑L3, c3 A = c ∧ S c = A.1 := by
    intro c hSc
    let Cs := L3.attach.filter fun A => c3 A = c
    have hEq : S c = Cs.biUnion (fun A => A.1) := by
      ext v; simp only [hS c v, mem_biUnion, Cs, mem_filter, mem_attach, true_and]
    have hcc : (S c).card = 3 * Cs.card := by
      rw [hEq, card_biUnion]
      · rw [sum_congr rfl (fun A _ => h3_L3 A.1 A.2), sum_const, smul_eq_mul, mul_comm]
      · intro A hA B hB hAB
        refine disjoint_left.mpr fun v hvA hvB =>
          hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    obtain ⟨A, hAeq⟩ := card_eq_one.mp (by omega : Cs.card = 1)
    have hAmem : A ∈ Cs := by rw [hAeq]; exact mem_singleton_self A
    refine ⟨A, (mem_filter.mp hAmem).2, ?_⟩
    rw [hEq, hAeq, singleton_biUnion]
  have hcol_card6 : ∀ c : Fin 7, (S c).card = 6 →
      ∃ A B : ↑L3, A ≠ B ∧ c3 A = c ∧ c3 B = c ∧ Disjoint A.1 B.1 ∧ S c = A.1 ∪ B.1 := by
    intro c hSc
    let Cs := L3.attach.filter fun A => c3 A = c
    have hEq : S c = Cs.biUnion (fun A => A.1) := by
      ext v; simp only [hS c v, mem_biUnion, Cs, mem_filter, mem_attach, true_and]
    have hcc : (S c).card = 3 * Cs.card := by
      rw [hEq, card_biUnion]
      · rw [sum_congr rfl (fun A _ => h3_L3 A.1 A.2), sum_const, smul_eq_mul, mul_comm]
      · intro A hA B hB hAB
        refine disjoint_left.mpr fun v hvA hvB =>
          hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    obtain ⟨A, B, hAB, hCsEq⟩ := card_eq_two.mp (by omega : Cs.card = 2)
    have hAm : A ∈ Cs := by rw [hCsEq]; exact mem_insert_self _ _
    have hBm : B ∈ Cs := by rw [hCsEq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hAc : c3 A = c := (mem_filter.mp hAm).2
    have hBc : c3 B = c := (mem_filter.mp hBm).2
    have hdisj : Disjoint A.1 B.1 := disjoint_left.mpr fun v hvA hvB =>
      hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ (hAc.trans hBc.symm)
    refine ⟨A, B, hAB, hAc, hBc, hdisj, ?_⟩
    rw [hEq, hCsEq, biUnion_insert, singleton_biUnion]
  -- Universal Q-color pair-counting lemmas!
  let colPairs (c : Fin 7) (A : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
    (L3.attach.filter fun T => c3 T = c).biUnion fun T => (T.1 ∩ A).powersetCard 2
  have hcolPairs_sub : ∀ c A, colPairs c A ⊆ A.powersetCard 2 := fun c A =>
    biUnion_subset.mpr fun T _ => powersetCard_mono inter_subset_right
  have hcolPairs_disj : ∀ A c1 c2, c1 ≠ c2 → Disjoint (colPairs c1 A) (colPairs c2 A) := by
    intro A c1 c2 hne
    refine disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨T1, hT1, hp1'⟩ := mem_biUnion.mp hp1
    obtain ⟨T2, hT2, hp2'⟩ := mem_biUnion.mp hp2
    have hTne : T1.1 ≠ T2.1 := fun h => hne ((mem_filter.mp hT1).2.symm.trans ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp hT2).2))
    obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1'
    obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2'
    have hsub : p ⊆ T1.1 ∩ T2.1 := subset_inter (hp1s.trans inter_subset_left) (hp2s.trans inter_subset_left)
    have h2 := card_le_card hsub; rw [hp1c] at h2
    have h1 := hlin T1.1 (mem_filter.mp T1.2).1 T2.1 (mem_filter.mp T2.2).1 hTne; omega
  have hcolPairs_lb : ∀ (c : Fin 7) (A : Finset (Fin 13)), A ⊆ S c →
      (A.card = 3 → 1 ≤ (colPairs c A).card) ∧
      (A.card = 4 → (S c).card = 6 ∧ 2 ≤ (colPairs c A).card) ∧
      (A.card = 5 → (S c).card = 6 ∧ 4 ≤ (colPairs c A).card) := by
    intro c A hAS
    have hSc_or : (S c).card = 6 ∨ (S c).card = 3 := by rw [hScard c]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    refine ⟨?_, ?_, ?_⟩
    · intro hA3
      rcases hSc_or with h6 | h3
      · obtain ⟨X, Y, hXY, hXc, hYc, hdisj, hEq⟩ := hcol_card6 c h6
        have hsum : (X.1 ∩ A).card + (Y.1 ∩ A).card = 3 := by
          have h := card_union_of_disjoint (hdisj.mono (inter_subset_left (s₂ := A)) (inter_subset_left (s₂ := A)))
          rw [← union_inter_distrib_right, ← hEq, inter_eq_right.mpr hAS, hA3] at h; exact h.symm
        by_cases hX2 : 2 ≤ (X.1 ∩ A).card
        · obtain ⟨p, hp⟩ := exists_subset_card_eq hX2
          exact card_pos.mpr ⟨p, mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hXc⟩, mem_powersetCard.mpr hp⟩⟩
        · have hY2 : 2 ≤ (Y.1 ∩ A).card := by omega
          obtain ⟨p, hp⟩ := exists_subset_card_eq hY2
          exact card_pos.mpr ⟨p, mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, hYc⟩, mem_powersetCard.mpr hp⟩⟩
      · obtain ⟨X, hXc, hEq⟩ := hcol_card3 c h3
        have hXA : X.1 ∩ A = A := inter_eq_right.mpr (hEq ▸ hAS)
        obtain ⟨p, hp⟩ := exists_subset_card_eq (by rw [hXA, hA3]; omega : 2 ≤ (X.1 ∩ A).card)
        exact card_pos.mpr ⟨p, mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hXc⟩, mem_powersetCard.mpr hp⟩⟩
    · intro hA4
      have h6 : (S c).card = 6 := hSc_or.resolve_right fun h3 => by have := card_le_card hAS; omega
      obtain ⟨X, Y, hXY, hXc, hYc, hdisj, hEq⟩ := hcol_card6 c h6
      have hsum : (X.1 ∩ A).card + (Y.1 ∩ A).card = 4 := by
        have h := card_union_of_disjoint (hdisj.mono (inter_subset_left (s₂ := A)) (inter_subset_left (s₂ := A)))
        rw [← union_inter_distrib_right, ← hEq, inter_eq_right.mpr hAS, hA4] at h; exact h.symm
      have hXle3 : (X.1 ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 X.1 X.2))
      have hYle3 : (Y.1 ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 Y.1 Y.2))
      have hsub : (X.1 ∩ A).powersetCard 2 ∪ (Y.1 ∩ A).powersetCard 2 ⊆ colPairs c A :=
        union_subset
          (subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A).powersetCard 2) (mem_filter.mpr ⟨mem_attach _ _, hXc⟩))
          (subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A).powersetCard 2) (mem_filter.mpr ⟨mem_attach _ _, hYc⟩))
      have hpd : Disjoint ((X.1 ∩ A).powersetCard 2) ((Y.1 ∩ A).powersetCard 2) :=
        disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp h1; obtain ⟨h2s, _⟩ := mem_powersetCard.mp h2
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < p.card)
          exact disjoint_left.mp hdisj (mem_inter.mp (h1s hv)).1 (mem_inter.mp (h2s hv)).1
      have hcc := card_le_card hsub
      rw [card_union_of_disjoint hpd, card_powersetCard, card_powersetCard] at hcc
      have hfin : ∀ a b : Fin 4, a.1 + b.1 = 4 → 2 ≤ Nat.choose a.1 2 + Nat.choose b.1 2 := by decide
      exact ⟨h6, (hfin ⟨(X.1 ∩ A).card, by omega⟩ ⟨(Y.1 ∩ A).card, by omega⟩ hsum).trans hcc⟩
    · intro hA5
      have h6 : (S c).card = 6 := hSc_or.resolve_right fun h3 => by have := card_le_card hAS; omega
      obtain ⟨X, Y, hXY, hXc, hYc, hdisj, hEq⟩ := hcol_card6 c h6
      have hsum : (X.1 ∩ A).card + (Y.1 ∩ A).card = 5 := by
        have h := card_union_of_disjoint (hdisj.mono (inter_subset_left (s₂ := A)) (inter_subset_left (s₂ := A)))
        rw [← union_inter_distrib_right, ← hEq, inter_eq_right.mpr hAS, hA5] at h; exact h.symm
      have hXle3 : (X.1 ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 X.1 X.2))
      have hYle3 : (Y.1 ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 Y.1 Y.2))
      have hsub : (X.1 ∩ A).powersetCard 2 ∪ (Y.1 ∩ A).powersetCard 2 ⊆ colPairs c A :=
        union_subset
          (subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A).powersetCard 2) (mem_filter.mpr ⟨mem_attach _ _, hXc⟩))
          (subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A).powersetCard 2) (mem_filter.mpr ⟨mem_attach _ _, hYc⟩))
      have hpd : Disjoint ((X.1 ∩ A).powersetCard 2) ((Y.1 ∩ A).powersetCard 2) :=
        disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp h1; obtain ⟨h2s, _⟩ := mem_powersetCard.mp h2
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < p.card)
          exact disjoint_left.mp hdisj (mem_inter.mp (h1s hv)).1 (mem_inter.mp (h2s hv)).1
      have hcc := card_le_card hsub
      rw [card_union_of_disjoint hpd, card_powersetCard, card_powersetCard] at hcc
      have hfin : ∀ a b : Fin 4, a.1 + b.1 = 5 → 4 ≤ Nat.choose a.1 2 + Nat.choose b.1 2 := by decide
      exact ⟨h6, (hfin ⟨(X.1 ∩ A).card, by omega⟩ ⟨(Y.1 ∩ A).card, by omega⟩ hsum).trans hcc⟩
  have hno_4col_3 : ∀ A : Finset (Fin 13), A.card = 3 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3 := by
    intro A hA3
    let C := univ.filter fun c : Fin 7 => A ⊆ S c
    have h1 : C.card ≤ (C.biUnion fun c => colPairs c A).card := by
      rw [card_biUnion (fun c1 _ c2 _ h => hcolPairs_disj A c1 c2 h)]
      calc C.card = ∑ _c ∈ C, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ C, (colPairs c A).card := sum_le_sum fun c hc => (hcolPairs_lb c A (mem_filter.mp hc).2).1 hA3
    have h2 : (C.biUnion fun c => colPairs c A).card ≤ 3 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hcolPairs_sub c A)).trans (by rw [card_powersetCard, hA3]; decide)
    dsimp only [C] at h1 h2; omega
  have hno_4col_4 : ∀ A : Finset (Fin 13), A.card = 4 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3 := by
    intro A hA4
    let C := univ.filter fun c : Fin 7 => A ⊆ S c
    have h1 : 2 * C.card ≤ (C.biUnion fun c => colPairs c A).card := by
      rw [card_biUnion (fun c1 _ c2 _ h => hcolPairs_disj A c1 c2 h)]
      calc 2 * C.card = ∑ _c ∈ C, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ C, (colPairs c A).card := sum_le_sum fun c hc => ((hcolPairs_lb c A (mem_filter.mp hc).2).2.1 hA4).2
    have h2 : (C.biUnion fun c => colPairs c A).card ≤ 6 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hcolPairs_sub c A)).trans (by rw [card_powersetCard, hA4]; decide)
    dsimp only [C] at h1 h2; omega
  have hno_3col_5 : ∀ A : Finset (Fin 13), A.card = 5 → (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 2 := by
    intro A hA5
    let C := univ.filter fun c : Fin 7 => A ⊆ S c
    have h1 : 4 * C.card ≤ (C.biUnion fun c => colPairs c A).card := by
      rw [card_biUnion (fun c1 _ c2 _ h => hcolPairs_disj A c1 c2 h)]
      calc 4 * C.card = ∑ _c ∈ C, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ C, (colPairs c A).card := sum_le_sum fun c hc => ((hcolPairs_lb c A (mem_filter.mp hc).2).2.2 hA5).2
    have h2 : (C.biUnion fun c => colPairs c A).card ≤ 10 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hcolPairs_sub c A)).trans (by rw [card_powersetCard, hA5]; decide)
    dsimp only [C] at h1 h2; omega
  have hno_2col_6 : (univ.filter fun c : Fin 7 => Q ⊆ S c).card ≤ 1 := by
    let C := univ.filter fun c : Fin 7 => Q ⊆ S c
    have h2C : 2 * C.card ≤ (L3.filter fun t => t ⊆ Q).card := by
      have hEq : (C.biUnion fun c => (L3.attach.filter fun T => c3 T = c).image Subtype.val) ⊆ L3.filter fun t => t ⊆ Q := by
        intro t ht
        obtain ⟨c, hcC, ht'⟩ := mem_biUnion.mp ht
        obtain ⟨T, hT, rfl⟩ := mem_image.mp ht'
        have hSc : (S c).card = 6 := by
          have hle := card_le_card (mem_filter.mp hcC).2
          rw [hQ6] at hle; rw [hScard c] at hle ⊢; split_ifs at hle ⊢ <;> omega
        have hScQ : S c = Q := (eq_of_subset_of_card_le (mem_filter.mp hcC).2 (by rw [hQ6, hSc])).symm
        exact mem_filter.mpr ⟨T.2, fun v hv => hScQ ▸ (hS c v).mpr ⟨T, (mem_filter.mp hT).2, hv⟩⟩
      have hdisj : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 →
          Disjoint ((L3.attach.filter fun T => c3 T = c1).image Subtype.val)
            ((L3.attach.filter fun T => c3 T = c2).image Subtype.val) := fun c1 _ c2 _ hne =>
        disjoint_left.mpr fun t h1 h2 => by
          obtain ⟨T1, hT1, rfl⟩ := mem_image.mp h1; obtain ⟨T2, hT2, hEq'⟩ := mem_image.mp h2
          exact hne ((mem_filter.mp hT1).2.symm.trans ((congrArg c3 (Subtype.ext hEq'.symm)).trans (mem_filter.mp hT2).2))
      have hcard_c : ∀ c ∈ C, ((L3.attach.filter fun T => c3 T = c).image Subtype.val).card = 2 := by
        intro c hcC
        have hSc : (S c).card = 6 := by
          have hle := card_le_card (mem_filter.mp hcC).2
          rw [hQ6] at hle; rw [hScard c] at hle ⊢; split_ifs at hle ⊢ <;> omega
        obtain ⟨X, Y, hXY, hXc, hYc, _, hSEq⟩ := hcol_card6 c hSc
        rw [card_image_of_injective _ Subtype.val_injective]
        have hfeq : L3.attach.filter (fun T => c3 T = c) = {X, Y} := by
          ext T; simp only [mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
          constructor
          · intro hTc
            obtain ⟨v, hv⟩ := card_pos.mp (by rw [h3_L3 T.1 T.2]; omega : 0 < T.1.card)
            have hvS : v ∈ X.1 ∪ Y.1 := hSEq ▸ (hS c v).mpr ⟨T, hTc, hv⟩
            rcases mem_union.mp hvS with hvX | hvY
            · by_contra hne; push Not at hne
              exact hc3 T X hne.1 ⟨v, mem_inter.mpr ⟨hv, hvX⟩⟩ (hTc.trans hXc.symm)
            · by_contra hne; push Not at hne
              exact hc3 T Y hne.2 ⟨v, mem_inter.mpr ⟨hv, hvY⟩⟩ (hTc.trans hYc.symm)
          · rintro (rfl | rfl) <;> assumption
        rw [hfeq, card_pair hXY]
      calc 2 * C.card = ∑ _c ∈ C, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ C, ((L3.attach.filter fun T => c3 T = c).image Subtype.val).card := (sum_congr rfl hcard_c).symm
        _ = (C.biUnion fun c => (L3.attach.filter fun T => c3 T = c).image Subtype.val).card := (card_biUnion hdisj).symm
        _ ≤ (L3.filter fun t => t ⊆ Q).card := card_le_card hEq
    dsimp only [C] at h2C; omega
  -- If 3 colors C3 cover a 4-set A, then C3 covers ALL 6 pairs of A, each color contributes exactly 2 pairs, and any triple outside C3 hits A in <= 1!
  have h3col_4_all_pairs : ∀ (A : Finset (Fin 13)), A.card = 4 →
      (univ.filter fun c : Fin 7 => A ⊆ S c).card = 3 →
      (∀ p ∈ A.powersetCard 2, ∃ c ∈ univ.filter (fun c : Fin 7 => A ⊆ S c), p ∈ colPairs c A) ∧
      (∀ c ∈ univ.filter (fun c : Fin 7 => A ⊆ S c), (colPairs c A).card = 2) ∧
      (∀ T : ↑L3, c3 T ∉ univ.filter (fun c : Fin 7 => A ⊆ S c) → (T.1 ∩ A).card ≤ 1) := by
    intro A hA4 hC3
    let C := univ.filter fun c : Fin 7 => A ⊆ S c
    have hsub : C.biUnion (fun c => colPairs c A) ⊆ A.powersetCard 2 :=
      biUnion_subset.mpr fun c _ => hcolPairs_sub c A
    have hdisj : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → Disjoint (colPairs c1 A) (colPairs c2 A) :=
      fun c1 _ c2 _ h => hcolPairs_disj A c1 c2 h
    have hlb : ∀ c ∈ C, 2 ≤ (colPairs c A).card := fun c hc => ((hcolPairs_lb c A (mem_filter.mp hc).2).2.1 hA4).2
    have hsum_ge6 : 6 ≤ (C.biUnion fun c => colPairs c A).card := by
      rw [card_biUnion hdisj]
      calc 6 = ∑ _c ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC3]
        _ ≤ ∑ c ∈ C, (colPairs c A).card := sum_le_sum hlb
    have hpc6 : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, hA4]; decide
    have hbi_eq : C.biUnion (fun c => colPairs c A) = A.powersetCard 2 :=
      eq_of_subset_of_card_le hsub (by omega)
    have hall : ∀ p ∈ A.powersetCard 2, ∃ c ∈ C, p ∈ colPairs c A := fun p hp =>
      mem_biUnion.mp (hbi_eq ▸ hp)
    have heq2 : ∀ c ∈ C, (colPairs c A).card = 2 := by
      intro c hc; by_contra hne
      have hgt : 2 < (colPairs c A).card := by have := hlb c hc; omega
      have hlt := sum_lt_sum hlb ⟨c, hc, hgt⟩
      rw [sum_const, smul_eq_mul, hC3, ← card_biUnion hdisj, hbi_eq, hpc6] at hlt; omega
    refine ⟨hall, heq2, fun T hTnot => ?_⟩
    by_contra hge2; push Not at hge2
    obtain ⟨p, hpsub, hp2⟩ := exists_subset_card_eq hge2
    have hpA : p ∈ A.powersetCard 2 := mem_powersetCard.mpr ⟨hpsub.trans inter_subset_right, hp2⟩
    obtain ⟨c, hcC, hpc⟩ := hall p hpA
    have hne_c : c3 T ≠ c := fun h => hTnot (h ▸ hcC)
    have hpT : p ∈ colPairs (c3 T) A := mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, mem_powersetCard.mpr ⟨hpsub, hp2⟩⟩
    exact disjoint_left.mp (hcolPairs_disj A (c3 T) c hne_c) hpT hpc
  -- Uniqueness of bad 4-subsets of Q: NO TWO distinct 4-subsets A1 != A2 of Q can BOTH be covered by 3 colors!
  have h4sub_unique : ∀ A1 A2 : Finset (Fin 13), A1 ⊆ Q → A2 ⊆ Q → A1.card = 4 → A2.card = 4 → A1 ≠ A2 →
      ¬ ((univ.filter fun c : Fin 7 => A1 ⊆ S c).card = 3 ∧ (univ.filter fun c : Fin 7 => A2 ⊆ S c).card = 3) := by
    intro A1 A2 hA1Q hA2Q hA1c hA2c hne ⟨hC1, hC2⟩
    let C1 := univ.filter fun c : Fin 7 => A1 ⊆ S c
    let C2 := univ.filter fun c : Fin 7 => A2 ⊆ S c
    obtain ⟨hall1, heq1, _⟩ := h3col_4_all_pairs A1 hA1c hC1
    obtain ⟨hall2, heq2, _⟩ := h3col_4_all_pairs A2 hA2c hC2
    have hC1_lt5 : ∀ c ∈ C1, c.1 < 5 := fun c hc => by
      have h6 := ((hcolPairs_lb c A1 (mem_filter.mp hc).2).2.1 hA1c).1
      rw [hScard c] at h6; by_contra hge; rw [if_neg hge] at h6; omega
    have hC2_lt5 : ∀ c ∈ C2, c.1 < 5 := fun c hc => by
      have h6 := ((hcolPairs_lb c A2 (mem_filter.mp hc).2).2.1 hA2c).1
      rw [hScard c] at h6; by_contra hge; rw [if_neg hge] at h6; omega
    have hu_le6 : (A1 ∪ A2).card ≤ 6 := (card_le_card (union_subset hA1Q hA2Q)).trans (le_of_eq hQ6)
    have hinter_ge2 : 2 ≤ (A1 ∩ A2).card := by
      have := card_union_add_card_inter A1 A2; omega
    have hinter_le3 : (A1 ∩ A2).card ≤ 3 := by
      by_contra hge4
      have h1 : A1 ∩ A2 = A1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : A1 ∩ A2 = A2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    have hpair_common : ∀ p ∈ (A1 ∩ A2).powersetCard 2, ∃ c ∈ C1 ∩ C2, p ∈ colPairs c A1 ∧ p ∈ colPairs c A2 := by
      intro p hp
      obtain ⟨hps, hp2⟩ := mem_powersetCard.mp hp
      obtain ⟨c1, hc1, hp1⟩ := hall1 p (mem_powersetCard.mpr ⟨hps.trans inter_subset_left, hp2⟩)
      obtain ⟨c2, hc2, hp2'⟩ := hall2 p (mem_powersetCard.mpr ⟨hps.trans inter_subset_right, hp2⟩)
      obtain ⟨T1, hT1, hpT1⟩ := mem_biUnion.mp hp1
      obtain ⟨T2, hT2, hpT2⟩ := mem_biUnion.mp hp2'
      have hT_eq : T1 = T2 := by
        by_contra hTne
        have hsub : p ⊆ T1.1 ∩ T2.1 := subset_inter
          ((mem_powersetCard.mp hpT1).1.trans inter_subset_left)
          ((mem_powersetCard.mp hpT2).1.trans inter_subset_left)
        have h2 := card_le_card hsub; rw [hp2] at h2
        have h1 := hlin T1.1 (mem_filter.mp T1.2).1 T2.1 (mem_filter.mp T2.2).1 (fun h => hTne (Subtype.ext h)); omega
      have hc_eq : c1 = c2 := (mem_filter.mp hT1).2.symm.trans ((congrArg c3 hT_eq).trans (mem_filter.mp hT2).2)
      exact ⟨c1, mem_inter.mpr ⟨hc1, hc_eq ▸ hc2⟩, hp1, hc_eq ▸ hp2'⟩
    by_cases h3 : (A1 ∩ A2).card = 3
    · -- All 3 pairs of A1 ∩ A2 lie in distinct colors of C1 ∩ C2 => C1 = C2 covers A1 ∪ A2 (size 5), contradicting hno_3col_5!
      have hno2_same : ∀ c ∈ C1, ((A1 ∩ A2).powersetCard 2 ∩ colPairs c A1).card ≤ 1 := by
        intro c hc
        by_contra hge2; push Not at hge2
        obtain ⟨p1, hp1, p2, hp2, hpne⟩ := one_lt_card.mp (by omega : 1 < ((A1 ∩ A2).powersetCard 2 ∩ colPairs c A1).card)
        obtain ⟨hp1I, hp1C⟩ := mem_inter.mp hp1; obtain ⟨hp2I, hp2C⟩ := mem_inter.mp hp2
        obtain ⟨T1, hT1, hpT1⟩ := mem_biUnion.mp hp1C
        obtain ⟨T2, hT2, hpT2⟩ := mem_biUnion.mp hp2C
        have hT12 : T1 = T2 := by
          -- p1, p2 are two distinct 2-subsets of the 3-set A1 ∩ A2, so p1 ∩ p2 is nonempty!
          have hinter_ne : (p1 ∩ p2).Nonempty := card_pos.mp (by
            have hu := card_union_add_card_inter p1 p2
            have hle3 : (p1 ∪ p2).card ≤ 3 := (card_le_card (union_subset (mem_powersetCard.mp hp1I).1 (mem_powersetCard.mp hp2I).1)).trans (le_of_eq h3)
            rw [(mem_powersetCard.mp hp1I).2, (mem_powersetCard.mp hp2I).2] at hu; omega)
          obtain ⟨v, hv⟩ := hinter_ne
          by_contra hTne
          exact hc3 T1 T2 hTne ⟨v, mem_inter.mpr ⟨(mem_inter.mp ((mem_powersetCard.mp hpT1).1 (mem_inter.mp hv).1)).1,
            (mem_inter.mp ((mem_powersetCard.mp hpT2).1 (mem_inter.mp hv).2)).1⟩⟩
            ((mem_filter.mp hT1).2.trans (mem_filter.mp hT2).2.symm)
        -- Then T1 contains p1 ∪ p2 = A1 ∩ A2 (size 3), so (T1 ∩ A1).card = 3 => colPairs c A1 has >= 3 pairs, contradicting heq1!
        have hp12_ge3 : 3 ≤ (p1 ∪ p2).card := by
          by_contra hle2
          have h1 : p1 = p1 ∪ p2 := eq_of_subset_of_card_le subset_union_left (by rw [(mem_powersetCard.mp hp1I).2]; omega)
          have h2 : p2 = p1 ∪ p2 := eq_of_subset_of_card_le subset_union_right (by rw [(mem_powersetCard.mp hp2I).2]; omega)
          exact hpne (h1.trans h2.symm)
        have hT1A1 : 3 ≤ (T1.1 ∩ A1).card := hp12_ge3.trans (card_le_card (union_subset
          (mem_powersetCard.mp hpT1).1 (hT12 ▸ (mem_powersetCard.mp hpT2).1)))
        have h3p : 3 ≤ (colPairs c A1).card := by
          have hsub : (T1.1 ∩ A1).powersetCard 2 ⊆ colPairs c A1 :=
            subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A1).powersetCard 2) hT1
          have hle := card_le_card hsub
          rw [card_powersetCard] at hle
          have h3eq : (T1.1 ∩ A1).card = 3 := le_antisymm ((card_le_card inter_subset_left).trans (le_of_eq (h3_L3 T1.1 T1.2))) hT1A1
          rw [h3eq] at hle; exact hle
        have := heq1 c hc; omega
      have h3le : 3 ≤ (C1 ∩ C2).card := by
        have hpc3 : ((A1 ∩ A2).powersetCard 2).card = 3 := by rw [card_powersetCard, h3]; decide
        have hcovP : (A1 ∩ A2).powersetCard 2 ⊆ (C1 ∩ C2).biUnion (fun c => (A1 ∩ A2).powersetCard 2 ∩ colPairs c A1) := by
          intro p hp; obtain ⟨c, hc, hp1, _⟩ := hpair_common p hp
          exact mem_biUnion.mpr ⟨c, hc, mem_inter.mpr ⟨hp, hp1⟩⟩
        have h1 := card_le_card hcovP
        rw [hpc3] at h1
        have h2 : ((C1 ∩ C2).biUnion fun c => (A1 ∩ A2).powersetCard 2 ∩ colPairs c A1).card ≤ (C1 ∩ C2).card :=
          card_biUnion_le.trans (by
            calc ∑ c ∈ C1 ∩ C2, ((A1 ∩ A2).powersetCard 2 ∩ colPairs c A1).card
                ≤ ∑ _c ∈ C1 ∩ C2, 1 := sum_le_sum fun c hc => hno2_same c (mem_inter.mp hc).1
              _ = (C1 ∩ C2).card := by rw [sum_const, smul_eq_mul, mul_one])
        omega
      have hu5 : (A1 ∪ A2).card = 5 := by have := card_union_add_card_inter A1 A2; omega
      have hsub5 : C1 ∩ C2 ⊆ univ.filter fun c : Fin 7 => A1 ∪ A2 ⊆ S c := fun c hc =>
        mem_filter.mpr ⟨mem_univ _, union_subset (mem_filter.mp (mem_inter.mp hc).1).2 (mem_filter.mp (mem_inter.mp hc).2).2⟩
      have := hno_3col_5 (A1 ∪ A2) hu5
      have := card_le_card hsub5; omega
    · -- (A1 ∩ A2).card = 2 => A1 ∪ A2 = Q!
      have h2 : (A1 ∩ A2).card = 2 := by omega
      have huQ : A1 ∪ A2 = Q := eq_of_subset_of_card_le (union_subset hA1Q hA2Q) (by
        have := card_union_add_card_inter A1 A2; omega)
      have hC_inter_le1 : (C1 ∩ C2).card ≤ 1 := by
        have hsub : C1 ∩ C2 ⊆ univ.filter fun c : Fin 7 => Q ⊆ S c := fun c hc =>
          mem_filter.mpr ⟨mem_univ _, huQ ▸ union_subset (mem_filter.mp (mem_inter.mp hc).1).2 (mem_filter.mp (mem_inter.mp hc).2).2⟩
        exact (card_le_card hsub).trans hno_2col_6
      -- Also C1 ∪ C2 ⊆ {c : Fin 7 | c.1 < 5} (size 5) => 3 + 3 - |C1 ∩ C2| <= 5 => |C1 ∩ C2| >= 1, so = 1!
      have hC_union_le5 : (C1 ∪ C2).card ≤ 5 := by
        have hsub : C1 ∪ C2 ⊆ univ.filter fun c : Fin 7 => c.1 < 5 := fun c hc =>
          mem_filter.mpr ⟨mem_univ _, by rcases mem_union.mp hc with h1 | h2; exact hC1_lt5 c h1; exact hC2_lt5 c h2⟩
        exact (card_le_card hsub).trans (by decide)
      have hC_inter_eq1 : (C1 ∩ C2).card = 1 := by
        have h1 : C1.card = 3 := hC1
        have h2 : C2.card = 3 := hC2
        have := card_union_add_card_inter C1 C2; omega
      obtain ⟨c0, hc0, hp1, _⟩ := hpair_common (A1 ∩ A2) (mem_powersetCard.mpr ⟨Subset.rfl, h2⟩)
      obtain ⟨T0, hT0, hpT0⟩ := mem_biUnion.mp hp1
      have hT0c : c3 T0 = c0 := (mem_filter.mp hT0).2
      have hQ_sub_Sc0 : Q ⊆ S c0 := huQ ▸ union_subset (mem_filter.mp (mem_inter.mp hc0).1).2 (mem_filter.mp (mem_inter.mp hc0).2).2
      have hSc0_eq_Q : S c0 = Q := (eq_of_subset_of_card_le hQ_sub_Sc0 (by
        have h6 := ((hcolPairs_lb c0 A1 (mem_filter.mp (mem_inter.mp hc0).1).2).2.1 hA1c).1; omega)).symm
      have hT0Q : T0.1 ⊆ Q := fun v hv => hSc0_eq_Q ▸ (hS c0 v).mpr ⟨T0, hT0c, hv⟩
      have hI_sub_T0 : A1 ∩ A2 ⊆ T0.1 := (mem_powersetCard.mp hpT0).1.trans inter_subset_left
      have hdiff_pos : 0 < (T0.1 \ (A1 ∩ A2)).card := by
        have hsd := card_sdiff_add_card_inter T0.1 (A1 ∩ A2)
        rw [inter_eq_right.mpr hI_sub_T0, h3_L3 T0.1 T0.2, h2] at hsd; omega
      obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
      obtain ⟨hzT0, hzNotI⟩ := mem_sdiff.mp hz
      have hzQ : z ∈ A1 ∪ A2 := huQ.symm ▸ hT0Q hzT0
      rcases mem_union.mp hzQ with hzA1 | hzA2
      · have h3A1 : 3 ≤ (T0.1 ∩ A1).card := by
          have hsub : insert z (A1 ∩ A2) ⊆ T0.1 ∩ A1 :=
            insert_subset (mem_inter.mpr ⟨hzT0, hzA1⟩) (subset_inter hI_sub_T0 inter_subset_left)
          have hle := card_le_card hsub; rwa [card_insert_of_notMem hzNotI, h2] at hle
        have h3p : 3 ≤ (colPairs c0 A1).card := by
          have hsub : (T0.1 ∩ A1).powersetCard 2 ⊆ colPairs c0 A1 :=
            subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A1).powersetCard 2) hT0
          have hle := card_le_card hsub
          rw [card_powersetCard] at hle
          have h3eq : (T0.1 ∩ A1).card = 3 := le_antisymm ((card_le_card inter_subset_left).trans (le_of_eq (h3_L3 T0.1 T0.2))) h3A1
          rw [h3eq] at hle; exact hle
        have := heq1 c0 (mem_inter.mp hc0).1; omega
      · have h3A2 : 3 ≤ (T0.1 ∩ A2).card := by
          have hsub : insert z (A1 ∩ A2) ⊆ T0.1 ∩ A2 :=
            insert_subset (mem_inter.mpr ⟨hzT0, hzA2⟩) (subset_inter hI_sub_T0 inter_subset_right)
          have hle := card_le_card hsub; rwa [card_insert_of_notMem hzNotI, h2] at hle
        have h3p : 3 ≤ (colPairs c0 A2).card := by
          have hsub : (T0.1 ∩ A2).powersetCard 2 ⊆ colPairs c0 A2 :=
            subset_biUnion_of_mem (fun T : ↑L3 => (T.1 ∩ A2).powersetCard 2) hT0
          have hle := card_le_card hsub
          rw [card_powersetCard] at hle
          have h3eq : (T0.1 ∩ A2).card = 3 := le_antisymm ((card_le_card inter_subset_left).trans (le_of_eq (h3_L3 T0.1 T0.2))) h3A2
          rw [h3eq] at hle; exact hle
        have := heq2 c0 (mem_inter.mp hc0).2; omega
  -- Helper: biUnion size for Q-subsets against any color set C ⊆ univ
  have hQ_biUnion_card : ∀ (C : Finset (Fin 7)) (A : Finset (Fin 13)), A ⊆ Q →
      (A.biUnion fun q => C.filter fun c => q ∉ S c).card =
      C.card - (C.filter fun c => A ⊆ S c).card := by
    intro C A _
    have hEq : (A.biUnion fun q => C.filter fun c => q ∉ S c) = C \ (C.filter fun c => A ⊆ S c) := by
      ext c; simp only [mem_biUnion, mem_sdiff, mem_filter, subset_iff]
      constructor
      · rintro ⟨q, hqA, hcC, hqnot⟩; exact ⟨hcC, fun h => hqnot (h.2 hqA)⟩
      · rintro ⟨hcC, hnot⟩
        by_contra hnone; push Not at hnone
        exact hnot ⟨hcC, fun q hqA => hnone q hqA hcC⟩
    rw [hEq]
    have hsd := card_sdiff_add_card_inter C (C.filter fun c => A ⊆ S c)
    rw [inter_eq_right.mpr (filter_subset _ _)] at hsd; omega
  -- Shared C_6 closer for H4a, H4b Branch 1, Branch 2a, Branch 2b-i!
  exact ⟨rfl, rfl, rfl, rfl, rfl, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    fun A hA4 hC3 => (h3col_4_all_pairs A hA4 hC3).2.2,
    h4sub_unique, hQ_biUnion_card⟩

set_option maxHeartbeats 1600000 in
private lemma h4_close_via_C6 :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      ∀ (vout vin : Fin 13) (c5 : Fin 7) (N0 : Fin 7 → Finset (Finset (Fin 13))),
      vout ∈ P → vin ∈ P → (S c5).card = 3 → vin ∉ S c5 →
      (∀ v ∈ P, v ≠ vout → v ≠ vin → d3 v = 2) →
      (vin = vout → d3 vout = 0) →
      (vin ≠ vout → d3 vout = 1 ∧ d3 vin = 1) →
      N0 c5 = ∅ →
      (∀ c, N0 c ⊆ G2) →
      (∀ c, ∀ e1 ∈ N0 c, ∀ e2 ∈ N0 c, e1 ≠ e2 → Disjoint e1 e2) →
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) →
      (∀ c, ∀ e ∈ N0 c, ¬ (e ⊆ P.erase vout)) →
      (∀ v ∈ P.erase vout, ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card +
        (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e).card ≤ 2) →
      (∀ u ∈ S c5 ∩ P.erase vout, ∃ c : Fin 7, ∃ e ∈ N0 c, u ∈ e) →
      (vin ≠ vout → ∃ c : Fin 7, ∃ e ∈ N0 c, vin ∈ e) →
      (∀ (cyc : Fin 6 ≃ ↑(P.erase vout)),
        (∀ i : Fin 6, {(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} ∈ G2) →
        ∃ M5_ex : Finset (Finset (Fin 13)),
          M5_ex ⊆ G2 ∧
          (∀ e1 ∈ M5_ex, ∀ e2 ∈ M5_ex, e1 ≠ e2 → Disjoint e1 e2) ∧
          (∀ e ∈ M5_ex, Disjoint e (S c5)) ∧
          (∀ e ∈ M5_ex, ∀ i : Fin 6, e ≠ {(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1}) ∧
          (vin ≠ vout → ∃ e ∈ M5_ex, vin ∈ e ∧ ∀ c : Fin 7, e ∉ N0 c) ∧
          ((if vin = vout then 6 else 5) ≤ ((G2.filter fun e => vout ∈ e) ∩ (univ.biUnion N0 ∪ M5_ex)).card)) →
      False := by
  intro L M L3 d3 P Q G2 c3 S ctx vout vin c5 N0 hvoutP hvinP hSc5 hvin_not5 hP2_d3 hEq_d0 hNe_d1
    hN0_c5 hN0_G2 hN0_disj hN0_S hN0_notP' hforb_le2 hS5_cov hvin_N0 hM5_ex_fn
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  let P' := P.erase vout
  have hP'6 : P'.card = 6 := by rw [card_erase_of_mem hvoutP, hP7]
  let eP' : Fin 6 ≃ P' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP'6])).symm
  let adjP' : Fin 6 → Fin 6 → Prop := fun i j => i ≠ j ∧ {(eP' i).1, (eP' j).1} ∈ G2
  have hP'_sym : ∀ i j, adjP' i j → adjP' j i := fun i j ⟨hne, h1⟩ => ⟨hne.symm, by rwa [pair_comm]⟩
  have hP'_irr : ∀ i, ¬ adjP' i i := fun i ⟨h, _⟩ => h rfl
  have hP'_min3 : ∀ i : Fin 6, 3 ≤ (univ.filter fun j : Fin 6 => adjP' i j).card := by
    intro i
    let v := (eP' i).1
    have hvP : v ∈ P := mem_of_mem_erase (eP' i).2
    have hdisj : Disjoint (univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∈ G2)
        (univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∉ G2) :=
      disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hun : (univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∈ G2) ∪
        (univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∉ G2) = univ.erase i := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hne; by_cases h : {v, (eP' j).1} ∈ G2; exact Or.inl ⟨hne, h⟩; exact Or.inr ⟨hne, h⟩
    have hcu := card_union_of_disjoint hdisj
    rw [hun, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcu
    have hnon_le : (univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∉ G2).card ≤
        (P.filter fun w => w ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ w ∈ t).card := by
      refine card_le_card_of_injOn (fun j => (eP' j).1) ?_ ?_
      · intro j hj
        obtain ⟨_, hji, hng⟩ := mem_filter.mp hj
        have hvj : (eP' j).1 ≠ v := fun h => hji (eP'.injective (Subtype.ext h))
        have hex3 : ∃ t ∈ L3, v ∈ t ∧ (eP' j).1 ∈ t := by
          by_contra hno3
          exact hng ((hG2_iff v (eP' j).1 hvj.symm).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
        exact mem_filter.mpr ⟨mem_of_mem_erase (eP' j).2, hvj, hex3⟩
      · intro j1 _ j2 _ h; exact eP'.injective (Subtype.ext h)
    have heq_adj : (univ.filter fun j : Fin 6 => adjP' i j) = univ.filter fun j : Fin 6 => j ≠ i ∧ {v, (eP' j).1} ∈ G2 := by
      ext j; simp only [adjP', v, mem_filter, mem_univ, true_and, ne_comm]
    rw [heq_adj]; have := hnonP_le2 v hvP; omega
  obtain ⟨cyc0, hcyc0⟩ := dirac_ham_cycle_fin6 adjP' hP'_sym hP'_irr (by convert hP'_min3)
  let cyc : Fin 6 ≃ ↑P' := cyc0.trans eP'
  let cycNxt (i : Fin 6) : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
  let cycE (i : Fin 6) : Finset (Fin 13) := {(cyc i).1, (cyc (cycNxt i)).1}
  have hcycE_G2 : ∀ i : Fin 6, cycE i ∈ G2 := fun i => (hcyc0 i).2
  have hcycE_inj : Function.Injective cycE := by
    intro i j heq
    have hi_in : (cyc i).1 ∈ cycE j := heq ▸ mem_insert_self _ _
    have hn_in : (cyc (cycNxt i)).1 ∈ cycE j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cycE, mem_insert, mem_singleton] at hi_in hn_in
    have hinj : ∀ a b : Fin 6, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
    rcases hi_in with h1 | h1 <;> rcases hn_in with h2 | h2
    · exact hinj i j h1
    · exact hinj i j h1
    · have ha := congrArg Fin.val (hinj i (cycNxt j) h1)
      have hb := congrArg Fin.val (hinj (cycNxt i) j h2)
      dsimp [cycNxt] at ha hb; omega
    · exact absurd (hinj i (cycNxt i) (h1.trans h2.symm)) (by intro h; have := congrArg Fin.val h; dsimp [cycNxt] at this; omega)
  let forb (i : Fin 6) : Finset (Fin 7) :=
    ((univ.filter fun c : Fin 7 => (cyc i).1 ∈ S c).erase c5) ∪
    (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, (cyc i).1 ∈ e)
  have hforb_c : ∀ i : Fin 6, (forb i).card ≤ 2 := fun i =>
    (card_union_le _ _).trans (hforb_le2 (cyc i).1 (cyc i).2)
  have hforb_not5 : ∀ i : Fin 6, c5 ∉ forb i := fun i hc => by
    rcases mem_union.mp hc with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · obtain ⟨e, he, _⟩ := (mem_filter.mp h2).2; rw [hN0_c5] at he; exact notMem_empty _ he
  obtain ⟨col, hcol_mem, hcol_adj⟩ := list_color_even_cycle6 c5 forb hforb_c hforb_not5
  let cycEdges (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (univ.filter fun i : Fin 6 => col i = c).image cycE
  have hcycEdges_disj : ∀ c : Fin 7, ∀ e1 ∈ cycEdges c, ∀ e2 ∈ cycEdges c, e1 ≠ e2 → Disjoint e1 e2 := by
    intro c e1 he1 e2 he2 hne
    obtain ⟨i1, hi1, rfl⟩ := mem_image.mp he1; obtain ⟨i2, hi2, rfl⟩ := mem_image.mp he2
    have hc1 : col i1 = c := (mem_filter.mp hi1).2; have hc2 : col i2 = c := (mem_filter.mp hi2).2
    have hi12 : i1 ≠ i2 := fun h => hne (congrArg cycE h)
    have hnot_nxt1 : cycNxt i1 ≠ i2 := fun h => hcol_adj i1 (by dsimp only [cycNxt] at h; rw [hc1, h, hc2])
    have hnot_nxt2 : cycNxt i2 ≠ i1 := fun h => hcol_adj i2 (by dsimp only [cycNxt] at h; rw [hc2, h, hc1])
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [cycE, mem_insert, mem_singleton] at hx1 hx2
    have hinj : ∀ a b : Fin 6, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hi12 (hinj i1 i2 h)
    · exact hnot_nxt2 (hinj (cycNxt i2) i1 h.symm)
    · exact hnot_nxt1 (hinj (cycNxt i1) i2 h)
    · have ha := congrArg Fin.val (hinj (cycNxt i1) (cycNxt i2) h); dsimp [cycNxt] at ha
      exact hi12 (Fin.ext (by omega))
  have hN0_disj_cyc : ∀ c, ∀ e ∈ N0 c, ∀ f ∈ cycEdges c, Disjoint e f := by
    intro c e he f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    have hc : col i = c := (mem_filter.mp hi).2
    have hnotf := (mem_sdiff.mp (hcol_mem i)).2
    rw [hc] at hnotf
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [cycE, mem_insert, mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact hnotf (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he, hx1⟩)))
    · exact hnotf (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e, he, hx1⟩)))
  obtain ⟨M5_ex, hM5ex_G2, hM5ex_disj, hM5ex_S, hM5ex_notC6, hM5ex_vin, hM5ex_vout⟩ := hM5_ex_fn cyc hcycE_G2
  let V5 : Finset (Fin 13) := (P'.erase vin) \ (S c5 ∪ M5_ex.biUnion id)
  let G5 : Finset (Finset (Fin 13)) :=
    (G2 \ (univ.image cycE ∪ univ.biUnion N0)).filter fun e => e ⊆ V5
  let isMatch (K : Finset (Finset (Fin 13))) : Prop :=
    K ⊆ G5 ∧ ∀ e1 ∈ K, ∀ e2 ∈ K, e1 ≠ e2 → Disjoint e1 e2
  have : DecidablePred isMatch := fun K => by dsimp only [isMatch]; infer_instance
  let maxK : ℕ := Nat.findGreatest (fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k) 10
  have hmax_ex : ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = maxK :=
    Nat.findGreatest_spec (P := fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k)
      (Nat.zero_le 10) ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  obtain ⟨M5_rest, ⟨hM5r_sub, hM5r_disj⟩, hM5r_card⟩ := hmax_ex
  have hM5r_max : ∀ K : Finset (Finset (Fin 13)), isMatch K → K.card ≤ M5_rest.card := by
    intro K hK
    have hle10 : K.card ≤ 10 := by
      have h2 : 2 * K.card ≤ (K.biUnion id).card := by
        rw [card_biUnion]
        · have h2e : ∀ e ∈ K, (id e).card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hK.1 he)).1).1).2
          rw [sum_congr rfl h2e, sum_const, smul_eq_mul, mul_comm]
        · exact hK.2
      have h13 : (K.biUnion id).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega
    rw [hM5r_card]
    exact Nat.le_findGreatest (P := fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k) hle10 ⟨K, hK, rfl⟩
  let M5 : Finset (Finset (Fin 13)) := M5_ex ∪ M5_rest
  have hM5_sub_G2 : M5 ⊆ G2 := union_subset hM5ex_G2 fun e he => (mem_sdiff.mp (mem_filter.mp (hM5r_sub he)).1).1
  have hM5_disj : ∀ e1 ∈ M5, ∀ e2 ∈ M5, e1 ≠ e2 → Disjoint e1 e2 := by
    intro e1 h1 e2 h2 hne
    have hdisj_er : ∀ f1 ∈ M5_ex, ∀ f2 ∈ M5_rest, Disjoint f1 f2 := fun f1 hf1 f2 hf2 =>
      disjoint_left.mpr fun x hx1 hx2 =>
        (mem_sdiff.mp ((mem_filter.mp (hM5r_sub hf2)).2 hx2)).2 (mem_union_right _ (mem_biUnion.mpr ⟨f1, hf1, hx1⟩))
    rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
    · exact hM5ex_disj e1 h1' e2 h2' hne
    · exact hdisj_er e1 h1' e2 h2'
    · exact (hdisj_er e2 h2' e1 h1').symm
    · exact hM5r_disj e1 h1' e2 h2' hne
  have hM5_S : ∀ e ∈ M5, Disjoint e (S c5) := fun e he => by
    rcases mem_union.mp he with h1 | h2
    · exact hM5ex_S e h1
    · exact disjoint_left.mpr fun x hxe hx5 =>
        (mem_sdiff.mp ((mem_filter.mp (hM5r_sub h2)).2 hxe)).2 (mem_union_left _ hx5)
  have hM5_notC6 : ∀ e ∈ M5, ∀ i : Fin 6, e ≠ cycE i := fun e he i heq => by
    rcases mem_union.mp he with h1 | h2
    · exact hM5ex_notC6 e h1 i heq
    · exact (mem_sdiff.mp (mem_filter.mp (hM5r_sub h2)).1).2 (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, heq.symm⟩))
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if c = c5 then M5 else N0 c ∪ cycEdges c
  have hN0_sub_biU : univ.biUnion N0 ⊆ univ.biUnion N := by
    intro e he; obtain ⟨c, _, hc⟩ := mem_biUnion.mp he
    have hcne : c ≠ c5 := fun h => by rw [h, hN0_c5] at hc; exact notMem_empty _ hc
    exact mem_biUnion.mpr ⟨c, mem_univ _, by dsimp only [N]; rw [if_neg hcne]; exact mem_union_left _ hc⟩
  have hM5_sub_biU : M5 ⊆ univ.biUnion N := fun e he =>
    mem_biUnion.mpr ⟨c5, mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact he⟩
  have hcycE_in_biU : ∀ i : Fin 6, cycE i ∈ univ.biUnion N := fun i =>
    mem_biUnion.mpr ⟨col i, mem_univ _, by
      dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem i)).1).1]
      exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
  have hN0_ne_cyc : ∀ c, ∀ e ∈ N0 c, ∀ i : Fin 6, e ≠ cycE i := fun c e he i heq =>
    hN0_notP' c e he (heq ▸ insert_subset (cyc i).2 (singleton_subset_iff.mpr (cyc (cycNxt i)).2))
  refine hno ⟨7, c3, N, hc3, ?_, ?_, ?_, ?_⟩
  · intro c e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
    · exact hM5_disj e1 h1 e2 h2 hne
    · rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
      · exact hN0_disj c e1 h1' e2 h2' hne
      · exact hN0_disj_cyc c e1 h1' e2 h2'
      · exact (hN0_disj_cyc c e2 h2' e1 h1').symm
      · exact hcycEdges_disj c e1 h1' e2 h2' hne
  · intro A e he
    have hdisjS : Disjoint e (S (c3 A)) := by
      dsimp only [N] at he; split_ifs at he with hc5
      · rw [hc5]; exact hM5_S e he
      · rcases mem_union.mp he with h1 | h2
        · exact hN0_S (c3 A) e h1
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
          have hc : col i = c3 A := (mem_filter.mp hi).2
          have hnotf := (mem_sdiff.mp (hcol_mem i)).2; rw [hc] at hnotf
          refine disjoint_left.mpr fun x hxe hxS => ?_
          simp only [cycE, mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact hnotf (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
          · exact hnotf (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
    exact hdisjS.symm.mono_left fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
  · -- Degree <= 13 for every v
    intro v
    have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
      fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
    by_cases hvP : v ∈ P
    · by_cases hvo : v = vout
      · subst v
        have hsub : (G2.filter fun e => vout ∈ e) ∩ (univ.biUnion N0 ∪ M5_ex) ⊆
            (G2.filter fun e => vout ∈ e) ∩ univ.biUnion N :=
          inter_subset_inter Subset.rfl (union_subset hN0_sub_biU (subset_union_left.trans hM5_sub_biU))
        have hcard := hM5ex_vout.trans (card_le_card hsub)
        have hsdiff : ((G2.filter fun e => vout ∈ e) \ univ.biUnion N).card ≤ 6 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => vout ∈ e) (univ.biUnion N)
          rw [hG2_deg vout] at h
          by_cases hvv : vin = vout
          · rw [if_pos hvv] at hcard; rw [hEq_d0 hvv] at h; omega
          · rw [if_neg hvv] at hcard; rw [(hNe_d1 hvv).1] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      · have hvP' : v ∈ P' := mem_erase.mpr ⟨hvo, hvP⟩
        let j := cyc.symm ⟨v, hvP'⟩
        have hjv : (cyc j).1 = v := by dsimp [j]; rw [Equiv.apply_symm_apply]
        let jprev : Fin 6 := ⟨(j.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
        have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
        have he12_ne : cycE j ≠ cycE jprev := fun h => by
          have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
        by_cases hvi : v = vin
        · have hne_vi : vin ≠ vout := hvi ▸ hvo
          obtain ⟨c0, e3, he3N0, hve3⟩ := hvin_N0 hne_vi
          obtain ⟨e4, he4M5, hve4, he4_notN0⟩ := hM5ex_vin hne_vi
          have h4_ne_3 : e4 ≠ e3 := fun h => he4_notN0 c0 (h ▸ he3N0)
          have h4sub : ({e4, e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hM5ex_G2 he4M5, hvi.symm ▸ hve4⟩, hM5_sub_biU (mem_union_left _ he4M5)⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN0_G2 c0 he3N0, hvi.symm ▸ hve3⟩, hN0_sub_biU (mem_biUnion.mpr ⟨c0, mem_univ _, he3N0⟩)⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
          have h4card : ({e4, e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 4 := by
            rw [card_insert_of_notMem (by
                  intro h; simp only [mem_insert, mem_singleton] at h
                  rcases h with rfl | h | h
                  · exact h4_ne_3 rfl
                  · exact hM5ex_notC6 e4 he4M5 j h
                  · exact hM5ex_notC6 e4 he4M5 jprev h),
                card_insert_of_notMem (by simp [hN0_ne_cyc c0 e3 he3N0 j, hN0_ne_cyc c0 e3 he3N0 jprev]),
                card_pair he12_ne]
          have h4le : 4 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h4card ▸ card_le_card h4sub
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            have hd1 : d3 v = 1 := by rw [hvi]; exact (hNe_d1 hne_vi).2
            have hdeg := hG2_deg v; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
        · have hpair_sub : ({cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
          have h2le : 2 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := by
            have := card_le_card hpair_sub; rwa [card_pair he12_ne] at this
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, hP2_d3 v hvP hvo hvi] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
    · have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hvP
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
        (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, hdQ4 v hvQ])
      omega
  · -- No 2-core in B: B \ {vin} ⊆ V5 and is independent in G2 \ univ.biUnion N!
    intro B hB_sub hB_ne
    have hB_out_loc : ∀ v ∈ B, v ≠ vin → v ∈ V5 ∧ ¬ ∃ e ∈ M5_rest, v ∈ e := by
      intro v hvB hvi
      have hv_eq13 : 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13 :=
        (mem_filter.mp (hB_sub hvB)).2
      have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
        fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
      have hvP : v ∈ P := by
        by_contra hnotP
        have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hnotP
        have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
          (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, hdQ4 v hvQ])
        omega
      have hvo : v ≠ vout := fun heq => by
        have hne_vi : vin ≠ vout := Ne.symm (heq ▸ hvi)
        have hsub : (G2.filter fun e => vout ∈ e) ∩ (univ.biUnion N0 ∪ M5_ex) ⊆
            (G2.filter fun e => vout ∈ e) ∩ univ.biUnion N :=
          inter_subset_inter Subset.rfl (union_subset hN0_sub_biU (subset_union_left.trans hM5_sub_biU))
        have hcard := hM5ex_vout.trans (card_le_card hsub)
        rw [if_neg hne_vi] at hcard
        have hsdiff : ((G2.filter fun e => vout ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => vout ∈ e) (univ.biUnion N)
          rw [hG2_deg vout, (hNe_d1 hne_vi).1] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff (heq ▸ hM2_sub) Subset.rfl)).trans hsdiff
        rw [heq] at hv_eq13; omega
      have hvP' : v ∈ P' := mem_erase.mpr ⟨hvo, hvP⟩
      have hdv2 : d3 v = 2 := hP2_d3 v hvP hvo hvi
      let j := cyc.symm ⟨v, hvP'⟩
      have hjv : (cyc j).1 = v := by dsimp [j]; rw [Equiv.apply_symm_apply]
      let jprev : Fin 6 := ⟨(j.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
      have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
      have he12_ne : cycE j ≠ cycE jprev := fun h => by
        have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
      have hv_not_N0 : ¬ ∃ c : Fin 7, ∃ e ∈ N0 c, v ∈ e := by
        rintro ⟨c0, e3, he3N0, hve3⟩
        have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN0_G2 c0 he3N0, hve3⟩, hN0_sub_biU (mem_biUnion.mpr ⟨c0, mem_univ _, he3N0⟩)⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
        have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hN0_ne_cyc c0 e3 he3N0 j, hN0_ne_cyc c0 e3 he3N0 jprev]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdv2] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      have hv_not_M5 : ¬ ∃ e ∈ M5, v ∈ e := by
        rintro ⟨e3, he3M5, hve3⟩
        have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩, hM5_sub_biU he3M5⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
        have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hM5_notC6 e3 he3M5 j, hM5_notC6 e3 he3M5 jprev]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdv2] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      refine ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvi, hvP'⟩, fun h => ?_⟩, fun ⟨e, he, hve⟩ => hv_not_M5 ⟨e, mem_union_right _ he, hve⟩⟩
      rcases mem_union.mp h with h5 | hex
      · exact hv_not_N0 (hS5_cov v (mem_inter.mpr ⟨h5, hvP'⟩))
      · obtain ⟨e, he, hve⟩ := mem_biUnion.mp hex
        exact hv_not_M5 ⟨e, mem_union_left _ he, hve⟩
    by_cases hB_out : (B.erase vin).Nonempty
    · obtain ⟨x, hx⟩ := hB_out
      obtain ⟨hxv, hxB⟩ := mem_erase.mp hx
      refine ⟨x, hxB, ?_⟩
      have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B ∩ {vin}).card := by
        refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
        · intro e he
          obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
          obtain ⟨heM2, he_notN⟩ := mem_sdiff.mp he1
          obtain ⟨heM, he2⟩ := mem_filter.mp heM2
          have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
          simp only [hne, ↓reduceDIte]
          obtain ⟨hyx, hye⟩ := mem_erase.mp hne.choose_spec
          have hyB : hne.choose ∈ B := heB hye
          refine mem_inter.mpr ⟨hyB, mem_singleton.mpr ?_⟩
          by_contra hyv
          have heG2 : e ∈ G2 := mem_filter.mpr ⟨hML heM, he2⟩
          have he_notC6 : e ∉ univ.image cycE := fun him => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp him; exact he_notN (hcycE_in_biU i)
          have he_notN0 : e ∉ univ.biUnion N0 := fun him => he_notN (hN0_sub_biU him)
          have he_eq : e = {x, hne.choose} := (eq_of_subset_of_card_le
            (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [card_pair hyx.symm, he2])).symm
          have heV5 : e ⊆ V5 := by
            rw [he_eq]
            exact insert_subset (hB_out_loc x hxB hxv).1 (singleton_subset_iff.mpr (hB_out_loc hne.choose hyB hyv).1)
          have heG5 : e ∈ G5 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨heG2, fun h => by
            rcases mem_union.mp h with h1 | h2; exact he_notC6 h1; exact he_notN0 h2⟩, heV5⟩
          have he_disj_M5r : ∀ f ∈ M5_rest, Disjoint e f := fun f hf => by
            refine disjoint_left.mpr fun z hze hzf => ?_
            rw [he_eq, mem_insert, mem_singleton] at hze
            rcases hze with hzx | hzy
            · exact (hB_out_loc x hxB hxv).2 ⟨f, hf, hzx ▸ hzf⟩
            · exact (hB_out_loc hne.choose hyB hyv).2 ⟨f, hf, hzy ▸ hzf⟩
          have he_notM5r : e ∉ M5_rest := fun hm => (hB_out_loc x hxB hxv).2 ⟨e, hm, hxe⟩
          have hM5r'_valid : isMatch (insert e M5_rest) := by
            refine ⟨insert_subset heG5 hM5r_sub, ?_⟩
            intro e1 h1 e2 h2 hne'
            rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
            · exact absurd rfl hne'
            · exact he_disj_M5r e2 h2'
            · exact (he_disj_M5r e1 h1').symm
            · exact hM5r_disj e1 h1' e2 h2' hne'
          have := hM5r_max (insert e M5_rest) hM5r'_valid
          rw [card_insert_of_notMem he_notM5r] at this; omega
        · intro e1 he1 e2 he2 hEq
          obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1; obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
          have h12 : e1.card = 2 := (mem_filter.mp (mem_sdiff.mp he1').1).2
          have h22 : e2.card = 2 := (mem_filter.mp (mem_sdiff.mp he2').1).2
          have hne1 : (e1.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1, h12]; omega)
          have hne2 : (e2.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx2, h22]; omega)
          simp only [hne1, hne2, ↓reduceDIte] at hEq
          obtain ⟨hy1, hy1e⟩ := mem_erase.mp hne1.choose_spec
          obtain ⟨hy2, hy2e⟩ := mem_erase.mp hne2.choose_spec
          have h1eq : e1 = {x, hne1.choose} := (eq_of_subset_of_card_le
            (insert_subset hx1 (singleton_subset_iff.mpr hy1e)) (by rw [card_pair hy1.symm, h12])).symm
          have h2eq : e2 = {x, hne2.choose} := (eq_of_subset_of_card_le
            (insert_subset hx2 (singleton_subset_iff.mpr hy2e)) (by rw [card_pair hy2.symm, h22])).symm
          rw [h1eq, h2eq, hEq]
      exact hsub.trans ((card_le_card inter_subset_right).trans (by rw [card_singleton]))
    · have hB_sub_v : B ⊆ {vin} := fun x hx =>
        mem_singleton.mpr (by by_contra hne; exact hB_out ⟨x, mem_erase.mpr ⟨hne, hx⟩⟩)
      have hB_le1 : B.card ≤ 1 := (card_le_card hB_sub_v).trans (by rw [card_singleton])
      obtain ⟨x, hxB⟩ := hB_ne
      refine ⟨x, hxB, ?_⟩
      have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B.erase x).card := by
        refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
        · intro e he
          obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he1).1).2
          have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
          simp only [hne, ↓reduceDIte]
          obtain ⟨hyx, hye⟩ := mem_erase.mp hne.choose_spec
          exact mem_erase.mpr ⟨hyx, heB hye⟩
        · intro e1 he1 e2 he2 hEq
          obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1; obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
          have h12 : e1.card = 2 := (mem_filter.mp (mem_sdiff.mp he1').1).2
          have h22 : e2.card = 2 := (mem_filter.mp (mem_sdiff.mp he2').1).2
          have hne1 : (e1.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1, h12]; omega)
          have hne2 : (e2.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx2, h22]; omega)
          simp only [hne1, hne2, ↓reduceDIte] at hEq
          obtain ⟨hy1, hy1e⟩ := mem_erase.mp hne1.choose_spec
          obtain ⟨hy2, hy2e⟩ := mem_erase.mp hne2.choose_spec
          have h1eq : e1 = {x, hne1.choose} := (eq_of_subset_of_card_le
            (insert_subset hx1 (singleton_subset_iff.mpr hy1e)) (by rw [card_pair hy1.symm, h12])).symm
          have h2eq : e2 = {x, hne2.choose} := (eq_of_subset_of_card_le
            (insert_subset hx2 (singleton_subset_iff.mpr hy2e)) (by rw [card_pair hy2.symm, h22])).symm
          rw [h1eq, h2eq, hEq]
      rw [card_erase_of_mem hxB] at hsub; omega
-- Split P's degree sequence: H4a (∃ vstar ∈ P, d3 vstar = 0) vs H4b (∃ v1 ≠ v2 ∈ P, d3 v1 = 1 ∧ d3 v2 = 1)!

set_option maxHeartbeats 1600000 in
private lemma h4a_proof :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      (∃ vstar ∈ P, d3 vstar = 0) → False := by
  intro L M L3 d3 P Q G2 c3 S ctx h4a
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  obtain ⟨vstar, hvstarP, hvstar_d0⟩ := h4a
  have hP2_d3 : ∀ v ∈ P, v ≠ vstar → d3 v = 2 := by
    intro v hvP hne
    have hsum_er : ∑ u ∈ P.erase vstar, d3 u = 12 := by
      have h := sum_erase_add P d3 hvstarP; rw [hsumP12, hvstar_d0] at h; omega
    by_contra hne2
    have hlt2 : d3 v < 2 := by have := (mem_filter.mp hvP).2; omega
    have hlt := sum_lt_sum (s := P.erase vstar) (f := d3) (g := fun _ => 2)
      (fun u hu => (mem_filter.mp (mem_of_mem_erase hu)).2) ⟨v, mem_erase.mpr ⟨hne, hvP⟩, hlt2⟩
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvstarP, hP7] at hlt; omega
  have hvstar_notS : ∀ c : Fin 7, vstar ∉ S c := fun c hc => by
    have hpos : 0 < (univ.filter fun c : Fin 7 => vstar ∈ S c).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    rw [hv_colors_card vstar, hvstar_d0] at hpos; omega
  have hvstar_G2 : ∀ x : Fin 13, x ≠ vstar → {vstar, x} ∈ G2 := fun x hne =>
    (hG2_iff vstar x hne.symm).mpr fun t htL3 ⟨hv, _⟩ => by
      have hpos : 0 < d3 vstar := card_pos.mpr ⟨t, mem_filter.mpr ⟨htL3, hv⟩⟩; omega
  -- Hall's Marriage Theorem on Q -> Fin 7!
  have hhallQ : ∀ A ⊆ Q, 6 ≤ (Q \ A).card + (A.biUnion fun q => univ.filter fun c : Fin 7 => q ∉ S c).card := by
    intro A hAQ
    rw [hQ_biUnion_card univ A hAQ, card_univ, Fintype.card_fin]
    have hsd : (Q \ A).card + A.card = 6 := by
      have h := card_sdiff_add_card_inter Q A; rw [inter_eq_right.mpr hAQ, hQ6] at h; exact h
    have hA_le6 : A.card ≤ 6 := (card_le_card hAQ).trans (le_of_eq hQ6)
    by_cases h0 : A.card = 0
    · omega
    · by_cases hle3 : A.card ≤ 3
      · obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < A.card)
        have hsub : univ.filter (fun c : Fin 7 => A ⊆ S c) ⊆ univ.filter (fun c : Fin 7 => q0 ∈ S c) :=
          fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 hq0⟩
        have hle4 : (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 4 :=
          (card_le_card hsub).trans (by rw [hv_colors_card q0, hdQ4 q0 (hAQ hq0)])
        omega
      · by_cases h4 : A.card = 4
        · have := hno_4col_4 A h4; omega
        · by_cases h5 : A.card = 5
          · have := hno_3col_5 A h5; omega
          · have hAQeq : A = Q := eq_of_subset_of_card_le hAQ (by omega)
            rw [hAQeq]; have := hno_2col_6; omega
  obtain ⟨Q', φ, hQ'sub, hQ'6, hφ_free, hφ_inj⟩ := hall_defect Q (fun q => univ.filter fun c : Fin 7 => q ∉ S c) 6 hhallQ
  have hQ'eq : Q' = Q := eq_of_subset_of_card_le hQ'sub (by omega)
  subst hQ'eq
  -- Pick distinct colors cz(u) ∈ Fin 7 \ {5} for u ∈ S 5 ∩ P.erase vstar avoiding u's 1 other triple-color!
  have hS5_card : (S 5).card = 3 := by rw [hScard]; decide
  have hpick_cz : ∀ U : Finset (Fin 13), U ⊆ S 5 ∩ P.erase vstar →
      ∃ cz : Fin 13 → Fin 7,
        (∀ u ∈ U, cz u ≠ 5 ∧ u ∉ S (cz u)) ∧
        (∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → cz u1 ≠ cz u2) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert u0 U' hu0 ih =>
      intro hsub
      obtain ⟨cz', hcz', hinj'⟩ := ih ((subset_insert u0 U').trans hsub)
      have hu0m := hsub (mem_insert_self _ _)
      obtain ⟨hu05, hu0P'⟩ := mem_inter.mp hu0m
      have hu0_du : d3 u0 = 2 := hP2_d3 u0 (mem_of_mem_erase hu0P') (mem_erase.mp hu0P').1
      have hU'_le2 : U'.card ≤ 2 := by
        have hle3 : (insert u0 U').card ≤ 3 := (card_le_card (hsub.trans inter_subset_left)).trans (le_of_eq hS5_card)
        rw [card_insert_of_notMem hu0] at hle3; omega
      let F_u0 := (univ.filter fun c : Fin 7 => u0 ∈ S c) ∪ U'.image cz'
      have hF_le4 : F_u0.card ≤ 4 := (card_union_le _ _).trans (by
        rw [hv_colors_card u0, hu0_du]; exact Nat.add_le_add_left (card_image_le.trans hU'_le2) 2)
      have hpos : 0 < (univ \ F_u0).card := by
        have hsd := card_sdiff_add_card_inter (univ : Finset (Fin 7)) F_u0
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd; omega
      obtain ⟨c0, hc0⟩ := card_pos.mp hpos
      have hc0not := (mem_sdiff.mp hc0).2
      rw [mem_union] at hc0not; push Not at hc0not
      have hu0notc0 : u0 ∉ S c0 := fun h => hc0not.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hc0ne5 : c0 ≠ 5 := fun h => hu0notc0 (h ▸ hu05)
      refine ⟨fun u => if u = u0 then c0 else cz' u, ?_, ?_⟩
      · intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · simp only [↓reduceIte]; exact ⟨hc0ne5, hu0notc0⟩
        · have hne : u ≠ u0 := fun h => hu0 (h ▸ hu'); simp only [hne, ↓reduceIte]; exact hcz' u hu'
      · intro u1 hu1 u2 hu2 hne
        rcases mem_insert.mp hu1 with rfl | h1 <;> rcases mem_insert.mp hu2 with rfl | h2
        · exact absurd rfl hne
        · have hne2 : u2 ≠ u1 := hne.symm; simp only [↓reduceIte, hne2]
          intro heq; exact hc0not.2 (mem_image.mpr ⟨u2, h2, heq.symm⟩)
        · have hne1 : u1 ≠ u2 := hne; simp only [↓reduceIte, hne1]
          intro heq; exact hc0not.2 (mem_image.mpr ⟨u1, h1, heq⟩)
        · have hne1 : u1 ≠ u0 := fun h => hu0 (h ▸ h1)
          have hne2 : u2 ≠ u0 := fun h => hu0 (h ▸ h2)
          simp only [hne1, hne2, ↓reduceIte]; exact hinj' u1 h1 u2 h2 hne
  let U5 := S 5 ∩ P.erase vstar
  obtain ⟨cz, hcz_spec, hcz_inj⟩ := hpick_cz U5 Subset.rfl
  let Cused := U5.image cz
  let Qfree := Q.filter fun q => φ q ∉ Cused
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    ((U5.filter fun u => cz u = c).image fun u => {vstar, u}) ∪
    ((Qfree.filter fun q => φ q = c ∧ c ≠ 5).image fun q => {vstar, q})
  refine h4_close_via_C6 L M c3 S ctx0 vstar vstar 5 N0 hvstarP hvstarP hS5_card (hvstar_notS 5)
    (fun v hv hne _ => hP2_d3 v hv hne) (fun _ => hvstar_d0) (fun h => absurd rfl h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => absurd rfl h) ?_
  · dsimp only [N0]; rw [union_eq_empty]
    constructor
    · rw [image_eq_empty, filter_eq_empty_iff]; intro u hu; exact (hcz_spec u hu).1
    · rw [image_eq_empty, filter_eq_empty_iff]; intro q _ h; exact h.2 rfl
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
      exact hvstar_G2 u (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
      exact hvstar_G2 q (fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_filter.mp (mem_filter.mp hq).1).1))
  · intro c e1 h1 e2 h2 hne; dsimp only [N0] at h1 h2
    rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
    · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1'; obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2'
      have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
      exact absurd ((mem_filter.mp hu1).2.trans (mem_filter.mp hu2).2.symm) (hcz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12)
    · obtain ⟨u, hu, _⟩ := mem_image.mp h1'; obtain ⟨q, hq, _⟩ := mem_image.mp h2'
      exact absurd (mem_image.mpr ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2.trans (mem_filter.mp hq).2.1.symm⟩) (mem_filter.mp (mem_filter.mp hq).1).2
    · obtain ⟨q, hq, _⟩ := mem_image.mp h1'; obtain ⟨u, hu, _⟩ := mem_image.mp h2'
      exact absurd (mem_image.mpr ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2.trans (mem_filter.mp hq).2.1.symm⟩) (mem_filter.mp (mem_filter.mp hq).1).2
    · obtain ⟨q1, hq1, rfl⟩ := mem_image.mp h1'; obtain ⟨q2, hq2, rfl⟩ := mem_image.mp h2'
      have hq12 : q1 ≠ q2 := fun h => hne (by rw [h])
      exact absurd ((mem_filter.mp hq1).2.1.trans (mem_filter.mp hq2).2.1.symm)
        (hφ_inj q1 (mem_filter.mp (mem_filter.mp hq1).1).1 q2 (mem_filter.mp (mem_filter.mp hq2).1).1 hq12)
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
      rw [← (mem_filter.mp hu).2]
      refine disjoint_left.mpr fun x hx hS' => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | hxu; exact hvstar_notS _ hS'; exact (hcz_spec u (mem_filter.mp hu).1).2 (hxu ▸ hS')
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
      rw [← (mem_filter.mp hq).2.1]
      refine disjoint_left.mpr fun x hx hS' => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | hxq; exact hvstar_notS _ hS'
      exact (mem_filter.mp (hφ_free q (mem_filter.mp (mem_filter.mp hq).1).1)).2 (hxq ▸ hS')
  · intro c e he hsub; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; exact (mem_erase.mp (hsub (mem_insert_self _ _))).1 rfl
    · obtain ⟨_, _, rfl⟩ := mem_image.mp h2; exact (mem_erase.mp (hsub (mem_insert_self _ _))).1 rfl
  · intro v hvP'
    have hv_ne : v ≠ vstar := (mem_erase.mp hvP').1
    have hvP : v ∈ P := mem_of_mem_erase hvP'
    by_cases hv5 : v ∈ S 5
    · have hvU5 : v ∈ U5 := mem_inter.mpr ⟨hv5, hvP'⟩
      have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase 5).card = 1 := by
        have h5in : (5 : Fin 7) ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ _, hv5⟩
        rw [card_erase_of_mem h5in, hv_colors_card v, hP2_d3 v hvP hv_ne]
      have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
        intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
        dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | rfl
          · exact absurd h hv_ne
          · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | h
          · exact absurd h hv_ne
          · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (mem_filter.mp (mem_filter.mp hq).1).1))
      have h2 := (card_le_card hsub).trans (by rw [card_singleton])
      omega
    · have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase 5).card ≤ 2 :=
        card_erase_le.trans (by rw [hv_colors_card v, hP2_d3 v hvP hv_ne])
      have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
        dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | rfl; exact hv_ne h; exact hv5 (mem_inter.mp (mem_filter.mp hu).1).1
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | h; exact hv_ne h
          exact disjoint_left.mp hPQ_disj hvP (h ▸ (mem_filter.mp (mem_filter.mp hq).1).1)
      rw [hemp, card_empty]; omega
  · intro u hu
    exact ⟨cz u, {vstar, u}, mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩
  · intro cyc _
    let M5_ex : Finset (Finset (Fin 13)) :=
      (Qfree.filter fun q => φ q = 5).image fun q => {vstar, q}
    refine ⟨M5_ex, ?_, ?_, ?_, ?_, fun h => absurd rfl h, ?_⟩
    · intro e he; obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      exact hvstar_G2 q (fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_filter.mp (mem_filter.mp hq).1).1))
    · intro e1 h1 e2 h2 hne
      obtain ⟨q1, hq1, rfl⟩ := mem_image.mp h1; obtain ⟨q2, hq2, rfl⟩ := mem_image.mp h2
      have hq12 : q1 ≠ q2 := fun h => hne (by rw [h])
      exact absurd ((mem_filter.mp hq1).2.trans (mem_filter.mp hq2).2.symm)
        (hφ_inj q1 (mem_filter.mp (mem_filter.mp hq1).1).1 q2 (mem_filter.mp (mem_filter.mp hq2).1).1 hq12)
    · intro e he; obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      refine disjoint_left.mpr fun x hx hS' => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | hxq; exact hvstar_notS 5 hS'
      exact (mem_filter.mp (hφ_free q (mem_filter.mp (mem_filter.mp hq).1).1)).2 ((mem_filter.mp hq).2.symm ▸ hxq ▸ hS')
    · intro e he i heq
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      have hv_in : vstar ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) :=
        heq ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hv_in
      rcases hv_in with h | h
      · exact (mem_erase.mp (cyc i).2).1 h.symm
      · exact (mem_erase.mp (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).2).1 h.symm
    · rw [if_pos rfl]
      -- U5 ∪ Qfree has size >= w5 + (6 - w5) = 6, and x ↦ {vstar, x} is injective into (G2.filter vstar) ∩ (univ.biUnion N0 ∪ M5_ex)!
      have hQfree_ge : 6 - U5.card ≤ Qfree.card := by
        have hdisj : Disjoint Qfree (Q.filter fun q => φ q ∈ Cused) := disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
        have hun : Qfree ∪ (Q.filter fun q => φ q ∈ Cused) = Q := by
          ext q; simp only [Qfree, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hm : φ q ∈ Cused; exact Or.inr ⟨h, hm⟩; exact Or.inl ⟨h, hm⟩
        have hcu := card_union_of_disjoint hdisj; rw [hun, hQ6] at hcu
        have hinj : (Q.filter fun q => φ q ∈ Cused).card ≤ Cused.card :=
          card_le_card_of_injOn φ (fun q hq => (mem_filter.mp hq).2)
            (fun q1 h1 q2 h2 h => by by_contra hne; exact hφ_inj q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne h)
        have hCused_le : Cused.card ≤ U5.card := card_image_le
        omega
      have hUQ_disj : Disjoint U5 Qfree := disjoint_left.mpr fun x h1 h2 =>
        disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp h1).2) (mem_filter.mp h2).1
      have h6le : 6 ≤ (U5 ∪ Qfree).card := by rw [card_union_of_disjoint hUQ_disj]; omega
      refine h6le.trans (card_le_card_of_injOn (fun x => ({vstar, x} : Finset (Fin 13))) ?_ ?_)
      · intro x hx
        rcases mem_union.mp hx with hxU | hxQ
        · refine mem_inter.mpr ⟨mem_filter.mpr ⟨hvstar_G2 x (mem_erase.mp (mem_inter.mp hxU).2).1, mem_insert_self _ _⟩,
            mem_union_left _ (mem_biUnion.mpr ⟨cz x, mem_univ _, mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, rfl⟩, rfl⟩)⟩)⟩
        · have hxQ' : x ∈ Q := (mem_filter.mp hxQ).1
          have hxne : x ≠ vstar := fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ hxQ')
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨hvstar_G2 x hxne, mem_insert_self _ _⟩, ?_⟩
          by_cases h5 : φ x = 5
          · exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxQ, h5⟩, rfl⟩)
          · exact mem_union_left _ (mem_biUnion.mpr ⟨φ x, mem_univ _, mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxQ, rfl, h5⟩, rfl⟩)⟩)
      · intro x1 hx1 x2 hx2 hEq
        dsimp only at hEq
        have hx1ne : x1 ≠ vstar := by
          rcases mem_union.mp hx1 with h | h
          · exact (mem_erase.mp (mem_inter.mp h).2).1
          · exact fun he => disjoint_left.mp hPQ_disj hvstarP (he ▸ (mem_filter.mp h).1)
        have hx1in : x1 ∈ ({vstar, x2} : Finset (Fin 13)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hx1in
        exact hx1in.resolve_left hx1ne

set_option maxHeartbeats 1200000 in
private lemma h4b_build_ctx :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      (¬ ∃ vstar ∈ P, d3 vstar = 0) →
      ∃ (v1 v2 : Fin 13) (T1 T2 : ↑L3),
        H4bCtx L M L3 d3 P Q G2 c3 S (P.filter fun v => d3 v = 2) v1 v2 T1 T2 (c3 T1) (c3 T2) := by
  intro L M L3 d3 P Q G2 c3 S ctx h4a
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  push Not at h4a
  have hP_ge1 : ∀ v ∈ P, 1 ≤ d3 v := fun v hv => by have := h4a v hv; omega
  let P1 := P.filter fun v => d3 v = 1
  let P2 := P.filter fun v => d3 v = 2
  have hP12_disj : Disjoint P1 P2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hP12_un : P1 ∪ P2 = P := by
    ext v; simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; have h1 := hP_ge1 v hv; have h2 := (mem_filter.mp hv).2
      by_cases h11 : d3 v = 1; exact Or.inl ⟨hv, h11⟩; exact Or.inr ⟨hv, by omega⟩
  have hP1_card : P1.card = 2 := by
    have h1 := card_union_of_disjoint hP12_disj; rw [hP12_un, hP7] at h1
    have h2 := sum_union (f := d3) hP12_disj; rw [hP12_un, hsumP12] at h2
    have hs1 : ∑ v ∈ P1, d3 v = P1.card := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ P2, d3 v = 2 * P2.card := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
    omega
  have hP2_card : P2.card = 5 := by
    have h1 := card_union_of_disjoint hP12_disj; rw [hP12_un, hP7, hP1_card] at h1; omega
  obtain ⟨v1, v2, hv12, hP1_eq⟩ := card_eq_two.mp hP1_card
  have hv1P1 : v1 ∈ P1 := by rw [hP1_eq]; exact mem_insert_self _ _
  have hv2P1 : v2 ∈ P1 := by rw [hP1_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hv1P : v1 ∈ P := (mem_filter.mp hv1P1).1
  have hv2P : v2 ∈ P := (mem_filter.mp hv2P1).1
  have hv1_d1 : d3 v1 = 1 := (mem_filter.mp hv1P1).2
  have hv2_d1 : d3 v2 = 1 := (mem_filter.mp hv2P1).2
  have hdP2 : ∀ v ∈ P2, d3 v = 2 := fun v hv => (mem_filter.mp hv).2
  have hP2_eq_er : P2 = (P.erase v1).erase v2 := by
    ext v; simp only [P2, mem_filter, mem_erase]
    constructor
    · intro ⟨hvP, hv2⟩
      exact ⟨fun h => by rw [h, hv2_d1] at hv2; omega, fun h => by rw [h, hv1_d1] at hv2; omega, hvP⟩
    · intro ⟨hne2, hne1, hvP⟩
      refine ⟨hvP, ?_⟩
      by_contra hnot2
      have hv1 : d3 v = 1 := by have := hP_ge1 v hvP; have := (mem_filter.mp hvP).2; omega
      have hmem : v ∈ ({v1, v2} : Finset (Fin 13)) := hP1_eq ▸ mem_filter.mpr ⟨hvP, hv1⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl; exact hne1 rfl; exact hne2 rfl
  have hP2_d3 : ∀ v ∈ P, v ≠ v1 → v ≠ v2 → d3 v = 2 := fun v hv h1 h2 =>
    hdP2 v (hP2_eq_er ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hv⟩⟩)
  obtain ⟨T1_set, hT1_eq⟩ := card_eq_one.mp hv1_d1
  obtain ⟨hT1_L3, hv1_T1⟩ := mem_filter.mp (show T1_set ∈ L3.filter fun t => v1 ∈ t by rw [hT1_eq]; exact mem_singleton_self _)
  let T1 : ↑L3 := ⟨T1_set, hT1_L3⟩
  let c1 : Fin 7 := c3 T1
  obtain ⟨T2_set, hT2_eq⟩ := card_eq_one.mp hv2_d1
  obtain ⟨hT2_L3, hv2_T2⟩ := mem_filter.mp (show T2_set ∈ L3.filter fun t => v2 ∈ t by rw [hT2_eq]; exact mem_singleton_self _)
  let T2 : ↑L3 := ⟨T2_set, hT2_L3⟩
  let c2 : Fin 7 := c3 T2
  have hv1_S_iff : ∀ c : Fin 7, v1 ∈ S c ↔ c = c1 := fun c => by
    constructor
    · intro hvc; obtain ⟨A, rfl, hvA⟩ := (hS c v1).mp hvc
      exact congrArg c3 (Subtype.ext (mem_singleton.mp (hT1_eq ▸ mem_filter.mpr ⟨A.2, hvA⟩)))
    · rintro rfl; exact (hS c1 v1).mpr ⟨T1, rfl, hv1_T1⟩
  have hv2_S_iff : ∀ c : Fin 7, v2 ∈ S c ↔ c = c2 := fun c => by
    constructor
    · intro hvc; obtain ⟨A, rfl, hvA⟩ := (hS c v2).mp hvc
      exact congrArg c3 (Subtype.ext (mem_singleton.mp (hT2_eq ▸ mem_filter.mpr ⟨A.2, hvA⟩)))
    · rintro rfl; exact (hS c2 v2).mpr ⟨T2, rfl, hv2_T2⟩
  have hv1_G2 : ∀ x : Fin 13, x ∉ T1.1 → {v1, x} ∈ G2 := fun x hx => by
    have hne : v1 ≠ x := fun h => hx (h ▸ hv1_T1)
    refine (hG2_iff v1 x hne).mpr fun t htL3 ⟨hv, hxt⟩ => ?_
    have ht_eq : t = T1.1 := mem_singleton.mp (hT1_eq ▸ mem_filter.mpr ⟨htL3, hv⟩)
    exact hx (ht_eq ▸ hxt)
  have hv2_G2 : ∀ x : Fin 13, x ∉ T2.1 → {v2, x} ∈ G2 := fun x hx => by
    have hne : v2 ≠ x := fun h => hx (h ▸ hv2_T2)
    refine (hG2_iff v2 x hne).mpr fun t htL3 ⟨hv, hxt⟩ => ?_
    have ht_eq : t = T2.1 := mem_singleton.mp (hT2_eq ▸ mem_filter.mpr ⟨htL3, hv⟩)
    exact hx (ht_eq ▸ hxt)
  have hS5_card : (S 5).card = 3 := by rw [hScard]; decide
  have hS6_card : (S 6).card = 3 := by rw [hScard]; decide
  have hex_col_uz : ∀ (c5 : Fin 7), ∀ u ∈ S c5 ∩ P2, ∀ z ∈ Q, {u, z} ∈ G2 →
      ∃ c : Fin 7, c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c := by
    intro c5 u hu z hzQ _
    obtain ⟨hu5, huP2⟩ := mem_inter.mp hu
    let Cu := (univ.filter fun c : Fin 7 => u ∈ S c).erase c5
    let Cz := univ.filter fun c : Fin 7 => z ∈ S c
    have h5in : c5 ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, hu5⟩
    have hCu1 : Cu.card = 1 := by dsimp only [Cu]; rw [card_erase_of_mem h5in, hv_colors_card u, hdP2 u huP2]
    have hCz4 : Cz.card = 4 := by rw [hv_colors_card z, hdQ4 z hzQ]
    have hforb5 : (Cu ∪ Cz).card ≤ 5 := (card_union_le _ _).trans (by omega)
    have hpos : 0 < ((univ.erase c5) \ (Cu ∪ Cz)).card := by
      have hsd := card_sdiff_add_card_inter (univ.erase c5) (Cu ∪ Cz)
      have hin : ((univ.erase c5) ∩ (Cu ∪ Cz)).card ≤ 5 := (card_le_card inter_subset_right).trans hforb5
      rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
    have hne5 : c ≠ c5 := (mem_erase.mp hc5).1
    rw [mem_union] at hnot; push Not at hnot
    exact ⟨c, hne5, fun h => hnot.1 (mem_erase.mpr ⟨hne5, mem_filter.mpr ⟨mem_univ _, h⟩⟩),
      fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have hQ_nbrs_u : ∀ (c5 : Fin 7), (S c5).card = 3 → ∀ u ∈ S c5 ∩ P2,
      6 - (3 - (S c5 ∩ P).card) - 2 ≤ (Q.filter fun q => {u, q} ∈ G2).card := by
    intro c5 hSc5 u hu
    obtain ⟨A5, _, hA5eq⟩ := hcol_card3 c5 hSc5
    obtain ⟨hu5, huP2⟩ := mem_inter.mp hu
    have huP : u ∈ P := (mem_filter.mp huP2).1
    have hdu : d3 u = 2 := hdP2 u huP2
    have hA5_in : A5.1 ∈ L3.filter fun t => u ∈ t := mem_filter.mpr ⟨A5.2, hA5eq ▸ hu5⟩
    obtain ⟨B, hB⟩ := card_pos.mp (by rw [card_erase_of_mem hA5_in]; change 0 < d3 u - 1; omega :
      0 < ((L3.filter fun t => u ∈ t).erase A5.1).card)
    obtain ⟨hBA5, hBmem⟩ := mem_erase.mp hB
    obtain ⟨hBL3, huB⟩ := mem_filter.mp hBmem
    have hTs_eq : (L3.filter fun t => u ∈ t) = {A5.1, B} := by
      have hsub : ({A5.1, B} : Finset (Finset (Fin 13))) ⊆ L3.filter fun t => u ∈ t :=
        insert_subset hA5_in (singleton_subset_iff.mpr hBmem)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hBA5.symm]; exact le_of_eq hdu)).symm
    have hbad_sub : (Q.filter fun q => {u, q} ∉ G2) ⊆ (A5.1 ∩ Q) ∪ (B ∩ Q) := by
      intro q hq; obtain ⟨hqQ, hng⟩ := mem_filter.mp hq
      have huq : u ≠ q := fun h => disjoint_left.mp hPQ_disj huP (h ▸ hqQ)
      have hex3 : ∃ t ∈ L3, u ∈ t ∧ q ∈ t := by
        by_contra hno3; exact hng ((hG2_iff u q huq).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
      obtain ⟨t, htL3, hut, hqt⟩ := hex3
      have ht_in : t ∈ ({A5.1, B} : Finset (Finset (Fin 13))) := hTs_eq ▸ mem_filter.mpr ⟨htL3, hut⟩
      simp only [mem_insert, mem_singleton] at ht_in
      rcases ht_in with rfl | rfl
      · exact mem_union_left _ (mem_inter.mpr ⟨hqt, hqQ⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hqt, hqQ⟩)
    have hA5Q : (A5.1 ∩ Q).card = 3 - (S c5 ∩ P).card := by
      have h := card_union_of_disjoint (s := A5.1 ∩ P) (t := A5.1 ∩ Q)
        (hPQ_disj.mono inter_subset_right inter_subset_right)
      rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A5.1 A5.2] at h
      rw [hA5eq]; omega
    have hBQ : (B ∩ Q).card ≤ 2 := by
      have hsub : B ∩ Q ⊆ B.erase u := fun x hx =>
        mem_erase.mpr ⟨fun h => disjoint_left.mp hPQ_disj huP (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem huB, h3_L3 B hBL3])
    have hbad_le : (Q.filter fun q => {u, q} ∉ G2).card ≤ (3 - (S c5 ∩ P).card) + 2 :=
      (card_le_card hbad_sub).trans ((card_union_le _ _).trans (by omega))
    have hsp := card_filter_add_card_filter_not (s := Q) (p := fun q => {u, q} ∈ G2)
    rw [hQ6] at hsp; omega
  have hex_col_q_avoid2 : ∀ (ca cb : Fin 7) (z : Fin 13), z ∈ Q →
      ∃ c : Fin 7, c ≠ ca ∧ c ≠ cb ∧ z ∉ S c := by
    intro ca cb z hzQ
    let F := {ca, cb} ∪ (univ.filter fun c : Fin 7 => z ∈ S c)
    have hF_le6 : F.card ≤ 6 := (card_union_le _ _).trans (by
      rw [hv_colors_card z, hdQ4 z hzQ]; exact Nat.add_le_add_right card_le_two 4)
    have hpos : 0 < (univ \ F).card := by
      have hsd := card_sdiff_add_card_inter (univ : Finset (Fin 7)) F
      rw [univ_inter, card_univ, Fintype.card_fin] at hsd; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    have hnot := (mem_sdiff.mp hc).2
    dsimp only [F] at hnot; rw [mem_union, mem_insert, mem_singleton] at hnot; push Not at hnot
    exact ⟨c, hnot.1.1, hnot.1.2, fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  -- Split Branch 1 ({c1, c2} = {5, 6}) vs Branch 2 (∃ c5 ∈ {5, 6}, v1 ∉ S c5 ∧ v2 ∉ S c5)!
  exact ⟨v1, v2, T1, T2, rfl, rfl, rfl, hP2_card, hv12, hv1P, hv2P, hv1_d1, hv2_d1,
    hdP2, hP2_eq_er, hP2_d3, hT1_eq, hT2_eq, hv1_T1, hv2_T2, hv1_S_iff, hv2_S_iff,
    hv1_G2, hv2_G2, hS5_card, hS6_card, hex_col_uz, hQ_nbrs_u, hex_col_q_avoid2⟩

set_option maxHeartbeats 1600000 in
private lemma h4b_branch1 :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      let P2 := P.filter fun v => d3 v = 2
      ∀ (v1 v2 : Fin 13) (T1 T2 : ↑L3),
      let c1 := c3 T1
      let c2 := c3 T2
      H4bCtx L M L3 d3 P Q G2 c3 S P2 v1 v2 T1 T2 c1 c2 →
      ((c1 = 5 ∧ c2 = 6) ∨ (c1 = 6 ∧ c2 = 5)) → False := by
  intro L M L3 d3 P Q G2 c3 S ctx P2 v1 v2 T1 T2 c1 c2 bctx hb1
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  obtain ⟨hP2_def, hc1_def, hc2_def, hP2_card, hv12, hv1P, hv2P, hv1_d1, hv2_d1,
    hdP2, hP2_eq_er, hP2_d3, hT1_eq, hT2_eq, hv1_T1, hv2_T2, hv1_S_iff, hv2_S_iff,
    hv1_G2, hv2_G2, hS5_card, hS6_card, hex_col_uz, hQ_nbrs_u, hex_col_q_avoid2⟩ := bctx
  have solve_b1 : ∀ (vout vin : Fin 13) (cout cin : Fin 7) (Tout Tin : ↑L3)
      (z : Fin 13 → Fin 13) (cz : Fin 13 → Fin 7),
      vout ∈ P → vin ∈ P → vout ≠ vin →
      d3 vout = 1 → d3 vin = 1 →
      (∀ v ∈ P, v ≠ vout → v ≠ vin → d3 v = 2) →
      (S cout).card = 3 → (S cin).card = 3 → cout ≠ cin →
      S cout = Tout.1 → S cin = Tin.1 →
      vout ∈ Tout.1 → vin ∈ Tin.1 →
      (∀ c : Fin 7, vout ∈ S c ↔ c = cout) →
      (∀ c : Fin 7, vin ∈ S c ↔ c = cin) →
      (∀ x : Fin 13, x ∉ Tout.1 → {vout, x} ∈ G2) →
      (∀ x : Fin 13, x ∉ Tin.1 → {vin, x} ∈ G2) →
      (∀ u ∈ S cout ∩ P2, z u ∈ Q \ Tout.1 ∧ {u, z u} ∈ G2 ∧ cz u ≠ cout ∧ u ∉ S (cz u) ∧ z u ∉ S (cz u)) →
      (∀ u1 ∈ S cout ∩ P2, ∀ u2 ∈ S cout ∩ P2, u1 ≠ u2 → z u1 ≠ z u2) →
      ((Q \ Tout.1) \ (S cout ∩ P2).image z).card = 4 →
      (univ.filter fun c : Fin 7 => (Q \ Tout.1) \ (S cout ∩ P2).image z ⊆ S c).card ≤ 2 →
      False := by
    intro vout vin cout cin Tout Tin z cz hvoutP hvinP hne_oi hdo hdi hP2d hScout hScin hne_c
      hSTout hSTin hvout_T hvin_T hvout_S hvin_S hvout_G2 hvin_G2 hz_spec hz_inj hQ4c hQ4good
    let U5 := S cout ∩ P2
    let Q4 := (Q \ Tout.1) \ U5.image z
    have hvin_not_out : vin ∉ S cout := fun h => hne_c ((hvin_S cout).mp h)
    have hvin_not_Tout : vin ∉ Tout.1 := hSTout ▸ hvin_not_out
    have hvin_not_Q4 : vin ∉ Q4 := fun h => disjoint_left.mp hPQ_disj hvinP (mem_sdiff.mp (mem_sdiff.mp h).1).1
    let W5 := insert vin Q4
    have hW5_card : W5.card = 5 := by rw [card_insert_of_notMem hvin_not_Q4, hQ4c]
    let tW (x : Fin 13) : Finset (Fin 7) := (univ.erase cout).filter fun c => x ∉ S c
    have hhallW5 : ∀ A ⊆ W5, 5 ≤ (W5 \ A).card + (A.biUnion tW).card := by
      intro A hAW
      have hsd : (W5 \ A).card + A.card = 5 := by
        have h := card_sdiff_add_card_inter W5 A; rw [inter_eq_right.mpr hAW, hW5_card] at h; exact h
      by_cases hvinA : vin ∈ A
      · have h5le : 5 ≤ (A.biUnion tW).card := by
          have hsub : (univ.erase cout).erase cin ⊆ tW vin := fun c hc => by
            obtain ⟨hcin, hcout⟩ := mem_erase.mp hc
            exact mem_filter.mpr ⟨hcout, fun h => hcin ((hvin_S c).mp h)⟩
          have h1 := card_le_card (hsub.trans (subset_biUnion_of_mem tW hvinA))
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne_c.symm, mem_univ _⟩), card_erase_of_mem (mem_univ cout), card_univ, Fintype.card_fin] at h1
          exact h1
        omega
      · have hAQ4 : A ⊆ Q4 := fun x hx => (mem_insert.mp (hAW hx)).resolve_left (fun h => hvinA (h ▸ hx))
        have hAQ : A ⊆ Q := fun x hx => (mem_sdiff.mp (mem_sdiff.mp (hAQ4 hx)).1).1
        have hbi : (A.biUnion tW).card = 6 - ((univ.erase cout).filter fun c : Fin 7 => A ⊆ S c).card := by
          have := hQ_biUnion_card (univ.erase cout) A hAQ
          rw [card_erase_of_mem (mem_univ cout), card_univ, Fintype.card_fin] at this
          exact this
        have hA_le4 : A.card ≤ 4 := (card_le_card hAQ4).trans (le_of_eq hQ4c)
        by_cases h0 : A.card = 0
        · omega
        · have hcout_not : cout ∉ univ.filter fun c : Fin 7 => A ⊆ S c := fun h => by
            obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < A.card)
            exact (mem_sdiff.mp (mem_sdiff.mp (hAQ4 hq0)).1).2 (hSTout ▸ (mem_filter.mp h).2 hq0)
          have hfeq : (univ.erase cout).filter (fun c : Fin 7 => A ⊆ S c) = univ.filter (fun c : Fin 7 => A ⊆ S c) := by
            ext c; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, and_iff_right_iff_imp]
            intro hA hc; subst hc; exact hcout_not (mem_filter.mpr ⟨mem_univ _, hA⟩)
          rw [hfeq] at hbi
          by_cases hle2 : A.card ≤ 2
          · obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < A.card)
            have hle4 : (univ.filter fun c : Fin 7 => A ⊆ S c).card ≤ 4 :=
              (card_le_card (s := univ.filter fun c : Fin 7 => A ⊆ S c)
                (t := univ.filter fun c : Fin 7 => q0 ∈ S c)
                fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 hq0⟩).trans
                (by rw [hv_colors_card q0, hdQ4 q0 (hAQ hq0)])
            omega
          · by_cases h3 : A.card = 3
            · have := hno_4col_3 A h3; omega
            · have hAeq : A = Q4 := eq_of_subset_of_card_le hAQ4 (by rw [hQ4c]; omega)
              have hle2 : (univ.filter fun c : Fin 7 => Q4 ⊆ S c).card ≤ 2 := hQ4good
              have hsdW := card_sdiff_add_card_inter W5 Q4
              rw [inter_eq_right.mpr (subset_insert vin Q4), hW5_card, hQ4c] at hsdW
              rw [hAeq]; rw [hAeq] at hbi; omega
    obtain ⟨W5', ψ, hW5'sub, hW5'5, hψ_mem, hψ_inj⟩ := hall_defect W5 tW 5 hhallW5
    have hW5'eq : W5' = W5 := eq_of_subset_of_card_le hW5'sub (by omega)
    subst hW5'eq
    let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
      ((W5.filter fun x => ψ x = c).image fun x => {vout, x}) ∪
      ((U5.filter fun u => cz u = c).image fun u => {u, z u})
    have hU5_eq : S cout ∩ P.erase vout = U5 := by
      ext u; simp only [U5, mem_inter, mem_erase]
      constructor
      · rintro ⟨hu5, hne, huP⟩
        have hne_i : u ≠ vin := fun h => hvin_not_out (h ▸ hu5)
        have hdu2 : d3 u = 2 := hP2d u huP hne hne_i
        exact ⟨hu5, mem_filter.mpr ⟨huP, hdu2⟩⟩
      · rintro ⟨hu5, huP2⟩
        have huP : u ∈ P := (mem_filter.mp huP2).1
        have hne : u ≠ vout := fun h => by have := hdP2 u huP2; rw [h, hdo] at this; omega
        exact ⟨hu5, hne, huP⟩
    refine h4_close_via_C6 L M c3 S ctx0 vout vin cout N0 hvoutP hvinP hScout hvin_not_out hP2d
      (fun h => absurd h.symm hne_oi) (fun _ => ⟨hdo, hdi⟩)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [N0]; rw [union_eq_empty]
      constructor
      · rw [image_eq_empty, filter_eq_empty_iff]; intro x hx; exact (mem_erase.mp (mem_filter.mp (hψ_mem x hx)).1).1
      · rw [image_eq_empty, filter_eq_empty_iff]; intro u hu; exact (hz_spec u hu).2.2.1
    · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
        rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hxQ4
        · exact hvout_G2 x hvin_not_Tout
        · exact hvout_G2 x (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).2
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; exact (hz_spec u (mem_filter.mp hu).1).2.1
    · intro c e1 h1 e2 h2 hne; dsimp only [N0] at h1 h2
      have hdisj_xu : ∀ x ∈ W5, ∀ u ∈ U5, Disjoint ({vout, x} : Finset (Fin 13)) {u, z u} := fun x hx u hu => by
        have huP : u ∈ P := (mem_filter.mp (mem_inter.mp hu).2).1
        have huv_out : vout ≠ u := fun h => by have := hdP2 u (mem_inter.mp hu).2; rw [← h, hdo] at this; omega
        have hzuQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u hu).1).1
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        simp only [mem_insert, mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact huv_out h
        · exact disjoint_left.mp hPQ_disj hvoutP (h ▸ hzuQ)
        · rcases mem_insert.mp hx with rfl | hxQ4
          · have := hdP2 u (mem_inter.mp hu).2; rw [← h, hdi] at this; omega
          · exact disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).1 (h ▸ huP)
        · rcases mem_insert.mp hx with rfl | hxQ4
          · exact disjoint_left.mp hPQ_disj hvinP (h ▸ hzuQ)
          · exact (mem_sdiff.mp hxQ4).2 (mem_image.mpr ⟨u, hu, h.symm⟩)
      rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
      · obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1'; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp h2'
        have hx12 : x1 ≠ x2 := fun h => hne (by rw [h])
        exact absurd ((mem_filter.mp hx1).2.trans (mem_filter.mp hx2).2.symm)
          (hψ_inj x1 (mem_filter.mp hx1).1 x2 (mem_filter.mp hx2).1 hx12)
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1'; obtain ⟨u, hu, rfl⟩ := mem_image.mp h2'
        exact hdisj_xu x (mem_filter.mp hx).1 u (mem_filter.mp hu).1
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1'; obtain ⟨x, hx, rfl⟩ := mem_image.mp h2'
        exact (hdisj_xu x (mem_filter.mp hx).1 u (mem_filter.mp hu).1).symm
      · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1'; obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2'
        have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
        have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
        have hu1P : u1 ∈ P := (mem_filter.mp (mem_inter.mp (mem_filter.mp hu1).1).2).1
        have hu2P : u2 ∈ P := (mem_filter.mp (mem_inter.mp (mem_filter.mp hu2).1).2).1
        have hz1Q : z u1 ∈ Q := (mem_sdiff.mp (hz_spec u1 (mem_filter.mp hu1).1).1).1
        have hz2Q : z u2 ∈ Q := (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        simp only [mem_insert, mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact hu12 h
        · exact disjoint_left.mp hPQ_disj hu1P (h ▸ hz2Q)
        · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ hu2P)
        · exact hz12 h
    · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
        have hxm := hψ_mem x (mem_filter.mp hx).1
        rw [← (mem_filter.mp hx).2]
        refine disjoint_left.mpr fun w hw hS' => ?_
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | hwx
        · exact (mem_erase.mp (mem_filter.mp hxm).1).1 ((hvout_S _).mp hS')
        · exact (mem_filter.mp hxm).2 (hwx ▸ hS')
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
        rw [← (mem_filter.mp hu).2]
        refine disjoint_left.mpr fun w hw hS' => ?_
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hwu | hwz
        · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.1 (hwu ▸ hS')
        · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.2 (hwz ▸ hS')
    · intro c e he hsub; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; exact (mem_erase.mp (hsub (mem_insert_self _ _))).1 rfl
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
        exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (hsub (mem_insert_of_mem (mem_singleton_self _))))
          (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
    · intro v hvP'
      have hvP : v ∈ P := mem_of_mem_erase hvP'
      have hvo : v ≠ vout := (mem_erase.mp hvP').1
      by_cases hvi : v = vin
      · subst v
        have h1 : ((univ.filter fun c : Fin 7 => vin ∈ S c).erase cout).card ≤ 1 :=
          card_erase_le.trans (by rw [hv_colors_card vin, hdi])
        have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, vin ∈ e) ⊆ {ψ vin} := by
          intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
          dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | rfl
            · exact absurd h.symm hne_oi
            · exact mem_singleton.mpr (mem_filter.mp hx).2.symm
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | h
            · have := hdP2 u (mem_inter.mp (mem_filter.mp hu).1).2; rw [← h, hdi] at this; omega
            · exact absurd hvinP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
        have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · by_cases hv5 : v ∈ S cout
        · have hvU5 : v ∈ U5 := hU5_eq ▸ mem_inter.mpr ⟨hv5, hvP'⟩
          have hcout_in : cout ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ _, hv5⟩
          have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase cout).card = 1 := by
            rw [card_erase_of_mem hcout_in, hv_colors_card v, hP2d v hvP hvo hvi]
          have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
            intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | rfl
              · exact absurd h hvo
              · rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hxQ4
                · exact absurd rfl hvi
                · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).1)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
              · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
          have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
        · have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase cout).card ≤ 2 :=
            card_erase_le.trans (by rw [hv_colors_card v, hP2d v hvP hvo hvi])
          have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | rfl
              · exact hvo h
              · rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hxQ4
                · exact hvi rfl
                · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).1
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact hv5 (mem_inter.mp (mem_filter.mp hu).1).1
              · exact disjoint_left.mp hPQ_disj hvP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
          rw [hemp, card_empty]; omega
    · intro u hu; have huU5 : u ∈ U5 := hU5_eq ▸ hu
      exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨huU5, rfl⟩, rfl⟩), mem_insert_self _ _⟩
    · intro _
      exact ⟨ψ vin, {vout, vin}, mem_union_left _ (mem_image.mpr ⟨vin, mem_filter.mpr ⟨mem_insert_self _ _, rfl⟩, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩
    · intro cyc _
      let ji := cyc.symm ⟨vin, mem_erase.mpr ⟨hne_oi.symm, hvinP⟩⟩
      have hjiv : (cyc ji).1 = vin := by dsimp [ji]; rw [Equiv.apply_symm_apply]
      let jiprev : Fin 6 := ⟨(ji.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
      have hjiprev_nxt : (⟨(jiprev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ji := Fin.ext (by dsimp [jiprev]; omega)
      let Fw : Finset (Fin 13) := S cout ∪ {(cyc ⟨(ji.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1, (cyc jiprev).1}
      have hw_pos : 0 < ((univ \ Tin.1) \ Fw).card := by
        have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) Tin.1
        rw [univ_inter, card_univ, Fintype.card_fin, h3_L3 Tin.1 Tin.2] at h1
        have hF5 : Fw.card ≤ 5 := (card_union_le _ _).trans (by rw [hScout]; exact Nat.add_le_add_left card_le_two 3)
        have h2 := card_sdiff_add_card_inter (univ \ Tin.1) Fw
        have hin : ((univ \ Tin.1) ∩ Fw).card ≤ Fw.card := card_le_card inter_subset_right
        omega
      obtain ⟨w5, hw5⟩ := card_pos.mp hw_pos
      obtain ⟨hw5_T', hw5_notF⟩ := mem_sdiff.mp hw5
      have hw5_notT : w5 ∉ Tin.1 := (mem_sdiff.mp hw5_T').2
      have hw5_ne_vin : w5 ≠ vin := fun h => hw5_notT (h ▸ hvin_T)
      have hw5_not_out : w5 ∉ S cout := fun h => hw5_notF (mem_union_left _ h)
      have hw5_ne_vout : w5 ≠ vout := fun h => hw5_not_out (h ▸ hSTout.symm ▸ hvout_T)
      have hw5_ne_nxt : w5 ≠ (cyc ⟨(ji.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1 := fun h => hw5_notF (mem_union_right _ (mem_insert.mpr (Or.inl h)))
      have hw5_ne_prev : w5 ≠ (cyc jiprev).1 := fun h => hw5_notF (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h)))
      refine ⟨{{vin, w5}}, singleton_subset_iff.mpr (hvin_G2 w5 hw5_notT), ?_, ?_, ?_, ?_, ?_⟩
      · intro e1 h1 e2 h2 hne; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne
      · intro e he; rw [mem_singleton.mp he]
        refine disjoint_left.mpr fun x hx hS' => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hvin_not_out hS'; exact hw5_not_out hS'
      · intro e he i heq; rw [mem_singleton.mp he] at heq
        have hvi_in : vin ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        have hw_in : w5 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hvi_in hw_in
        have hinj : ∀ a b : Fin 6, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
        rcases hvi_in with h1 | h1
        · have hi : i = ji := hinj i ji (h1.symm.trans hjiv.symm)
          rw [hi] at hw_in; rcases hw_in with h2 | h2; exact hw5_ne_vin (h2.trans hjiv); exact hw5_ne_nxt h2
        · have hn : (⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ⟨(jiprev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
            hinj _ _ (h1.symm.trans (hjiprev_nxt ▸ hjiv).symm)
          have hi : i = jiprev := Fin.ext (by have := congrArg Fin.val hn; dsimp at this; omega)
          rw [hi, hjiprev_nxt, hjiv] at hw_in; rcases hw_in with h2 | h2; exact hw5_ne_prev h2; exact hw5_ne_vin h2
      · intro _
        refine ⟨{vin, w5}, mem_singleton_self _, mem_insert_self _ _, fun c hc => ?_⟩
        dsimp only [N0] at hc; rcases mem_union.mp hc with h1 | h2
        · obtain ⟨_, _, heq⟩ := mem_image.mp h1
          have hvo_in : vout ∈ ({vin, w5} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hvo_in
          rcases hvo_in with h | h; exact hne_oi h; exact hw5_ne_vout h.symm
        · obtain ⟨u, hu, heq⟩ := mem_image.mp h2
          have hu_in : u ∈ ({vin, w5} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hu_in
          rcases hu_in with h | h
          · exact hvin_not_out (h ▸ (mem_inter.mp (mem_filter.mp hu).1).1)
          · exact hw5_not_out (h ▸ (mem_inter.mp (mem_filter.mp hu).1).1)
      · rw [if_neg hne_oi.symm]
        have h5le : 5 ≤ W5.card := le_of_eq hW5_card.symm
        refine h5le.trans (card_le_card_of_injOn (fun x => ({vout, x} : Finset (Fin 13))) ?_ ?_)
        · intro x hx
          have hxG2 : {vout, x} ∈ G2 := by
            rcases mem_insert.mp hx with rfl | hxQ4
            · exact hvout_G2 x hvin_not_Tout
            · exact hvout_G2 x (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).2
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxG2, mem_insert_self _ _⟩,
            mem_union_left _ (mem_biUnion.mpr ⟨ψ x, mem_univ _, mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)⟩)⟩
        · intro x1 hx1 x2 hx2 hEq; dsimp only at hEq
          have hx1ne : x1 ≠ vout := by
            rcases mem_insert.mp hx1 with rfl | hxQ4
            · exact hne_oi.symm
            · exact fun h => disjoint_left.mp hPQ_disj hvoutP (h ▸ (mem_sdiff.mp (mem_sdiff.mp hxQ4).1).1)
          have hx1in : x1 ∈ ({vout, x2} : Finset (Fin 13)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hx1in
          exact hx1in.resolve_left hx1ne
  have hc1_3 : (S c1).card = 3 := by rcases hb1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [rw [h1]; rw [h1]] <;> [exact hS5_card; exact hS6_card]
  have hc2_3 : (S c2).card = 3 := by rcases hb1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [rw [h2]; rw [h2]] <;> [exact hS6_card; exact hS5_card]
  have hc12_ne : c1 ≠ c2 := by rcases hb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
  have hST1 : S c1 = T1.1 := by
    obtain ⟨A, _, hAeq⟩ := hcol_card3 c1 hc1_3
    have hv1A : v1 ∈ A.1 := hAeq ▸ (hv1_S_iff c1).mpr rfl
    exact hAeq.trans (mem_singleton.mp (hT1_eq ▸ mem_filter.mpr ⟨A.2, hv1A⟩))
  have hST2 : S c2 = T2.1 := by
    obtain ⟨A, _, hAeq⟩ := hcol_card3 c2 hc2_3
    have hv2A : v2 ∈ A.1 := hAeq ▸ (hv2_S_iff c2).mpr rfl
    exact hAeq.trans (mem_singleton.mp (hT2_eq ▸ mem_filter.mpr ⟨A.2, hv2A⟩))
  have hclose_pos : ∀ (vout vin : Fin 13) (cout cin : Fin 7) (Tout Tin : ↑L3),
      vout ∈ P → vin ∈ P → vout ≠ vin → d3 vout = 1 → d3 vin = 1 →
      (∀ v ∈ P, v ≠ vout → v ≠ vin → d3 v = 2) →
      (S cout).card = 3 → (S cin).card = 3 → cout ≠ cin →
      S cout = Tout.1 → S cin = Tin.1 → vout ∈ Tout.1 → vin ∈ Tin.1 →
      (∀ c : Fin 7, vout ∈ S c ↔ c = cout) → (∀ c : Fin 7, vin ∈ S c ↔ c = cin) →
      (∀ x : Fin 13, x ∉ Tout.1 → {vout, x} ∈ G2) → (∀ x : Fin 13, x ∉ Tin.1 → {vin, x} ∈ G2) →
      1 ≤ (S cout ∩ P2).card → False := by
    intro vout vin cout cin Tout Tin hvoutP hvinP hne_oi hdo hdi hP2d hScout hScin hne_c
      hSTout hSTin hvout_T hvin_T hvout_S hvin_S hvout_G2 hvin_G2 hw_ge1
    have hvin_not_Tout : vin ∉ Tout.1 := fun h => hne_c ((hvin_S cout).mp (hSTout.symm ▸ h))
    have hS_P_eq : S cout ∩ P = insert vout (S cout ∩ P2) := by
      ext x; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hx5, hxP⟩
        by_cases hxo : x = vout
        · exact Or.inl hxo
        · have hxi : x ≠ vin := fun h => hvin_not_Tout (hSTout ▸ h ▸ hx5)
          exact Or.inr ⟨hx5, mem_filter.mpr ⟨hxP, hP2d x hxP hxo hxi⟩⟩
      · rintro (rfl | ⟨hx5, hxP2⟩)
        · exact ⟨hSTout.symm ▸ hvout_T, hvoutP⟩
        · exact ⟨hx5, (mem_filter.mp hxP2).1⟩
    have hvout_notP2 : vout ∉ S cout ∩ P2 := fun h => by have := hdP2 vout (mem_inter.mp h).2; omega
    have hSP_card : (S cout ∩ P).card = 1 + (S cout ∩ P2).card := by
      rw [hS_P_eq, card_insert_of_notMem hvout_notP2]; omega
    have hTQ_card : (Tout.1 ∩ Q).card = 2 - (S cout ∩ P2).card := by
      have h := card_union_of_disjoint (s := Tout.1 ∩ P) (t := Tout.1 ∩ Q)
        (hPQ_disj.mono inter_subset_right inter_subset_right)
      rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 Tout.1 Tout.2] at h
      have hTP : (Tout.1 ∩ P).card = 1 + (S cout ∩ P2).card := by rw [← hSTout, hSP_card]
      omega
    have hQT_card : (Q \ Tout.1).card = 4 + (S cout ∩ P2).card := by
      have h := card_sdiff_add_card_inter Q Tout.1
      have hw2 : (S cout ∩ P2).card ≤ 2 := by
        have hle3 := card_le_card (inter_subset_left (s₁ := S cout) (s₂ := P)); omega
      rw [inter_comm, hTQ_card, hQ6] at h; omega
    have hw_le2 : (S cout ∩ P2).card ≤ 2 := by
      have hle3 := card_le_card (inter_subset_left (s₁ := S cout) (s₂ := P)); omega
    by_cases hw1 : (S cout ∩ P2).card = 1
    · obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hw1
      have hu1_mem : u1 ∈ S cout ∩ P2 := by rw [hu1eq]; exact mem_singleton_self _
      have hnbrs : 3 ≤ (Q.filter fun q => {u1, q} ∈ G2).card := by
        have := hQ_nbrs_u cout hScout u1 hu1_mem; omega
      obtain ⟨za, hza, zb, hzb, hzab⟩ := one_lt_card.mp (by omega : 1 < (Q.filter fun q => {u1, q} ∈ G2).card)
      have hnotT : ∀ q, q ∈ Q.filter (fun q => {u1, q} ∈ G2) → q ∈ Q \ Tout.1 := fun q hq => by
        obtain ⟨hqQ, hG2⟩ := mem_filter.mp hq
        have huq : u1 ≠ q := fun h => disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp hu1_mem).2).1 (h ▸ hqQ)
        exact mem_sdiff.mpr ⟨hqQ, fun hqT => ((hG2_iff u1 q huq).mp hG2) Tout.1 Tout.2 ⟨hSTout ▸ (mem_inter.mp hu1_mem).1, hqT⟩⟩
      have hzaQT := hnotT za hza; have hzbQT := hnotT zb hzb
      let Aa := (Q \ Tout.1).erase za; let Ab := (Q \ Tout.1).erase zb
      have hAa4 : Aa.card = 4 := by rw [card_erase_of_mem hzaQT, hQT_card, hw1]
      have hAb4 : Ab.card = 4 := by rw [card_erase_of_mem hzbQT, hQT_card, hw1]
      have hAab_ne : Aa ≠ Ab := fun heq => by dsimp only [Aa, Ab] at heq; exact (mem_erase.mp (heq ▸ mem_erase.mpr ⟨hzab, hzaQT⟩)).1 rfl
      have huniq := h4sub_unique Aa Ab ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans sdiff_subset) hAa4 hAb4 hAab_ne
      have hpick_z : ∃ z0 ∈ Q.filter (fun q => {u1, q} ∈ G2),
          (univ.filter fun c : Fin 7 => (Q \ Tout.1).erase z0 ⊆ S c).card ≤ 2 := by
        by_cases hga : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card ≤ 2
        · exact ⟨za, hza, hga⟩
        · have ha3 : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card = 3 := by have := hno_4col_4 Aa hAa4; omega
          have hb_le2 : (univ.filter fun c : Fin 7 => Ab ⊆ S c).card ≤ 2 := by
            have := hno_4col_4 Ab hAb4; by_contra hgt; exact huniq ⟨ha3, by omega⟩
          exact ⟨zb, hzb, hb_le2⟩
      obtain ⟨z0, hz0f, hz0good⟩ := hpick_z
      obtain ⟨cz0, hcz0_ne, hu1_not, hz0_not⟩ := hex_col_uz cout u1 hu1_mem z0 (mem_filter.mp hz0f).1 (mem_filter.mp hz0f).2
      have hEqQ4 : (Q \ Tout.1) \ (S cout ∩ P2).image (fun _ => z0) = (Q \ Tout.1).erase z0 := by
        rw [hu1eq, image_singleton, sdiff_singleton_eq_erase]
      exact solve_b1 vout vin cout cin Tout Tin (fun _ => z0) (fun _ => cz0)
        hvoutP hvinP hne_oi hdo hdi hP2d hScout hScin hne_c hSTout hSTin hvout_T hvin_T hvout_S hvin_S hvout_G2 hvin_G2
        (fun u hu => by
          rw [hu1eq, mem_singleton] at hu; subst hu
          exact ⟨hnotT z0 hz0f, (mem_filter.mp hz0f).2, hcz0_ne, hu1_not, hz0_not⟩)
        (fun u1' h1 u2' h2 hne => by rw [hu1eq, mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne)
        (by rw [hEqQ4, card_erase_of_mem (hnotT z0 hz0f), hQT_card, hw1])
        (by rw [hEqQ4]; exact hz0good)
    · have hw2 : (S cout ∩ P2).card = 2 := by omega
      obtain ⟨u1, u2, hu12, hu12eq⟩ := card_eq_two.mp hw2
      have hu1_mem : u1 ∈ S cout ∩ P2 := by rw [hu12eq]; exact mem_insert_self _ _
      have hu2_mem : u2 ∈ S cout ∩ P2 := by rw [hu12eq]; exact mem_insert_of_mem (mem_singleton_self _)
      have hnbrs1 : 4 ≤ (Q.filter fun q => {u1, q} ∈ G2).card := by have := hQ_nbrs_u cout hScout u1 hu1_mem; omega
      have hnbrs2 : 4 ≤ (Q.filter fun q => {u2, q} ∈ G2).card := by have := hQ_nbrs_u cout hScout u2 hu2_mem; omega
      have hQT_eq : Q \ Tout.1 = Q := eq_of_subset_of_card_le sdiff_subset (by rw [hQT_card, hw2, hQ6])
      obtain ⟨z1, hz1f⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => {u1, q} ∈ G2).card)
      have hrem2 : 3 ≤ ((Q.filter fun q => {u2, q} ∈ G2).erase z1).card := by
        by_cases hm : z1 ∈ Q.filter fun q => {u2, q} ∈ G2
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      obtain ⟨z2a, hz2a, z2b, hz2b, hz2ab⟩ := one_lt_card.mp (by omega : 1 < ((Q.filter fun q => {u2, q} ∈ G2).erase z1).card)
      have hz1Q : z1 ∈ Q := (mem_filter.mp hz1f).1
      have hz2aQ : z2a ∈ Q := (mem_filter.mp (mem_of_mem_erase hz2a)).1
      have hz2bQ : z2b ∈ Q := (mem_filter.mp (mem_of_mem_erase hz2b)).1
      have hz2a_ne : z2a ≠ z1 := (mem_erase.mp hz2a).1
      have hz2b_ne : z2b ≠ z1 := (mem_erase.mp hz2b).1
      let Aa := (Q.erase z1).erase z2a; let Ab := (Q.erase z1).erase z2b
      have hAa4 : Aa.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hz2a_ne, hz2aQ⟩), card_erase_of_mem hz1Q, hQ6]
      have hAb4 : Ab.card = 4 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hz2b_ne, hz2bQ⟩), card_erase_of_mem hz1Q, hQ6]
      have hAab_ne : Aa ≠ Ab := fun heq => by
        dsimp only [Aa, Ab] at heq
        exact (mem_erase.mp (heq ▸ mem_erase.mpr ⟨hz2ab, mem_erase.mpr ⟨hz2a_ne, hz2aQ⟩⟩)).1 rfl
      have huniq := h4sub_unique Aa Ab ((erase_subset _ _).trans (erase_subset _ _)) ((erase_subset _ _).trans (erase_subset _ _)) hAa4 hAb4 hAab_ne
      have hpick_z2 : ∃ z2 ∈ (Q.filter fun q => {u2, q} ∈ G2).erase z1,
          (univ.filter fun c : Fin 7 => (Q.erase z1).erase z2 ⊆ S c).card ≤ 2 := by
        by_cases hga : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card ≤ 2
        · exact ⟨z2a, hz2a, hga⟩
        · have ha3 : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card = 3 := by have := hno_4col_4 Aa hAa4; omega
          have hb_le2 : (univ.filter fun c : Fin 7 => Ab ⊆ S c).card ≤ 2 := by
            have := hno_4col_4 Ab hAb4; by_contra hgt; exact huniq ⟨ha3, by omega⟩
          exact ⟨z2b, hz2b, hb_le2⟩
      obtain ⟨z2, hz2er, hz2good⟩ := hpick_z2
      have hz2ne : z2 ≠ z1 := (mem_erase.mp hz2er).1
      have hz2f := mem_of_mem_erase hz2er
      obtain ⟨cz1, hcz1_ne, hu1_not, hz1_not⟩ := hex_col_uz cout u1 hu1_mem z1 hz1Q (mem_filter.mp hz1f).2
      obtain ⟨cz2, hcz2_ne, hu2_not, hz2_not⟩ := hex_col_uz cout u2 hu2_mem z2 (mem_filter.mp hz2f).1 (mem_filter.mp hz2f).2
      let zf (u : Fin 13) : Fin 13 := if u = u1 then z1 else z2
      let czf (u : Fin 13) : Fin 7 := if u = u1 then cz1 else cz2
      have hEqQ4 : (Q \ Tout.1) \ (S cout ∩ P2).image zf = (Q.erase z1).erase z2 := by
        rw [hQT_eq, hu12eq, image_insert, image_singleton]
        dsimp only [zf]; rw [if_pos rfl, if_neg hu12.symm]
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]; tauto
      exact solve_b1 vout vin cout cin Tout Tin zf czf
        hvoutP hvinP hne_oi hdo hdi hP2d hScout hScin hne_c hSTout hSTin hvout_T hvin_T hvout_S hvin_S hvout_G2 hvin_G2
        (fun u hu => by
          rw [hu12eq, mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · dsimp only [zf, czf]; rw [if_pos rfl, if_pos rfl]
            exact ⟨hQT_eq.symm ▸ hz1Q, (mem_filter.mp hz1f).2, hcz1_ne, hu1_not, hz1_not⟩
          · dsimp only [zf, czf]; rw [if_neg hu12.symm, if_neg hu12.symm]
            exact ⟨hQT_eq.symm ▸ (mem_filter.mp hz2f).1, (mem_filter.mp hz2f).2, hcz2_ne, hu2_not, hz2_not⟩)
        (fun a ha b hb hne => by
          rw [hu12eq, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hne
          · dsimp only [zf]; rw [if_pos rfl, if_neg hu12.symm]; exact hz2ne.symm
          · dsimp only [zf]; rw [if_neg hu12.symm, if_pos rfl]; exact hz2ne
          · exact absurd rfl hne)
        (by rw [hEqQ4, card_erase_of_mem (mem_erase.mpr ⟨hz2ne, (mem_filter.mp hz2f).1⟩), card_erase_of_mem hz1Q, hQ6])
        (by rw [hEqQ4]; exact hz2good)
  by_cases hw1 : 1 ≤ (S c1 ∩ P2).card
  · exact hclose_pos v1 v2 c1 c2 T1 T2 hv1P hv2P hv12 hv1_d1 hv2_d1 hP2_d3 hc1_3 hc2_3 hc12_ne
      hST1 hST2 hv1_T1 hv2_T2 hv1_S_iff hv2_S_iff hv1_G2 hv2_G2 hw1
  · by_cases hw2 : 1 ≤ (S c2 ∩ P2).card
    · exact hclose_pos v2 v1 c2 c1 T2 T1 hv2P hv1P hv12.symm hv2_d1 hv1_d1 (fun v hv h2 h1 => hP2_d3 v hv h1 h2)
        hc2_3 hc1_3 hc12_ne.symm hST2 hST1 hv2_T2 hv1_T1 hv2_S_iff hv1_S_iff hv2_G2 hv1_G2 hw2
    · have he1 : S c1 ∩ P2 = ∅ := card_eq_zero.mp (by omega)
      have he2 : S c2 ∩ P2 = ∅ := card_eq_zero.mp (by omega)
      have hT1_P : T1.1 ∩ P = {v1} := by
        ext x; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hxT, hxP⟩
          by_contra hne1
          have hne2 : x ≠ v2 := fun h => hc12_ne ((hv2_S_iff c1).mp (h ▸ hST1.symm ▸ hxT))
          have hxP2 : x ∈ P2 := hP2_eq_er ▸ mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hxP⟩⟩
          exact notMem_empty x (he1 ▸ mem_inter.mpr ⟨hST1.symm ▸ hxT, hxP2⟩)
        · rintro rfl; exact ⟨hv1_T1, hv1P⟩
      have hT2_P : T2.1 ∩ P = {v2} := by
        ext x; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hxT, hxP⟩
          by_contra hne2
          have hne1 : x ≠ v1 := fun h => hc12_ne ((hv1_S_iff c2).mp (h ▸ hST2.symm ▸ hxT)).symm
          have hxP2 : x ∈ P2 := hP2_eq_er ▸ mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hxP⟩⟩
          exact notMem_empty x (he2 ▸ mem_inter.mpr ⟨hST2.symm ▸ hxT, hxP2⟩)
        · rintro rfl; exact ⟨hv2_T2, hv2P⟩
      have hQT1_4 : (Q \ T1.1).card = 4 := by
        have h1 := card_union_of_disjoint (s := T1.1 ∩ P) (t := T1.1 ∩ Q) (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 T1.1 T1.2, hT1_P, card_singleton] at h1
        have h2 := card_sdiff_add_card_inter Q T1.1; rw [inter_comm, hQ6] at h2; omega
      have hQT2_4 : (Q \ T2.1).card = 4 := by
        have h1 := card_union_of_disjoint (s := T2.1 ∩ P) (t := T2.1 ∩ Q) (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 T2.1 T2.2, hT2_P, card_singleton] at h1
        have h2 := card_sdiff_add_card_inter Q T2.1; rw [inter_comm, hQ6] at h2; omega
      have hQT_ne : Q \ T1.1 ≠ Q \ T2.1 := fun heq => by
        have hIQ : T1.1 ∩ Q = T2.1 ∩ Q := by
          ext q; simp only [mem_inter]
          constructor
          · rintro ⟨hq1, hqQ⟩; refine ⟨?_, hqQ⟩
            by_contra hq2; exact (mem_sdiff.mp (heq ▸ mem_sdiff.mpr ⟨hqQ, hq2⟩)).2 hq1
          · rintro ⟨hq2, hqQ⟩; refine ⟨?_, hqQ⟩
            by_contra hq1; exact (mem_sdiff.mp (heq.symm ▸ mem_sdiff.mpr ⟨hqQ, hq1⟩)).2 hq2
        have hT12_ne : T1.1 ≠ T2.1 := fun h => hc12_ne (congrArg c3 (Subtype.ext h))
        have hsub : T1.1 ∩ Q ⊆ T1.1 ∩ T2.1 := fun q hq => mem_inter.mpr ⟨(mem_inter.mp hq).1, (mem_inter.mp (hIQ ▸ hq)).1⟩
        have h2 := card_le_card hsub
        have h1 := hlin T1.1 (mem_filter.mp T1.2).1 T2.1 (mem_filter.mp T2.2).1 hT12_ne
        have hT1Q2 : (T1.1 ∩ Q).card = 2 := by
          have h := card_sdiff_add_card_inter Q T1.1; rw [inter_comm, hQT1_4, hQ6] at h; omega
        omega
      have huniq := h4sub_unique (Q \ T1.1) (Q \ T2.1) sdiff_subset sdiff_subset hQT1_4 hQT2_4 hQT_ne
      by_cases hg1 : (univ.filter fun c : Fin 7 => Q \ T1.1 ⊆ S c).card ≤ 2
      · exact solve_b1 v1 v2 c1 c2 T1 T2 (fun _ => 0) (fun _ => 0)
          hv1P hv2P hv12 hv1_d1 hv2_d1 hP2_d3 hc1_3 hc2_3 hc12_ne hST1 hST2 hv1_T1 hv2_T2 hv1_S_iff hv2_S_iff hv1_G2 hv2_G2
          (by simp [he1]) (by simp [he1]) (by rw [he1, image_empty, sdiff_empty, hQT1_4])
          (by rw [he1, image_empty, sdiff_empty]; exact hg1)
      · have h13 : (univ.filter fun c : Fin 7 => Q \ T1.1 ⊆ S c).card = 3 := by have := hno_4col_4 (Q \ T1.1) hQT1_4; omega
        have hg2 : (univ.filter fun c : Fin 7 => Q \ T2.1 ⊆ S c).card ≤ 2 := by
          have := hno_4col_4 (Q \ T2.1) hQT2_4; by_contra hgt; exact huniq ⟨h13, by omega⟩
        exact solve_b1 v2 v1 c2 c1 T2 T1 (fun _ => 0) (fun _ => 0)
          hv2P hv1P hv12.symm hv2_d1 hv1_d1 (fun v hv h2 h1 => hP2_d3 v hv h1 h2)
          hc2_3 hc1_3 hc12_ne.symm hST2 hST1 hv2_T2 hv1_T1 hv2_S_iff hv1_S_iff hv2_G2 hv1_G2
          (by simp [he2]) (by simp [he2]) (by rw [he2, image_empty, sdiff_empty, hQT2_4])
          (by rw [he2, image_empty, sdiff_empty]; exact hg2)

set_option maxHeartbeats 1600000 in
private lemma h4b_branch2a :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      let P2 := P.filter fun v => d3 v = 2
      ∀ (v1 v2 : Fin 13) (T1 T2 : ↑L3),
      let c1 := c3 T1
      let c2 := c3 T2
      H4bCtx L M L3 d3 P Q G2 c3 S P2 v1 v2 T1 T2 c1 c2 →
      ∀ (c5 : Fin 7) (A5 : ↑L3),
      let S5P2 := S c5 ∩ P2
      let C5 : Finset (Fin 7) := (univ.erase c5).erase c1
      (S c5).card = 3 → v1 ∉ S c5 → v2 ∉ S c5 → c3 A5 = c5 → S c5 = A5.1 →
      c1 ≠ c5 → c2 ≠ c5 → S c5 ∩ P = S c5 ∩ P2 → C5.card = 5 → (S c5 ∩ Q).card = 3 - S5P2.card →
      v2 ∉ T1.1 → False := by
  intro L M L3 d3 P Q G2 c3 S ctx P2 v1 v2 T1 T2 c1 c2 bctx c5 A5 S5P2 C5
    hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hC5_card hS5Q_card hv2T1
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  obtain ⟨hP2_def, hc1_def, hc2_def, hP2_card, hv12, hv1P, hv2P, hv1_d1, hv2_d1,
    hdP2, hP2_eq_er, hP2_d3, hT1_eq, hT2_eq, hv1_T1, hv2_T2, hv1_S_iff, hv2_S_iff,
    hv1_G2, hv2_G2, hS5_card, hS6_card, hex_col_uz, hQ_nbrs_u, hex_col_q_avoid2⟩ := bctx
  -- BRANCH 2a: v2 ∉ T1.1 ({v1, v2} ∈ G2)!
  let Ubad := S5P2.filter fun u => u ∈ T1.1
  let Uadj := insert v2 (S5P2 \ T1.1)
  have hA5_ne_T1 : A5.1 ≠ T1.1 := fun h => hc1_ne5 ((congrArg c3 (Subtype.ext h)).symm.trans hA5c)
  have hUbad_le1 : Ubad.card ≤ 1 := by
    have hsub : Ubad ⊆ A5.1 ∩ T1.1 := fun u hu => mem_inter.mpr ⟨hA5eq ▸ (mem_inter.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩
    exact (card_le_card hsub).trans (hlin A5.1 (mem_filter.mp A5.2).1 T1.1 (mem_filter.mp T1.2).1 hA5_ne_T1)
  have hv2_not_S5 : v2 ∉ S5P2 \ T1.1 := fun h => hv2_not5 (mem_inter.mp (mem_sdiff.mp h).1).1
  have hUadj_card : Uadj.card = S5P2.card - Ubad.card + 1 := by
    have hsd := card_sdiff_add_card_inter S5P2 T1.1
    have hfeq : S5P2 ∩ T1.1 = Ubad := by ext x; simp [Ubad, mem_inter, mem_filter]
    rw [hfeq] at hsd; rw [card_insert_of_notMem hv2_not_S5]; omega
  have hex_zbad : ∃ (z : Fin 13 → Fin 13) (cz : Fin 13 → Fin 7),
      ∀ u ∈ Ubad, z u ∈ Q ∧ z u ∉ S c5 ∧ {u, z u} ∈ G2 ∧ cz u ≠ c5 ∧ u ∉ S (cz u) ∧ z u ∉ S (cz u) := by
    by_cases he : Ubad = ∅
    · exact ⟨fun _ => 0, fun _ => 0, by simp [he]⟩
    · obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.mpr he
      have hu0_S5 : u0 ∈ S5P2 := (mem_filter.mp hu0).1
      have hw_ge1 : 1 ≤ S5P2.card := card_pos.mpr ⟨u0, hu0_S5⟩
      have hnbrs : 2 ≤ (Q.filter fun q => {u0, q} ∈ G2).card := by
        have := hQ_nbrs_u c5 hSc5 u0 hu0_S5; rw [hS5P_eq] at this; dsimp only [S5P2] at hw_ge1; omega
      obtain ⟨z0, hz0⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => {u0, q} ∈ G2).card)
      obtain ⟨hz0Q, hz0G2⟩ := mem_filter.mp hz0
      have hz0_not5 : z0 ∉ S c5 := fun h5 => by
        have hu0z : u0 ≠ z0 := fun h => disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp hu0_S5).2).1 (h ▸ hz0Q)
        exact ((hG2_iff u0 z0 hu0z).mp hz0G2) A5.1 A5.2 ⟨hA5eq ▸ (mem_inter.mp hu0_S5).1, hA5eq ▸ h5⟩
      obtain ⟨cz0, hcz0_ne, hu0_not, hz0_not⟩ := hex_col_uz c5 u0 hu0_S5 z0 hz0Q hz0G2
      have hUbad_eq : Ubad = {u0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu0) (by rw [card_singleton]; exact hUbad_le1)).symm
      exact ⟨fun _ => z0, fun _ => cz0, fun u hu => by rw [hUbad_eq, mem_singleton] at hu; subst hu; exact ⟨hz0Q, hz0_not5, hz0G2, hcz0_ne, hu0_not, hz0_not⟩⟩
  obtain ⟨z, cz, hz_spec⟩ := hex_zbad
  let Qrem := (Q \ T1.1) \ Ubad.image z
  have hTQ_Ubad_le2 : (T1.1 ∩ Q).card + Ubad.card ≤ 2 := by
    have hdisj : Disjoint (T1.1 ∩ Q) Ubad := disjoint_left.mpr fun x h1 h2 =>
      disjoint_right.mp hPQ_disj (mem_inter.mp h1).2 (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).2).1
    have hsub : (T1.1 ∩ Q) ∪ Ubad ⊆ T1.1.erase v1 := union_subset
      (fun x hx => mem_erase.mpr ⟨fun h => disjoint_left.mp hPQ_disj hv1P (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩)
      (fun x hx => mem_erase.mpr ⟨fun h => hv1_not5 (h ▸ (mem_inter.mp (mem_filter.mp hx).1).1), (mem_filter.mp hx).2⟩)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hv1_T1, h3_L3 T1.1 T1.2] at hle; exact hle
  have hQrem_ge4 : 4 ≤ Qrem.card := by
    have h1 := card_sdiff_add_card_inter Q T1.1; rw [inter_comm, hQ6] at h1
    have h2 := card_sdiff_add_card_inter (Q \ T1.1) (Ubad.image z)
    have hin : ((Q \ T1.1) ∩ Ubad.image z).card ≤ Ubad.card := (card_le_card inter_subset_right).trans card_image_le
    dsimp only [Qrem]; omega
  let r := 4 - Uadj.card
  have hhall_Qrem : ∀ A ⊆ Qrem, r ≤ (Qrem \ A).card + (A.biUnion fun q => C5.filter fun c => q ∉ S c).card := by
    intro A hAQr
    have hAQ : A ⊆ Q := fun q hq => (mem_sdiff.mp (mem_sdiff.mp (hAQr hq)).1).1
    have hsd : (Qrem \ A).card + A.card = Qrem.card := by
      have h := card_sdiff_add_card_inter Qrem A; rw [inter_eq_right.mpr hAQr] at h; exact h
    have hbi := hQ_biUnion_card C5 A hAQ; rw [hC5_card] at hbi; rw [hbi]
    have hUadj_ge1 : 1 ≤ Uadj.card := by omega
    by_cases hA_le2 : A.card ≤ 2
    · by_cases hA0 : A.card = 0
      · dsimp only [r]; omega
      · obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < A.card)
        have hle4 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 4 :=
          (card_le_card (s := C5.filter fun c : Fin 7 => A ⊆ S c)
            (t := univ.filter fun c : Fin 7 => q0 ∈ S c)
            fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 hq0⟩).trans
            (by rw [hv_colors_card q0, hdQ4 q0 (hAQ hq0)])
        dsimp only [r]; omega
    · by_cases hA3 : A.card = 3
      · have hle3 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3 :=
          (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (hno_4col_3 A hA3)
        dsimp only [r]; omega
      · by_cases hA4 : A.card = 4
        · have hle3 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3 :=
            (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (hno_4col_4 A hA4)
          by_cases hU2 : 2 ≤ Uadj.card
          · dsimp only [r]; omega
          · by_cases hC_le2 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 2
            · dsimp only [r]; omega
            · have hC3 : (univ.filter fun c : Fin 7 => A ⊆ S c).card = 3 := by
                have hsub : C5.filter (fun c : Fin 7 => A ⊆ S c) ⊆ univ.filter (fun c : Fin 7 => A ⊆ S c) :=
                  fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
                have hge3 : 3 ≤ (univ.filter fun c : Fin 7 => A ⊆ S c).card := (by omega : 3 ≤ (C5.filter fun c : Fin 7 => A ⊆ S c).card).trans (card_le_card hsub)
                exact le_antisymm (hno_4col_4 A hA4) hge3
              have hCeq : C5.filter (fun c : Fin 7 => A ⊆ S c) = univ.filter (fun c : Fin 7 => A ⊆ S c) :=
                eq_of_subset_of_card_le (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩) (by omega)
              have hc5_not : c5 ∉ univ.filter fun c : Fin 7 => A ⊆ S c := fun h => by
                have := hCeq ▸ h; exact (mem_erase.mp (mem_erase.mp (mem_filter.mp this).1).2).1 rfl
              have hA5_inter_le1 : (A5.1 ∩ A).card ≤ 1 :=
                h3col_4_out_le1 A hA4 hC3 A5 (hA5c.symm ▸ hc5_not)
              have hS5_out_ge : (S c5 ∩ Q).card - 1 ≤ ((S c5 ∩ Q) \ A).card := by
                have h := card_sdiff_add_card_inter (S c5 ∩ Q) A
                have hin : ((S c5 ∩ Q) ∩ A).card ≤ (A5.1 ∩ A).card :=
                  card_le_card fun x hx => mem_inter.mpr ⟨hA5eq ▸ (mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
                omega
              have hQr_diff_pos : 1 ≤ (Qrem \ A).card := by
                by_cases hub0 : Ubad.card = 0
                · have hw0 : S5P2.card = 0 := by omega
                  have hS5Q3 : (S c5 ∩ Q).card = 3 := by omega
                  have hUbad_emp : Ubad = ∅ := card_eq_zero.mp hub0
                  have hsub : ((S c5 ∩ Q) \ A) \ T1.1 ⊆ Qrem \ A := fun q hq => by
                    obtain ⟨hq1, hqT⟩ := mem_sdiff.mp hq
                    obtain ⟨hq5Q, hqA⟩ := mem_sdiff.mp hq1
                    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hq5Q).2, hqT⟩, by rw [hUbad_emp, image_empty]; exact notMem_empty _⟩, hqA⟩
                  have hT1_inter_le1 : (((S c5 ∩ Q) \ A) ∩ T1.1).card ≤ 1 :=
                    (card_le_card fun x hx => mem_inter.mpr ⟨hA5eq ▸ (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_inter.mp hx).2⟩).trans
                      (hlin A5.1 (mem_filter.mp A5.2).1 T1.1 (mem_filter.mp T1.2).1 hA5_ne_T1)
                  have hsd' := card_sdiff_add_card_inter ((S c5 ∩ Q) \ A) T1.1
                  have h1 := card_le_card hsub; omega
                · have hub1 : Ubad.card = 1 := by omega
                  have hle_ub : Ubad.card ≤ S5P2.card := card_le_card (filter_subset _ _)
                  have hw1 : S5P2.card = 1 := by omega
                  have hS5Q2 : (S c5 ∩ Q).card = 2 := by omega
                  obtain ⟨u0, hu0eq⟩ := card_eq_one.mp hub1
                  have hu0m : u0 ∈ Ubad := by rw [hu0eq]; exact mem_singleton_self _
                  have hu0_A5T1 : u0 ∈ A5.1 ∩ T1.1 := mem_inter.mpr ⟨hA5eq ▸ (mem_inter.mp (mem_filter.mp hu0m).1).1, (mem_filter.mp hu0m).2⟩
                  have hsub : (S c5 ∩ Q) \ A ⊆ Qrem \ A := fun q hq => by
                    obtain ⟨hq5Q, hqA⟩ := mem_sdiff.mp hq
                    obtain ⟨hq5, hqQ⟩ := mem_inter.mp hq5Q
                    have hq_notT1 : q ∉ T1.1 := fun hqT1 => by
                      have hu0q : u0 ≠ q := fun h => disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp (mem_filter.mp hu0m).1).2).1 (h ▸ hqQ)
                      have h2 := card_le_card (insert_subset hu0_A5T1 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hA5eq ▸ hq5, hqT1⟩)))
                      rw [card_pair hu0q] at h2
                      have h1 := hlin A5.1 (mem_filter.mp A5.2).1 T1.1 (mem_filter.mp T1.2).1 hA5_ne_T1; omega
                    have hq_notz : q ∉ Ubad.image z := fun hz => by
                      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz; exact (hz_spec u hu).2.1 hq5
                    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hqQ, hq_notT1⟩, hq_notz⟩, hqA⟩
                  exact (by omega : 1 ≤ ((S c5 ∩ Q) \ A).card).trans (card_le_card hsub)
              dsimp only [r]; omega
        · by_cases hA5 : A.card = 5
          · have hle2 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 2 :=
              (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (hno_3col_5 A hA5)
            dsimp only [r]; omega
          · have hA6 : A.card = 6 := by have := (card_le_card hAQ).trans (le_of_eq hQ6); omega
            have hAeq : A = Q := eq_of_subset_of_card_le hAQ (by omega)
            have hle1 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 1 :=
              (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, hAeq ▸ (mem_filter.mp hc).2⟩).trans hno_2col_6
            dsimp only [r]; omega
  obtain ⟨Qm, φm, hQm_sub, hQm_card, hφm_mem, hφm_inj⟩ :=
    hall_defect Qrem (fun q => C5.filter fun c => q ∉ S c) r hhall_Qrem
  have hUadj_le4 : Uadj.card ≤ 4 := by
    have hle3 : S5P2.card ≤ 3 := (card_le_card (inter_subset_left (s₁ := S c5) (s₂ := P2))).trans (le_of_eq hSc5)
    omega
  have hUQm_disj : Disjoint Uadj Qm := disjoint_left.mpr fun x h1 h2 => by
    have hxQ : x ∈ Q := (mem_sdiff.mp (mem_sdiff.mp (hQm_sub h2)).1).1
    rcases mem_insert.mp h1 with rfl | hxS
    · exact disjoint_left.mp hPQ_disj hv2P hxQ
    · exact disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hxS).1).2).1 hxQ
  let W4 := Uadj ∪ Qm
  have hW4_card : W4.card = 4 := by rw [card_union_of_disjoint hUQm_disj, hQm_card]; dsimp only [r]; omega
  let tW4 (x : Fin 13) : Finset (Fin 7) := C5.filter fun c => x ∉ S c
  have hhall_W4 : ∀ A ⊆ W4, 4 ≤ (W4 \ A).card + (A.biUnion tW4).card := by
    intro A hAW
    have hsd : (W4 \ A).card + A.card = 4 := by
      have h := card_sdiff_add_card_inter W4 A; rw [inter_eq_right.mpr hAW, hW4_card] at h; exact h
    by_cases hexU : (A ∩ Uadj).Nonempty
    · obtain ⟨u, hu⟩ := hexU; obtain ⟨huA, huU⟩ := mem_inter.mp hu
      have h4le : 4 ≤ (tW4 u).card := by
        have hle1 : (C5.filter fun c : Fin 7 => u ∈ S c).card ≤ 1 := by
          rcases mem_insert.mp huU with rfl | huS
          · exact (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans
              (by rw [hv_colors_card u, hv2_d1])
          · have hu5 := (mem_inter.mp (mem_sdiff.mp huS).1).1
            have huP2 := (mem_inter.mp (mem_sdiff.mp huS).1).2
            have hsub : C5.filter (fun c : Fin 7 => u ∈ S c) ⊆ (univ.filter fun c : Fin 7 => u ∈ S c).erase c5 :=
              fun c hc => mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hc).1).2).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩⟩
            have h5in : c5 ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, hu5⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem h5in, hv_colors_card u, hdP2 u huP2])
        have hsp := card_filter_add_card_filter_not (s := C5) (p := fun c => u ∈ S c)
        rw [hC5_card] at hsp; dsimp only [tW4]; omega
      have := h4le.trans (card_le_card (subset_biUnion_of_mem tW4 huA)); omega
    · have hAQm : A ⊆ Qm := fun x hx => (mem_union.mp (hAW hx)).resolve_left (fun hu => hexU ⟨x, mem_inter.mpr ⟨hx, hu⟩⟩)
      have hinj : A.card ≤ (A.biUnion tW4).card :=
        card_le_card_of_injOn φm (fun q hq => mem_biUnion.mpr ⟨q, hq, hφm_mem q (hAQm hq)⟩)
          (fun q1 h1 q2 h2 h => by by_contra hne; exact hφm_inj q1 (hAQm h1) q2 (hAQm h2) hne h)
      omega
  obtain ⟨W4', ψ, hW4'sub, hW4'4, hψ_mem, hψ_inj⟩ := hall_defect W4 tW4 4 hhall_W4
  have hW4'eq : W4' = W4 := eq_of_subset_of_card_le hW4'sub (by omega)
  subst hW4'eq
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    ((W4.filter fun x => ψ x = c).image fun x => {v1, x}) ∪
    ((Ubad.filter fun u => cz u = c).image fun u => {u, z u})
  have hS5_er_eq : S c5 ∩ P.erase v1 = S5P2 := by
    ext u; simp only [S5P2, mem_inter, hP2_eq_er, mem_erase]
    constructor
    · rintro ⟨hu5, hne1, huP⟩; exact ⟨hu5, fun h => hv2_not5 (h ▸ hu5), hne1, huP⟩
    · rintro ⟨hu5, _, hne1, huP⟩; exact ⟨hu5, hne1, huP⟩
  refine h4_close_via_C6 L M c3 S ctx0 v1 v2 c5 N0 hv1P hv2P hSc5 hv2_not5 hP2_d3
    (fun h => absurd h.symm hv12) (fun _ => ⟨hv1_d1, hv2_d1⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [N0]; rw [union_eq_empty]
    constructor
    · rw [image_eq_empty, filter_eq_empty_iff]; intro x hx; exact (mem_erase.mp (mem_erase.mp (mem_filter.mp (hψ_mem x hx)).1).2).1
    · rw [image_eq_empty, filter_eq_empty_iff]; intro u hu; exact (hz_spec u hu).2.2.2.1
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      rcases mem_union.mp (mem_filter.mp hx).1 with hxU | hxQ
      · rcases mem_insert.mp hxU with rfl | hxS
        · exact hv1_G2 x hv2T1
        · exact hv1_G2 x (mem_sdiff.mp hxS).2
      · exact hv1_G2 x (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; exact (hz_spec u (mem_filter.mp hu).1).2.2.1
  · intro c e1 h1 e2 h2 hne; dsimp only [N0] at h1 h2
    have hdisj_xu : ∀ x ∈ W4, ∀ u ∈ Ubad, Disjoint ({v1, x} : Finset (Fin 13)) {u, z u} := fun x hx u hu => by
      have huP2 := (mem_inter.mp (mem_filter.mp hu).1).2
      have huP : u ∈ P := (mem_filter.mp huP2).1
      have huv1 : v1 ≠ u := fun h => hv1_not5 (h ▸ (mem_inter.mp (mem_filter.mp hu).1).1)
      have hzuQ : z u ∈ Q := (hz_spec u hu).1
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact huv1 h
      · exact disjoint_left.mp hPQ_disj hv1P (h ▸ hzuQ)
      · rcases mem_union.mp hx with hxU | hxQ
        · rcases mem_insert.mp hxU with rfl | hxS
          · exact hv2_not5 (h ▸ (mem_inter.mp (mem_filter.mp hu).1).1)
          · exact (mem_sdiff.mp hxS).2 (h ▸ (mem_filter.mp hu).2)
        · exact disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).1 (h ▸ huP)
      · rcases mem_union.mp hx with hxU | hxQ
        · rcases mem_insert.mp hxU with rfl | hxS
          · exact disjoint_left.mp hPQ_disj hv2P (h ▸ hzuQ)
          · exact disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hxS).1).2).1 (h ▸ hzuQ)
        · exact (mem_sdiff.mp (hQm_sub hxQ)).2 (mem_image.mpr ⟨u, hu, h.symm⟩)
    rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
    · obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1'; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp h2'
      have hx12 : x1 ≠ x2 := fun h => hne (by rw [h])
      exact absurd ((mem_filter.mp hx1).2.trans (mem_filter.mp hx2).2.symm)
        (hψ_inj x1 (mem_filter.mp hx1).1 x2 (mem_filter.mp hx2).1 hx12)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1'; obtain ⟨u, hu, rfl⟩ := mem_image.mp h2'
      exact hdisj_xu x (mem_filter.mp hx).1 u (mem_filter.mp hu).1
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1'; obtain ⟨x, hx, rfl⟩ := mem_image.mp h2'
      exact (hdisj_xu x (mem_filter.mp hx).1 u (mem_filter.mp hu).1).symm
    · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1'; obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2'
      have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
      have h2 := card_le_card (insert_subset (mem_filter.mp hu1).1 (singleton_subset_iff.mpr (mem_filter.mp hu2).1))
      rw [card_pair hu12] at h2; omega
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      have hxm := hψ_mem x (mem_filter.mp hx).1
      rw [← (mem_filter.mp hx).2]
      refine disjoint_left.mpr fun w hw hS' => ?_
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | hwx
      · exact (mem_erase.mp (mem_filter.mp hxm).1).1 ((hv1_S_iff _).mp hS')
      · exact (mem_filter.mp hxm).2 (hwx ▸ hS')
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      rw [← (mem_filter.mp hu).2]
      refine disjoint_left.mpr fun w hw hS' => ?_
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hwu | hwz
      · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.2.1 (hwu ▸ hS')
      · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.2.2 (hwz ▸ hS')
  · intro c e he hsub; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; exact (mem_erase.mp (hsub (mem_insert_self _ _))).1 rfl
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (hsub (mem_insert_of_mem (mem_singleton_self _))))
        (hz_spec u (mem_filter.mp hu).1).1
  · intro v hvP'
    have hvP : v ∈ P := mem_of_mem_erase hvP'
    have hv1ne : v ≠ v1 := (mem_erase.mp hvP').1
    by_cases hv2eq : v = v2
    · subst v
      have h1 : ((univ.filter fun c : Fin 7 => v2 ∈ S c).erase c5).card ≤ 1 :=
        card_erase_le.trans (by rw [hv_colors_card v2, hv2_d1])
      have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v2 ∈ e) ⊆ {ψ v2} := by
        intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
        dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | rfl
          · exact absurd h.symm hv12
          · exact mem_singleton.mpr (mem_filter.mp hx).2.symm
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | h
          · exact absurd (h ▸ (mem_inter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1) hv2_not5
          · exact absurd hv2P (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
      have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · by_cases hv5 : v ∈ S c5
      · have hc5_in : c5 ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ _, hv5⟩
        have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card = 1 := by
          rw [card_erase_of_mem hc5_in, hv_colors_card v, hP2_d3 v hvP hv1ne hv2eq]
        by_cases hvT1 : v ∈ T1.1
        · have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
            intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | rfl
              · exact absurd h hv1ne
              · rcases mem_union.mp (mem_filter.mp hx).1 with hxU | hxQ
                · rcases mem_insert.mp hxU with rfl | hxS
                  · exact absurd rfl hv2eq
                  · exact absurd hvT1 (mem_sdiff.mp hxS).2
                · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).1)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
              · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
          have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
        · have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {ψ v} := by
            intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | rfl
              · exact absurd h hv1ne
              · exact mem_singleton.mpr (mem_filter.mp hx).2.symm
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact absurd (mem_filter.mp (mem_filter.mp hu).1).2 hvT1
              · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
          have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card ≤ 2 :=
          card_erase_le.trans (by rw [hv_colors_card v, hP2_d3 v hvP hv1ne hv2eq])
        have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
          dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | rfl
            · exact hv1ne h
            · rcases mem_union.mp (mem_filter.mp hx).1 with hxU | hxQ
              · rcases mem_insert.mp hxU with rfl | hxS
                · exact hv2eq rfl
                · exact hv5 (mem_inter.mp (mem_sdiff.mp hxS).1).1
              · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).1
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with rfl | h
            · exact hv5 (mem_inter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
            · exact disjoint_left.mp hPQ_disj hvP (h ▸ (hz_spec u (mem_filter.mp hu).1).1)
        rw [hemp, card_empty]; omega
  · intro u hu; have huS5 : u ∈ S5P2 := hS5_er_eq ▸ hu
    by_cases huT1 : u ∈ T1.1
    · exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨huS5, huT1⟩, rfl⟩, rfl⟩), mem_insert_self _ _⟩
    · exact ⟨ψ u, {v1, u}, mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨huS5, huT1⟩)), rfl⟩, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩
  · intro _
    exact ⟨ψ v2, {v1, v2}, mem_union_left _ (mem_image.mpr ⟨v2, mem_filter.mpr ⟨mem_union_left _ (mem_insert_self _ _), rfl⟩, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩
  · intro cyc _
    let Fw1 : Finset (Fin 13) := S c5 ∪ insert v2 Qm
    have hw1_pos : 0 < ((univ \ T1.1) \ Fw1).card := by
      have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) T1.1
      rw [univ_inter, card_univ, Fintype.card_fin, h3_L3 T1.1 T1.2] at h1
      have hQm_le3 : Qm.card ≤ 3 := by rw [hQm_card]; dsimp only [r]; omega
      have hF7 : Fw1.card ≤ 7 := by
        have h1' := card_union_le (S c5) (insert v2 Qm)
        have h2' := card_insert_le v2 Qm
        rw [hSc5] at h1'; dsimp only [Fw1]; omega
      have h2 := card_sdiff_add_card_inter (univ \ T1.1) Fw1
      have hin : ((univ \ T1.1) ∩ Fw1).card ≤ Fw1.card := card_le_card inter_subset_right
      omega
    obtain ⟨w1, hw1⟩ := card_pos.mp hw1_pos
    obtain ⟨hw1_T', hw1_notF⟩ := mem_sdiff.mp hw1
    have hw1_notT1 : w1 ∉ T1.1 := (mem_sdiff.mp hw1_T').2
    have hw1_ne_v1 : w1 ≠ v1 := fun h => hw1_notT1 (h ▸ hv1_T1)
    have hw1_not5 : w1 ∉ S c5 := fun h => hw1_notF (mem_union_left _ h)
    have hw1_ne_v2 : w1 ≠ v2 := fun h => hw1_notF (mem_union_right _ (mem_insert.mpr (Or.inl h)))
    have hw1_notQm : w1 ∉ Qm := fun h => hw1_notF (mem_union_right _ (mem_insert_of_mem h))
    have hw1_notW4 : w1 ∉ W4 := fun h => by
      rcases mem_union.mp h with hU | hQ
      · rcases mem_insert.mp hU with rfl | hS
        · exact hw1_ne_v2 rfl
        · exact hw1_not5 (mem_inter.mp (mem_sdiff.mp hS).1).1
      · exact hw1_notQm hQ
    let j2 := cyc.symm ⟨v2, mem_erase.mpr ⟨hv12.symm, hv2P⟩⟩
    have hj2v : (cyc j2).1 = v2 := by dsimp [j2]; rw [Equiv.apply_symm_apply]
    let j2prev : Fin 6 := ⟨(j2.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
    have hj2prev_nxt : (⟨(j2prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j2 := Fin.ext (by dsimp [j2prev]; omega)
    let Fw2 : Finset (Fin 13) := S c5 ∪ {v1, w1} ∪ {(cyc ⟨(j2.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1, (cyc j2prev).1}
    have hw2_pos : 0 < ((univ \ T2.1) \ Fw2).card := by
      have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) T2.1
      rw [univ_inter, card_univ, Fintype.card_fin, h3_L3 T2.1 T2.2] at h1
      have hF7 : Fw2.card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (by rw [hSc5]; exact Nat.add_le_add_left card_le_two 3)) card_le_two)
      have h2 := card_sdiff_add_card_inter (univ \ T2.1) Fw2
      have hin : ((univ \ T2.1) ∩ Fw2).card ≤ Fw2.card := card_le_card inter_subset_right
      omega
    obtain ⟨w2, hw2⟩ := card_pos.mp hw2_pos
    obtain ⟨hw2_T', hw2_notF⟩ := mem_sdiff.mp hw2
    have hw2_notT2 : w2 ∉ T2.1 := (mem_sdiff.mp hw2_T').2
    have hw2_ne_v2 : w2 ≠ v2 := fun h => hw2_notT2 (h ▸ hv2_T2)
    have hw2_not5 : w2 ∉ S c5 := fun h => hw2_notF (mem_union_left _ (mem_union_left _ h))
    have hw2_ne_v1 : w2 ≠ v1 := fun h => hw2_notF (mem_union_left _ (mem_union_right _ (mem_insert.mpr (Or.inl h))))
    have hw2_ne_w1 : w2 ≠ w1 := fun h => hw2_notF (mem_union_left _ (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h))))
    have hw2_ne_nxt : w2 ≠ (cyc ⟨(j2.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1 := fun h => hw2_notF (mem_union_right _ (mem_insert.mpr (Or.inl h)))
    have hw2_ne_prev : w2 ≠ (cyc j2prev).1 := fun h => hw2_notF (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h)))
    have hdisj_12 : Disjoint ({v1, w1} : Finset (Fin 13)) {v2, w2} := by
      refine disjoint_left.mpr fun x h1 h2 => ?_
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hv12 h
      · exact hw2_ne_v1 h.symm
      · exact hw1_ne_v2 h
      · exact hw2_ne_w1 h.symm
    refine ⟨{{v1, w1}, {v2, w2}}, insert_subset (hv1_G2 w1 hw1_notT1) (singleton_subset_iff.mpr (hv2_G2 w2 hw2_notT2)), ?_, ?_, ?_, ?_, ?_⟩
    · intro e1 h1 e2 h2 hne; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj_12
      · exact hdisj_12.symm
      · exact absurd rfl hne
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hv1_not5 hS'; exact hw1_not5 hS'
      · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hv2_not5 hS'; exact hw2_not5 hS'
    · intro e he i heq; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · have hv1_in : v1 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h
        · exact (mem_erase.mp (cyc i).2).1 h.symm
        · exact (mem_erase.mp (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).2).1 h.symm
      · have hv2_in : v2 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        have hw_in : w2 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hv2_in hw_in
        have hinj : ∀ a b : Fin 6, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
        rcases hv2_in with h1 | h1
        · have hi : i = j2 := hinj i j2 (h1.symm.trans hj2v.symm)
          rw [hi] at hw_in; rcases hw_in with h2 | h2; exact hw2_ne_v2 (h2.trans hj2v); exact hw2_ne_nxt h2
        · have hn : (⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ⟨(j2prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
            hinj _ _ (h1.symm.trans (hj2prev_nxt ▸ hj2v).symm)
          have hi : i = j2prev := Fin.ext (by have := congrArg Fin.val hn; dsimp at this; omega)
          rw [hi, hj2prev_nxt, hj2v] at hw_in; rcases hw_in with h2 | h2; exact hw2_ne_prev h2; exact hw2_ne_v2 h2
    · intro _
      refine ⟨{v2, w2}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, fun c hc => ?_⟩
      dsimp only [N0] at hc; rcases mem_union.mp hc with h1 | h2
      · obtain ⟨_, _, heq⟩ := mem_image.mp h1
        have hv1_in : v1 ∈ ({v2, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h; exact hv12 h; exact hw2_ne_v1 h.symm
      · obtain ⟨u, hu, heq⟩ := mem_image.mp h2
        have hu_in : u ∈ ({v2, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hu_in
        rcases hu_in with h | h
        · exact hv2_not5 (h ▸ (mem_inter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1)
        · exact hw2_not5 (h ▸ (mem_inter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1)
    · rw [if_neg hv12.symm]
      have h5le : 5 ≤ (insert w1 W4).card := by rw [card_insert_of_notMem hw1_notW4, hW4_card]
      refine h5le.trans (card_le_card_of_injOn (fun x => ({v1, x} : Finset (Fin 13))) ?_ ?_)
      · intro x hx; rcases mem_insert.mp hx with rfl | hxW
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv1_G2 x hw1_notT1, mem_insert_self _ _⟩, mem_union_right _ (mem_insert_self _ _)⟩
        · have hxG2 : {v1, x} ∈ G2 := by
            rcases mem_union.mp hxW with hxU | hxQ
            · rcases mem_insert.mp hxU with rfl | hxS; exact hv1_G2 x hv2T1; exact hv1_G2 x (mem_sdiff.mp hxS).2
            · exact hv1_G2 x (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).2
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxG2, mem_insert_self _ _⟩,
            mem_union_left _ (mem_biUnion.mpr ⟨ψ x, mem_univ _, mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, rfl⟩, rfl⟩)⟩)⟩
      · intro x1 hx1 x2 hx2 hEq; dsimp only at hEq
        have hx1ne : x1 ≠ v1 := by
          rcases mem_insert.mp hx1 with rfl | hxW
          · exact hw1_ne_v1
          · rcases mem_union.mp hxW with hxU | hxQ
            · rcases mem_insert.mp hxU with rfl | hxS; exact hv12.symm; exact fun h => (mem_sdiff.mp hxS).2 (h ▸ hv1_T1)
            · exact fun h => disjoint_left.mp hPQ_disj hv1P (h ▸ (mem_sdiff.mp (mem_sdiff.mp (hQm_sub hxQ)).1).1)
        have hx1in : x1 ∈ ({v1, x2} : Finset (Fin 13)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hx1in
        exact hx1in.resolve_left hx1ne

set_option maxHeartbeats 1600000 in
private lemma h4b_branch2bi :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      let P2 := P.filter fun v => d3 v = 2
      ∀ (v1 v2 : Fin 13) (T1 T2 : ↑L3),
      let c1 := c3 T1
      let c2 := c3 T2
      H4bCtx L M L3 d3 P Q G2 c3 S P2 v1 v2 T1 T2 c1 c2 →
      ∀ (c5 : Fin 7) (A5 : ↑L3),
      let S5P2 := S c5 ∩ P2
      let C5 : Finset (Fin 7) := (univ.erase c5).erase c1
      (S c5).card = 3 → v1 ∉ S c5 → v2 ∉ S c5 → c3 A5 = c5 → S c5 = A5.1 →
      c1 ≠ c5 → c2 ≠ c5 → S c5 ∩ P = S c5 ∩ P2 → C5.card = 5 → (S c5 ∩ Q).card = 3 - S5P2.card →
      v2 ∈ T1.1 → T1 = T2 → c1 = c2 → ∀ (x0 : Fin 13), x0 ≠ v2 → x0 ≠ v1 → x0 ∈ T1.1 →
      T1.1 = {v1, v2, x0} → (x0 ∈ Q ∧ 1 ≤ S5P2.card) → False := by
  intro L M L3 d3 P Q G2 c3 S ctx P2 v1 v2 T1 T2 c1 c2 bctx c5 A5 S5P2 C5
    hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hC5_card hS5Q_card
    hv2T1 hT12_eq hc12_eq x0 hx0_ne2 hx0_ne1 hx0_T1 hT1_triple h2bi
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  obtain ⟨hP2_def, hc1_def, hc2_def, hP2_card, hv12, hv1P, hv2P, hv1_d1, hv2_d1,
    hdP2, hP2_eq_er, hP2_d3, hT1_eq, hT2_eq, hv1_T1, hv2_T2, hv1_S_iff, hv2_S_iff,
    hv1_G2, hv2_G2, hS5_card, hS6_card, hex_col_uz, hQ_nbrs_u, hex_col_q_avoid2⟩ := bctx
  obtain ⟨hx0Q, hw_ge1⟩ := h2bi
  have hQT1_eq : Q \ T1.1 = Q.erase x0 := by
    ext q; simp only [mem_sdiff, hT1_triple, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ⟨hqQ, hnot⟩; push Not at hnot; exact ⟨hnot.2.2, hqQ⟩
    · rintro ⟨hne, hqQ⟩; refine ⟨hqQ, ?_⟩; push Not
      exact ⟨fun h => disjoint_left.mp hPQ_disj hv1P (h ▸ hqQ), fun h => disjoint_left.mp hPQ_disj hv2P (h ▸ hqQ), hne⟩
  have hQT1_5 : (Q \ T1.1).card = 5 := by rw [hQT1_eq, card_erase_of_mem hx0Q, hQ6]
  have hfree_ge3 : 3 ≤ ((Q \ T1.1) \ S c5).card := by
    have hsd := card_sdiff_add_card_inter (Q \ T1.1) (S c5)
    have hin : ((Q \ T1.1) ∩ S c5).card ≤ (S c5 ∩ Q).card :=
      card_le_card fun q hq => mem_inter.mpr ⟨(mem_inter.mp hq).2, (mem_sdiff.mp (mem_inter.mp hq).1).1⟩
    omega
  obtain ⟨za, hza, zb, hzb, hzab⟩ := one_lt_card.mp (by omega : 1 < ((Q \ T1.1) \ S c5).card)
  let Aa := (Q \ T1.1).erase za; let Ab := (Q \ T1.1).erase zb
  have hAa4 : Aa.card = 4 := by rw [card_erase_of_mem (mem_sdiff.mp hza).1, hQT1_5]
  have hAb4 : Ab.card = 4 := by rw [card_erase_of_mem (mem_sdiff.mp hzb).1, hQT1_5]
  have hAab_ne : Aa ≠ Ab := fun heq => by dsimp only [Aa, Ab] at heq; exact (mem_erase.mp (heq ▸ mem_erase.mpr ⟨hzab, (mem_sdiff.mp hza).1⟩)).1 rfl
  have huniq := h4sub_unique Aa Ab ((erase_subset _ _).trans sdiff_subset) ((erase_subset _ _).trans sdiff_subset) hAa4 hAb4 hAab_ne
  have hpick_z2 : ∃ z2 ∈ (Q \ T1.1) \ S c5, (univ.filter fun c : Fin 7 => (Q \ T1.1).erase z2 ⊆ S c).card ≤ 2 := by
    by_cases hga : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card ≤ 2
    · exact ⟨za, hza, hga⟩
    · have ha3 : (univ.filter fun c : Fin 7 => Aa ⊆ S c).card = 3 := by have := hno_4col_4 Aa hAa4; omega
      have hb2 : (univ.filter fun c : Fin 7 => Ab ⊆ S c).card ≤ 2 := by
        have := hno_4col_4 Ab hAb4; by_contra hgt; exact huniq ⟨ha3, by omega⟩
      exact ⟨zb, hzb, hb2⟩
  obtain ⟨z2, hz2_mem, hz2_good⟩ := hpick_z2
  obtain ⟨hz2_QT, hz2_not5⟩ := mem_sdiff.mp hz2_mem
  obtain ⟨hz2Q, hz2_notT1⟩ := mem_sdiff.mp hz2_QT
  obtain ⟨cz2, hcz2_ne5, hcz2_ne1, hz2_notcz2⟩ := hex_col_q_avoid2 c5 c1 z2 hz2Q
  let Qrem := (Q \ T1.1).erase z2
  have hQrem4 : Qrem.card = 4 := by rw [card_erase_of_mem hz2_QT, hQT1_5]
  let r := 4 - S5P2.card
  have hhall_Qr : ∀ A ⊆ Qrem, r ≤ (Qrem \ A).card + (A.biUnion fun q => C5.filter fun c => q ∉ S c).card := by
    intro A hAQr
    have hAQ : A ⊆ Q := fun q hq => (mem_sdiff.mp (mem_of_mem_erase (hAQr hq))).1
    have hsd : (Qrem \ A).card + A.card = 4 := by
      have h := card_sdiff_add_card_inter Qrem A; rw [inter_eq_right.mpr hAQr, hQrem4] at h; exact h
    have hbi := hQ_biUnion_card C5 A hAQ; rw [hC5_card] at hbi; rw [hbi]
    have hA_le4 : A.card ≤ 4 := (card_le_card hAQr).trans (le_of_eq hQrem4)
    by_cases hA0 : A.card = 0
    · dsimp only [r]; omega
    · by_cases hA2 : A.card ≤ 2
      · obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < A.card)
        have hle4 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 4 :=
          (card_le_card (s := C5.filter fun c : Fin 7 => A ⊆ S c)
            (t := univ.filter fun c : Fin 7 => q0 ∈ S c)
            fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2 hq0⟩).trans
            (by rw [hv_colors_card q0, hdQ4 q0 (hAQ hq0)])
        dsimp only [r]; omega
      · by_cases hA3 : A.card = 3
        · have hle3 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 3 :=
            (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (hno_4col_3 A hA3)
          dsimp only [r]; omega
        · have hAeq : A = Qrem := eq_of_subset_of_card_le hAQr (by omega)
          have hAeq' : A = (Q \ T1.1).erase z2 := hAeq
          have hle2 : (C5.filter fun c : Fin 7 => A ⊆ S c).card ≤ 2 :=
            (card_le_card (s := C5.filter fun c : Fin 7 => A ⊆ S c)
              (t := univ.filter fun c : Fin 7 => (Q \ T1.1).erase z2 ⊆ S c)
              fun c hc => mem_filter.mpr ⟨mem_univ _, hAeq' ▸ (mem_filter.mp hc).2⟩).trans hz2_good
          dsimp only [r]; omega
  obtain ⟨Qm, φm, hQm_sub, hQm_card, hφm_mem, hφm_inj⟩ :=
    hall_defect Qrem (fun q => C5.filter fun c => q ∉ S c) r hhall_Qr
  have hS5_le3 : S5P2.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5)
  have hS5Qm_disj : Disjoint S5P2 Qm := disjoint_left.mpr fun x h1 h2 =>
    disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp h1).2).1 (mem_sdiff.mp (mem_of_mem_erase (hQm_sub h2))).1
  let W4 := S5P2 ∪ Qm
  have hW4_card : W4.card = 4 := by rw [card_union_of_disjoint hS5Qm_disj, hQm_card]; dsimp only [r]; omega
  let tW4 (x : Fin 13) : Finset (Fin 7) := C5.filter fun c => x ∉ S c
  have hhall_W4 : ∀ A ⊆ W4, 4 ≤ (W4 \ A).card + (A.biUnion tW4).card := by
    intro A hAW
    have hsd : (W4 \ A).card + A.card = 4 := by
      have h := card_sdiff_add_card_inter W4 A; rw [inter_eq_right.mpr hAW, hW4_card] at h; exact h
    by_cases hexU : (A ∩ S5P2).Nonempty
    · obtain ⟨u, hu⟩ := hexU; obtain ⟨huA, huS⟩ := mem_inter.mp hu
      have h4le : 4 ≤ (tW4 u).card := by
        have h5in : c5 ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, (mem_inter.mp huS).1⟩
        have hle1 : (C5.filter fun c : Fin 7 => u ∈ S c).card ≤ 1 :=
          (card_le_card fun c hc => mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hc).1).2).1,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩⟩).trans
            (by rw [card_erase_of_mem h5in, hv_colors_card u, hdP2 u (mem_inter.mp huS).2])
        have hsp := card_filter_add_card_filter_not (s := C5) (p := fun c => u ∈ S c)
        rw [hC5_card] at hsp; dsimp only [tW4]; omega
      have := h4le.trans (card_le_card (subset_biUnion_of_mem tW4 huA)); omega
    · have hAQm : A ⊆ Qm := fun x hx => (mem_union.mp (hAW hx)).resolve_left (fun hu => hexU ⟨x, mem_inter.mpr ⟨hx, hu⟩⟩)
      have hinj : A.card ≤ (A.biUnion tW4).card :=
        card_le_card_of_injOn φm (fun q hq => mem_biUnion.mpr ⟨q, hq, hφm_mem q (hAQm hq)⟩)
          (fun q1 h1 q2 h2 h => by by_contra hne; exact hφm_inj q1 (hAQm h1) q2 (hAQm h2) hne h)
      omega
  obtain ⟨W4', ψ, hW4'sub, hW4'4, hψ_mem, hψ_inj⟩ := hall_defect W4 tW4 4 hhall_W4
  have hW4'eq : W4' = W4 := eq_of_subset_of_card_le hW4'sub (by omega)
  subst hW4'eq
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    ((W4.filter fun x => ψ x = c).image fun x => {v1, x}) ∪
    (if c = cz2 then {{v2, z2}} else ∅)
  have hS5_notT1 : ∀ u ∈ S5P2, u ∉ T1.1 := fun u hu hT => by
    simp only [hT1_triple, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact hv1_not5 (mem_inter.mp hu).1
    · exact hv2_not5 (mem_inter.mp hu).1
    · exact disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp hu).2).1 hx0Q
  have hS5_er_eq : S c5 ∩ P.erase v1 = S5P2 := by
    ext u; simp only [S5P2, mem_inter, hP2_eq_er, mem_erase]
    constructor
    · rintro ⟨hu5, hne1, huP⟩; exact ⟨hu5, fun h => hv2_not5 (h ▸ hu5), hne1, huP⟩
    · rintro ⟨hu5, _, hne1, huP⟩; exact ⟨hu5, hne1, huP⟩
  refine h4_close_via_C6 L M c3 S ctx0 v1 v2 c5 N0 hv1P hv2P hSc5 hv2_not5 hP2_d3
    (fun h => absurd h.symm hv12) (fun _ => ⟨hv1_d1, hv2_d1⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [N0]; rw [if_neg hcz2_ne5.symm, union_empty, image_eq_empty, filter_eq_empty_iff]
    intro x hx; exact (mem_erase.mp (mem_erase.mp (mem_filter.mp (hψ_mem x hx)).1).2).1
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      rcases mem_union.mp (mem_filter.mp hx).1 with hxS | hxQ
      · exact hv1_G2 x (hS5_notT1 x hxS)
      · exact hv1_G2 x (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).2
    · split_ifs at h2; rw [mem_singleton.mp h2]; exact hv2_G2 z2 (hT12_eq ▸ hz2_notT1); exact absurd h2 (notMem_empty _)
  · intro c e1 h1 e2 h2 hne; dsimp only [N0] at h1 h2
    have hdisj_x2 : ∀ x ∈ W4, Disjoint ({v1, x} : Finset (Fin 13)) {v2, z2} := fun x hx => by
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hv12 h
      · exact disjoint_left.mp hPQ_disj hv1P (h ▸ hz2Q)
      · rcases mem_union.mp hx with hxS | hxQ
        · exact hv2_not5 (h ▸ (mem_inter.mp hxS).1)
        · exact disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).1 (h ▸ hv2P)
      · rcases mem_union.mp hx with hxS | hxQ
        · exact disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp hxS).2).1 (h ▸ hz2Q)
        · exact (mem_erase.mp (hQm_sub hxQ)).1 h
    rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
    · obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1'; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp h2'
      have hx12 : x1 ≠ x2 := fun h => hne (by rw [h])
      exact absurd ((mem_filter.mp hx1).2.trans (mem_filter.mp hx2).2.symm)
        (hψ_inj x1 (mem_filter.mp hx1).1 x2 (mem_filter.mp hx2).1 hx12)
    · split_ifs at h2'; obtain ⟨x, hx, rfl⟩ := mem_image.mp h1'; rw [mem_singleton.mp h2']; exact hdisj_x2 x (mem_filter.mp hx).1; exact absurd h2' (notMem_empty _)
    · split_ifs at h1'; obtain ⟨x, hx, rfl⟩ := mem_image.mp h2'; rw [mem_singleton.mp h1']; exact (hdisj_x2 x (mem_filter.mp hx).1).symm; exact absurd h1' (notMem_empty _)
    · split_ifs at h1' h2'; rw [mem_singleton.mp h1', mem_singleton.mp h2'] at hne; exact absurd rfl hne; exact absurd h1' (notMem_empty _)
  · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
      have hxm := hψ_mem x (mem_filter.mp hx).1
      rw [← (mem_filter.mp hx).2]
      refine disjoint_left.mpr fun w hw hS' => ?_
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | hwx
      · exact (mem_erase.mp (mem_filter.mp hxm).1).1 ((hv1_S_iff _).mp hS')
      · exact (mem_filter.mp hxm).2 (hwx ▸ hS')
    · split_ifs at h2 with hcc
      · rw [mem_singleton.mp h2, hcc]
        refine disjoint_left.mpr fun w hw hS' => ?_
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hcz2_ne1 (hc12_eq ▸ (hv2_S_iff cz2).mp hS')
        · exact hz2_notcz2 hS'
      · exact absurd h2 (notMem_empty _)
  · intro c e he hsub; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · obtain ⟨_, _, rfl⟩ := mem_image.mp h1; exact (mem_erase.mp (hsub (mem_insert_self _ _))).1 rfl
    · split_ifs at h2
      · rw [mem_singleton.mp h2] at hsub
        exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (hsub (mem_insert_of_mem (mem_singleton_self _)))) hz2Q
      · exact absurd h2 (notMem_empty _)
  · intro v hvP'
    have hvP : v ∈ P := mem_of_mem_erase hvP'
    have hv1ne : v ≠ v1 := (mem_erase.mp hvP').1
    by_cases hv2eq : v = v2
    · subst v
      have h1 : ((univ.filter fun c : Fin 7 => v2 ∈ S c).erase c5).card ≤ 1 :=
        card_erase_le.trans (by rw [hv_colors_card v2, hv2_d1])
      have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v2 ∈ e) ⊆ {cz2} := by
        intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
        dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | rfl
          · exact absurd h.symm hv12
          · rcases mem_union.mp (mem_filter.mp hx).1 with hxS | hxQ
            · exact absurd (mem_inter.mp hxS).1 hv2_not5
            · exact absurd hv2P (disjoint_right.mp hPQ_disj (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).1)
        · split_ifs at h' with hcc; exact mem_singleton.mpr hcc; exact absurd h' (notMem_empty _)
      have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · by_cases hv5 : v ∈ S c5
      · have hc5_in : c5 ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ _, hv5⟩
        have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card = 1 := by
          rw [card_erase_of_mem hc5_in, hv_colors_card v, hP2_d3 v hvP hv1ne hv2eq]
        have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {ψ v} := by
          intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
          dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | rfl
            · exact absurd h hv1ne
            · exact mem_singleton.mpr (mem_filter.mp hx).2.symm
          · split_ifs at h'
            · rw [mem_singleton.mp h', mem_insert, mem_singleton] at hve
              rcases hve with h | h; exact absurd h hv2eq; exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ hz2Q))
            · exact absurd h' (notMem_empty _)
        have h2 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · have h1 : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card ≤ 2 :=
          card_erase_le.trans (by rw [hv_colors_card v, hP2_d3 v hvP hv1ne hv2eq])
        have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
          dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp h'
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | rfl
            · exact hv1ne h
            · rcases mem_union.mp (mem_filter.mp hx).1 with hxS | hxQ
              · exact hv5 (mem_inter.mp hxS).1
              · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).1
          · split_ifs at h'
            · rw [mem_singleton.mp h', mem_insert, mem_singleton] at hve
              rcases hve with h | h; exact hv2eq h; exact disjoint_left.mp hPQ_disj hvP (h ▸ hz2Q)
            · exact absurd h' (notMem_empty _)
        rw [hemp, card_empty]; omega
  · intro u hu; have huS5 : u ∈ S5P2 := hS5_er_eq ▸ hu
    exact ⟨ψ u, {v1, u}, mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_union_left _ huS5, rfl⟩, rfl⟩), mem_insert_of_mem (mem_singleton_self _)⟩
  · intro _; exact ⟨cz2, {v2, z2}, mem_union_right _ (by rw [if_pos rfl]; exact mem_singleton_self _), mem_insert_self _ _⟩
  · intro cyc _
    let j2 := cyc.symm ⟨v2, mem_erase.mpr ⟨hv12.symm, hv2P⟩⟩
    have hj2v : (cyc j2).1 = v2 := by dsimp [j2]; rw [Equiv.apply_symm_apply]
    let j2prev : Fin 6 := ⟨(j2.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
    have hj2prev_nxt : (⟨(j2prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j2 := Fin.ext (by dsimp [j2prev]; omega)
    let Fw2 : Finset (Fin 13) := S c5 ∪ {z2} ∪ {(cyc ⟨(j2.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1, (cyc j2prev).1}
    have hw2_pos : 0 < ((univ \ T1.1) \ Fw2).card := by
      have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) T1.1
      rw [univ_inter, card_univ, Fintype.card_fin, h3_L3 T1.1 T1.2] at h1
      have hF6 : Fw2.card ≤ 6 := (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (by rw [hSc5, card_singleton])) card_le_two)
      have h2 := card_sdiff_add_card_inter (univ \ T1.1) Fw2
      have hin : ((univ \ T1.1) ∩ Fw2).card ≤ Fw2.card := card_le_card inter_subset_right
      omega
    obtain ⟨w2, hw2⟩ := card_pos.mp hw2_pos
    obtain ⟨hw2_T', hw2_notF⟩ := mem_sdiff.mp hw2
    have hw2_notT1 : w2 ∉ T1.1 := (mem_sdiff.mp hw2_T').2
    have hw2_ne_v1 : w2 ≠ v1 := fun h => hw2_notT1 (h ▸ hv1_T1)
    have hw2_ne_v2 : w2 ≠ v2 := fun h => hw2_notT1 (h ▸ hv2T1)
    have hw2_not5 : w2 ∉ S c5 := fun h => hw2_notF (mem_union_left _ (mem_union_left _ h))
    have hw2_ne_z2 : w2 ≠ z2 := fun h => hw2_notF (mem_union_left _ (mem_union_right _ (mem_singleton.mpr h)))
    have hw2_ne_nxt : w2 ≠ (cyc ⟨(j2.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1 := fun h => hw2_notF (mem_union_right _ (mem_insert.mpr (Or.inl h)))
    have hw2_ne_prev : w2 ≠ (cyc j2prev).1 := fun h => hw2_notF (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h)))
    have hz2_notW4 : z2 ∉ W4 := fun h => by
      rcases mem_union.mp h with hS | hQ
      · exact hz2_not5 (mem_inter.mp hS).1
      · exact (mem_erase.mp (hQm_sub hQ)).1 rfl
    have hdisj_12 : Disjoint ({v1, z2} : Finset (Fin 13)) {v2, w2} := by
      refine disjoint_left.mpr fun x h1 h2 => ?_
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hv12 h
      · exact hw2_ne_v1 h.symm
      · exact disjoint_right.mp hPQ_disj hz2Q (h ▸ hv2P)
      · exact hw2_ne_z2 h.symm
    refine ⟨{{v1, z2}, {v2, w2}}, insert_subset (hv1_G2 z2 hz2_notT1) (singleton_subset_iff.mpr (hv2_G2 w2 (hT12_eq ▸ hw2_notT1))), ?_, ?_, ?_, ?_, ?_⟩
    · intro e1 h1 e2 h2 hne; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj_12
      · exact hdisj_12.symm
      · exact absurd rfl hne
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hv1_not5 hS'; exact hz2_not5 hS'
      · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hv2_not5 hS'; exact hw2_not5 hS'
    · intro e he i heq; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · have hv1_in : v1 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h
        · exact (mem_erase.mp (cyc i).2).1 h.symm
        · exact (mem_erase.mp (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).2).1 h.symm
      · have hv2_in : v2 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        have hw_in : w2 ∈ ({(cyc i).1, (cyc ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩).1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hv2_in hw_in
        have hinj : ∀ a b : Fin 6, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
        rcases hv2_in with h1 | h1
        · have hi : i = j2 := hinj i j2 (h1.symm.trans hj2v.symm)
          rw [hi] at hw_in; rcases hw_in with h2 | h2; exact hw2_ne_v2 (h2.trans hj2v); exact hw2_ne_nxt h2
        · have hn : (⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ⟨(j2prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
            hinj _ _ (h1.symm.trans (hj2prev_nxt ▸ hj2v).symm)
          have hi : i = j2prev := Fin.ext (by have := congrArg Fin.val hn; dsimp at this; omega)
          rw [hi, hj2prev_nxt, hj2v] at hw_in; rcases hw_in with h2 | h2; exact hw2_ne_prev h2; exact hw2_ne_v2 h2
    · intro _
      refine ⟨{v2, w2}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, fun c hc => ?_⟩
      dsimp only [N0] at hc; rcases mem_union.mp hc with h1 | h2
      · obtain ⟨_, _, heq⟩ := mem_image.mp h1
        have hv1_in : v1 ∈ ({v2, w2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hv1_in
        rcases hv1_in with h | h; exact hv12 h; exact hw2_ne_v1 h.symm
      · split_ifs at h2
        · have hw2_in : w2 ∈ ({v2, z2} : Finset (Fin 13)) := (mem_singleton.mp h2) ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hw2_in
          rcases hw2_in with h | h; exact hw2_ne_v2 h; exact hw2_ne_z2 h
        · exact absurd h2 (notMem_empty _)
    · rw [if_neg hv12.symm]
      have h5le : 5 ≤ (insert z2 W4).card := by rw [card_insert_of_notMem hz2_notW4, hW4_card]
      refine h5le.trans (card_le_card_of_injOn (fun x => ({v1, x} : Finset (Fin 13))) ?_ ?_)
      · intro x hx; rcases mem_insert.mp hx with rfl | hxW
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv1_G2 x hz2_notT1, mem_insert_self _ _⟩, mem_union_right _ (mem_insert_self _ _)⟩
        · have hxG2 : {v1, x} ∈ G2 := by
            rcases mem_union.mp hxW with hxS | hxQ
            · exact hv1_G2 x (hS5_notT1 x hxS)
            · exact hv1_G2 x (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).2
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxG2, mem_insert_self _ _⟩,
            mem_union_left _ (mem_biUnion.mpr ⟨ψ x, mem_univ _, mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, rfl⟩, rfl⟩)⟩)⟩
      · intro x1 hx1 x2 hx2 hEq; dsimp only at hEq
        have hx1ne : x1 ≠ v1 := by
          rcases mem_insert.mp hx1 with rfl | hxW
          · exact fun h => disjoint_left.mp hPQ_disj hv1P (h ▸ hz2Q)
          · rcases mem_union.mp hxW with hxS | hxQ
            · exact fun h => hv1_not5 (h ▸ (mem_inter.mp hxS).1)
            · exact fun h => disjoint_left.mp hPQ_disj hv1P (h ▸ (mem_sdiff.mp (mem_of_mem_erase (hQm_sub hxQ))).1)
        have hx1in : x1 ∈ ({v1, x2} : Finset (Fin 13)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hx1in
        exact hx1in.resolve_left hx1ne

set_option maxHeartbeats 2400000 in
private lemma h4b_branch2bii :
    ∀ (L M : Finset (Finset (Fin 13))),
      let L3 := L.filter fun b => 3 ≤ b.card
      let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
      let P := (univ : Finset (Fin 13)).filter fun v => d3 v ≤ 2
      let Q := (univ : Finset (Fin 13)).filter fun v => 3 ≤ d3 v
      let G2 := L.filter fun e => e.card = 2
      ∀ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      H4Ctx L M L3 d3 P Q G2 c3 S →
      let P2 := P.filter fun v => d3 v = 2
      ∀ (v1 v2 : Fin 13) (T1 T2 : ↑L3),
      let c1 := c3 T1
      let c2 := c3 T2
      H4bCtx L M L3 d3 P Q G2 c3 S P2 v1 v2 T1 T2 c1 c2 →
      ∀ (c5 : Fin 7) (A5 : ↑L3),
      let S5P2 := S c5 ∩ P2
      (S c5).card = 3 → v1 ∉ S c5 → v2 ∉ S c5 → c3 A5 = c5 → S c5 = A5.1 →
      c1 ≠ c5 → c2 ≠ c5 → S c5 ∩ P = S c5 ∩ P2 → (S c5 ∩ Q).card = 3 - S5P2.card →
      v2 ∈ T1.1 → T1 = T2 → c1 = c2 → ∀ (x0 : Fin 13), x0 ≠ v2 → x0 ≠ v1 → x0 ∈ T1.1 →
      T1.1 = {v1, v2, x0} → ¬ (x0 ∈ Q ∧ 1 ≤ S5P2.card) → False := by
  intro L M L3 d3 P Q G2 c3 S ctx P2 v1 v2 T1 T2 c1 c2 bctx c5 A5 S5P2
    hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hS5Q_card
    hv2T1 hT12_eq hc12_eq x0 hx0_ne2 hx0_ne1 hx0_T1 hT1_triple h2bi
  have ctx0 := ctx
  obtain ⟨hL3_def, hd3_def, hP_def, hQ_def, hG2_def, hsize, hlin, hcov, hb3, hML, hL3M, hno, h12, hd4, hP7, hn3, hc3, hS, hScard,
    h3_L3, hPQ_disj, hPQ_union, hQ6, hdQ4, hsumP12, hG2_iff, hG2_deg, hsum_pPairs_le3, hnonP_le2,
    hv_colors_card, hcol_card3, hcol_card6, hno_4col_3, hno_4col_4, hno_3col_5, hno_2col_6,
    h3col_4_out_le1, h4sub_unique, hQ_biUnion_card⟩ := ctx
  obtain ⟨hP2_def, hc1_def, hc2_def, hP2_card, hv12, hv1P, hv2P, hv1_d1, hv2_d1,
    hdP2, hP2_eq_er, hP2_d3, hT1_eq, hT2_eq, hv1_T1, hv2_T2, hv1_S_iff, hv2_S_iff,
    hv1_G2, hv2_G2, hS5_card, hS6_card, hex_col_uz, hQ_nbrs_u, hex_col_q_avoid2⟩ := bctx
  have hx0_or : (x0 ∈ Q ∧ S5P2.card = 0) ∨ x0 ∈ P2 := by
    rcases mem_union.mp (hPQ_union.symm ▸ mem_univ x0) with hxP | hxQ
    · exact Or.inr (hP2_eq_er ▸ mem_erase.mpr ⟨hx0_ne2, mem_erase.mpr ⟨hx0_ne1, hxP⟩⟩)
    · exact Or.inl ⟨hxQ, by by_contra hne0; exact h2bi ⟨hxQ, by omega⟩⟩
  have hP2_complete : x0 ∈ P2 → ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a ∈ T1.1 ∧ b ∈ T1.1) → {a, b} ∈ G2 := by
    intro hx0P2 a haP b hbP hab hnotT1
    have hT1_subP : T1.1 ⊆ P := by
      rw [hT1_triple]; exact insert_subset hv1P (insert_subset hv2P (singleton_subset_iff.mpr (mem_filter.mp hx0P2).1))
    have hT1_val : (T1.1 ∩ P).card * ((T1.1 ∩ P).card - 1) / 2 = 3 := by
      rw [inter_eq_left.mpr hT1_subP, h3_L3 T1.1 T1.2]
    refine (hG2_iff a b hab).mpr fun t htL3 ⟨hat, hbt⟩ => ?_
    have hneT1 : t ≠ T1.1 := fun h => hnotT1 ⟨h ▸ hat, h ▸ hbt⟩
    have ht_ge2 : 2 ≤ (t ∩ P).card := by
      have hsub : ({a, b} : Finset (Fin 13)) ⊆ t ∩ P :=
        insert_subset (mem_inter.mpr ⟨hat, haP⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbt, hbP⟩))
      have := card_le_card hsub; rwa [card_pair hab] at this
    have ht_le3 : (t ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 t htL3))
    have h1 : 1 ≤ (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      have hfin : ∀ p : Fin 4, 2 ≤ p.1 → 1 ≤ p.1 * (p.1 - 1) / 2 := by decide
      exact hfin ⟨(t ∩ P).card, by omega⟩ ht_ge2
    have hsub : ({T1.1, t} : Finset (Finset (Fin 13))) ⊆ L3 := insert_subset T1.2 (singleton_subset_iff.mpr htL3)
    have hsum := sum_le_sum_of_subset (f := fun s => (s ∩ P).card * ((s ∩ P).card - 1) / 2) hsub
    rw [sum_pair hneT1.symm, hT1_val] at hsum; omega
  let cycNxt (i : Fin 7) : Fin 7 := ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
  have hex_C7 : ∃ cyc : Fin 7 ≃ ↑P,
      (∀ i : Fin 7, {(cyc i).1, (cyc (cycNxt i)).1} ∈ G2) ∧
      (x0 ∈ P2 → S5P2.card = 3 → ∀ i : Fin 7, ({(cyc i).1, (cyc (cycNxt i)).1} : Finset (Fin 13)) ≠ P2 \ S c5) := by
    by_cases hspec : x0 ∈ P2 ∧ S5P2.card = 3
    · obtain ⟨hx0P2, hw3⟩ := hspec
      have hV2_card : (P2 \ S c5).card = 2 := by
        have h := card_sdiff_add_card_inter P2 (S c5)
        rw [inter_comm, hP2_card] at h; change (P2 \ S c5).card + S5P2.card = 5 at h; omega
      obtain ⟨a0, b0, hab0, hV2eq⟩ := card_eq_two.mp hV2_card
      let a := if a0 = x0 then a0 else if b0 = x0 then b0 else a0
      let b := if a0 = x0 then b0 else if b0 = x0 then a0 else b0
      have hab : a ≠ b := by dsimp [a, b]; split_ifs <;> [exact hab0; exact hab0.symm; exact hab0]
      have hV2ab : P2 \ S c5 = {a, b} := by
        rw [hV2eq]; dsimp [a, b]; split_ifs <;> [rfl; exact pair_comm _ _; rfl]
      have hb_ne_x0 : b ≠ x0 := by
        dsimp [b]; split_ifs with h1 h2
        · exact fun h => hab0 (h1.trans h.symm)
        · exact h1
        · exact h2
      have haP2 : a ∈ P2 := (mem_sdiff.mp (show a ∈ P2 \ S c5 by rw [hV2ab]; exact mem_insert_self _ _)).1
      have hbP2 : b ∈ P2 := (mem_sdiff.mp (show b ∈ P2 \ S c5 by rw [hV2ab]; exact mem_insert_of_mem (mem_singleton_self _))).1
      obtain ⟨u1', hu1'⟩ := card_pos.mp (by omega : 0 < S5P2.card)
      obtain ⟨u2', u3', hu23', hS5er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1', hw3] : (S5P2.erase u1').card = 2)
      have hu12' : u1' ≠ u2' := (mem_erase.mp (show u2' ∈ S5P2.erase u1' by rw [hS5er]; exact mem_insert_self _ _)).1.symm
      have hu13' : u1' ≠ u3' := (mem_erase.mp (show u3' ∈ S5P2.erase u1' by rw [hS5er]; exact mem_insert_of_mem (mem_singleton_self _))).1.symm
      have hS5_tri : S5P2 = {u1', u2', u3'} := by rw [← insert_erase hu1', hS5er]
      let u1 := if u1' = x0 then u2' else u1'
      let u2 := if u1' = x0 then u1' else if u3' = x0 then u3' else u2'
      let u3 := if u1' = x0 then u3' else if u3' = x0 then u2' else u3'
      have hu_ne12 : u1 ≠ u2 := by dsimp [u1, u2]; split_ifs <;> [exact hu12'.symm; exact hu13'; exact hu12']
      have hu_ne13 : u1 ≠ u3 := by dsimp [u1, u3]; split_ifs <;> [exact hu23'; exact hu12'; exact hu13']
      have hu_ne23 : u2 ≠ u3 := by dsimp [u2, u3]; split_ifs <;> [exact hu13'; exact hu23'.symm; exact hu23']
      have hu1_ne_x0 : u1 ≠ x0 := by
        dsimp [u1]; split_ifs with h1
        · exact fun h => hu12' (h1.trans h.symm)
        · exact h1
      have hu3_ne_x0 : u3 ≠ x0 := by
        dsimp [u3]; split_ifs with h1 h2
        · exact fun h => hu13' (h1.trans h.symm)
        · exact fun h => hu23' (h.trans h2.symm)
        · exact h2
      have hu_in_S5 : u1 ∈ S5P2 ∧ u2 ∈ S5P2 ∧ u3 ∈ S5P2 := by
        dsimp [u1, u2, u3]; rw [hS5_tri]; split_ifs <;> simp
      let f : Fin 7 → Fin 13 := ![v1, b, v2, u1, a, u2, u3]
      have hfP : ∀ i : Fin 7, f i ∈ P := fun i => by
        fin_cases i
        · exact hv1P
        · exact (mem_filter.mp hbP2).1
        · exact hv2P
        · exact (mem_filter.mp (mem_inter.mp hu_in_S5.1).2).1
        · exact (mem_filter.mp haP2).1
        · exact (mem_filter.mp (mem_inter.mp hu_in_S5.2.1).2).1
        · exact (mem_filter.mp (mem_inter.mp hu_in_S5.2.2).2).1
      have ha_not5 : a ∉ S c5 := (mem_sdiff.mp (show a ∈ P2 \ S c5 by rw [hV2ab]; exact mem_insert_self _ _)).2
      have hb_not5 : b ∉ S c5 := (mem_sdiff.mp (show b ∈ P2 \ S c5 by rw [hV2ab]; exact mem_insert_of_mem (mem_singleton_self _))).2
      have hP2_ne12 : ∀ x ∈ P2, x ≠ v1 ∧ x ≠ v2 := fun x hx => by
        rw [hP2_eq_er] at hx; exact ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (mem_erase.mp hx).1⟩
      have hf_inj : Function.Injective f := by
        intro i j hEq
        have hab_ne_u : ∀ x ∈ ({a, b} : Finset (Fin 13)), ∀ u ∈ S5P2, x ≠ u := fun x hx u hu h => by
          rw [← hV2ab] at hx; exact (mem_sdiff.mp hx).2 (h ▸ (mem_inter.mp hu).1)
        fin_cases i <;> fin_cases j <;> dsimp [f] at hEq ⊢
        all_goals first
          | rfl
          | exact absurd hEq hv12 | exact absurd hEq.symm hv12
          | exact absurd hEq hab | exact absurd hEq.symm hab
          | exact absurd hEq hu_ne12 | exact absurd hEq.symm hu_ne12
          | exact absurd hEq hu_ne13 | exact absurd hEq.symm hu_ne13
          | exact absurd hEq hu_ne23 | exact absurd hEq.symm hu_ne23
          | exact absurd hEq.symm (hP2_ne12 _ hbP2).1 | exact absurd hEq (hP2_ne12 _ hbP2).1
          | exact absurd hEq.symm (hP2_ne12 _ hbP2).2 | exact absurd hEq (hP2_ne12 _ hbP2).2
          | exact absurd hEq.symm (hP2_ne12 _ haP2).1 | exact absurd hEq (hP2_ne12 _ haP2).1
          | exact absurd hEq.symm (hP2_ne12 _ haP2).2 | exact absurd hEq (hP2_ne12 _ haP2).2
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.1).2).1 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.1).2).1
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.1).2).2 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.1).2).2
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.1).2).1 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.1).2).1
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.1).2).2 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.1).2).2
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.2).2).1 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.2).2).1
          | exact absurd hEq.symm (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.2).2).2 | exact absurd hEq (hP2_ne12 _ (mem_inter.mp hu_in_S5.2.2).2).2
          | exact absurd hEq (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.1)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.1)
          | exact absurd hEq (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.2.1)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.2.1)
          | exact absurd hEq (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.2.2)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_self _ _) _ hu_in_S5.2.2)
          | exact absurd hEq (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.1)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.1)
          | exact absurd hEq (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.2.1)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.2.1)
          | exact absurd hEq (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.2.2)
          | exact absurd hEq.symm (hab_ne_u _ (mem_insert_of_mem (mem_singleton_self _)) _ hu_in_S5.2.2)
      let cyc : Fin 7 ≃ ↑P := Equiv.ofBijective (fun i => ⟨f i, hfP i⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun i j h => hf_inj (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hP7]⟩)
      refine ⟨cyc, fun i => ?_, fun _ _ i heq => ?_⟩
      · have hnotT_of_P2 : ∀ x ∈ P2, x ≠ x0 → x ∉ T1.1 := fun x hx hne hT => by
          simp only [hT1_triple, mem_insert, mem_singleton] at hT
          rcases hT with rfl | rfl | rfl
          · exact (hP2_ne12 _ hx).1 rfl
          · exact (hP2_ne12 _ hx).2 rfl
          · exact hne rfl
        have hnotT_pair : ∀ x ∈ P2, ∀ y ∈ P2, x ≠ y → ¬ (x ∈ T1.1 ∧ y ∈ T1.1) := fun x hx y hy hxy ⟨h1, h2⟩ => by
          simp only [hT1_triple, mem_insert, mem_singleton] at h1 h2
          have hx_eq : x = x0 := (h1.resolve_left (hP2_ne12 _ hx).1).resolve_left (hP2_ne12 _ hx).2
          have hy_eq : y = x0 := (h2.resolve_left (hP2_ne12 _ hy).1).resolve_left (hP2_ne12 _ hy).2
          exact hxy (hx_eq.trans hy_eq.symm)
        fin_cases i <;> dsimp [cyc, cycNxt, f]
        · exact hv1_G2 b (hnotT_of_P2 b hbP2 hb_ne_x0)
        · rw [pair_comm]; exact hv2_G2 b (hT12_eq ▸ hnotT_of_P2 b hbP2 hb_ne_x0)
        · exact hv2_G2 u1 (hT12_eq ▸ hnotT_of_P2 u1 (mem_inter.mp hu_in_S5.1).2 hu1_ne_x0)
        · exact hP2_complete hx0P2 u1 (mem_filter.mp (mem_inter.mp hu_in_S5.1).2).1 a (mem_filter.mp haP2).1
            (fun h => ha_not5 (h ▸ (mem_inter.mp hu_in_S5.1).1))
            (hnotT_pair u1 (mem_inter.mp hu_in_S5.1).2 a haP2 (fun h => ha_not5 (h ▸ (mem_inter.mp hu_in_S5.1).1)))
        · exact hP2_complete hx0P2 a (mem_filter.mp haP2).1 u2 (mem_filter.mp (mem_inter.mp hu_in_S5.2.1).2).1
            (fun h => ha_not5 (h ▸ (mem_inter.mp hu_in_S5.2.1).1))
            (hnotT_pair a haP2 u2 (mem_inter.mp hu_in_S5.2.1).2 (fun h => ha_not5 (h ▸ (mem_inter.mp hu_in_S5.2.1).1)))
        · exact hP2_complete hx0P2 u2 (mem_filter.mp (mem_inter.mp hu_in_S5.2.1).2).1 u3 (mem_filter.mp (mem_inter.mp hu_in_S5.2.2).2).1
            hu_ne23 (hnotT_pair u2 (mem_inter.mp hu_in_S5.2.1).2 u3 (mem_inter.mp hu_in_S5.2.2).2 hu_ne23)
        · rw [pair_comm]; exact hv1_G2 u3 (hnotT_of_P2 u3 (mem_inter.mp hu_in_S5.2.2).2 hu3_ne_x0)
      · rw [hV2ab] at heq
        fin_cases i <;> dsimp [cyc, cycNxt, f] at heq
        · have : a ∈ ({v1, b} : Finset (Fin 13)) := heq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact (hP2_ne12 a haP2).1 h; exact hab h
        · have : a ∈ ({b, v2} : Finset (Fin 13)) := heq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hab h; exact (hP2_ne12 a haP2).2 h
        · have : a ∈ ({v2, u1} : Finset (Fin 13)) := heq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact (hP2_ne12 a haP2).2 h; exact ha_not5 (h ▸ (mem_inter.mp hu_in_S5.1).1)
        · have : b ∈ ({u1, a} : Finset (Fin 13)) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hb_not5 (h ▸ (mem_inter.mp hu_in_S5.1).1); exact hab h.symm
        · have : b ∈ ({a, u2} : Finset (Fin 13)) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hab h.symm; exact hb_not5 (h ▸ (mem_inter.mp hu_in_S5.2.1).1)
        · have : a ∈ ({u2, u3} : Finset (Fin 13)) := heq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact ha_not5 (h ▸ (mem_inter.mp hu_in_S5.2.1).1); exact ha_not5 (h ▸ (mem_inter.mp hu_in_S5.2.2).1)
        · have : a ∈ ({u3, v1} : Finset (Fin 13)) := heq.symm ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact ha_not5 (h ▸ (mem_inter.mp hu_in_S5.2.2).1); exact (hP2_ne12 a haP2).1 h
    · let eP : Fin 7 ≃ ↑P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP7])).symm
      let adjP : Fin 7 → Fin 7 → Prop := fun i j => i ≠ j ∧ {(eP i).1, (eP j).1} ∈ G2
      have hP_sym : ∀ i j, adjP i j → adjP j i := fun i j ⟨hne, h1⟩ => ⟨hne.symm, by rwa [pair_comm]⟩
      have hP_irr : ∀ i, ¬ adjP i i := fun i ⟨h, _⟩ => h rfl
      have hdegP_ge4 : ∀ i : Fin 7, 4 ≤ (univ.filter fun j : Fin 7 => adjP i j).card := by
        intro i; let v := (eP i).1
        have hdisj : Disjoint (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∈ G2)
            (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∉ G2) :=
          disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
        have hun : (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∈ G2) ∪
            (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∉ G2) = univ.erase i := by
          ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hne; by_cases h : {v, (eP j).1} ∈ G2; exact Or.inl ⟨hne, h⟩; exact Or.inr ⟨hne, h⟩
        have hcu := card_union_of_disjoint hdisj
        rw [hun, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcu
        have hnon_le : (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∉ G2).card ≤
            (P.filter fun w => w ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ w ∈ t).card := by
          refine card_le_card_of_injOn (fun j => (eP j).1) ?_ ?_
          · intro j hj; obtain ⟨_, hji, hng⟩ := mem_filter.mp hj
            have hvj : (eP j).1 ≠ v := fun h => hji (eP.injective (Subtype.ext h))
            have hex3 : ∃ t ∈ L3, v ∈ t ∧ (eP j).1 ∈ t := by
              by_contra hno3; exact hng ((hG2_iff v (eP j).1 hvj.symm).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
            exact mem_filter.mpr ⟨(eP j).2, hvj, hex3⟩
          · intro j1 _ j2 _ h; exact eP.injective (Subtype.ext h)
        have heq_adj : (univ.filter fun j : Fin 7 => adjP i j) = univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∈ G2 := by
          ext j; simp only [adjP, v, mem_filter, mem_univ, true_and, ne_comm]
        rw [heq_adj]; have := hnonP_le2 v (eP i).2; omega
      have hcnt2 : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2).card ≤ 1 := by
        have hemp : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i hi; have := (mem_filter.mp hi).2; have := hdegP_ge4 i; omega
        rw [hemp, card_empty]; omega
      have hcnt3 : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3).card ≤ 3 := by
        have hemp : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i hi; have := (mem_filter.mp hi).2; have := hdegP_ge4 i; omega
        rw [hemp, card_empty]; omega
      have hdegP_ge2 : ∀ i : Fin 7, 2 ≤ (univ.filter fun j : Fin 7 => adjP i j).card :=
        fun i => (by omega : 2 ≤ 4).trans (hdegP_ge4 i)
      obtain ⟨cyc0, hcyc0⟩ := chvatal_ham_cycle_fin7 adjP hP_sym hP_irr
        (by convert hdegP_ge2) (by convert hcnt2) (by convert hcnt3)
      exact ⟨cyc0.trans eP, fun i => (hcyc0 i).2, fun h1 h2 => absurd ⟨h1, h2⟩ hspec⟩
  obtain ⟨cyc, hcyc_G2, hcyc_avoid⟩ := hex_C7
  let cycE (i : Fin 7) : Finset (Fin 13) := {(cyc i).1, (cyc (cycNxt i)).1}
  have hcycE_inj : Function.Injective cycE := by
    intro i j heq
    have hi_in : (cyc i).1 ∈ cycE j := heq ▸ mem_insert_self _ _
    have hn_in : (cyc (cycNxt i)).1 ∈ cycE j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cycE, mem_insert, mem_singleton] at hi_in hn_in
    have hinj : ∀ a b : Fin 7, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
    rcases hi_in with h1 | h1 <;> rcases hn_in with h2 | h2
    · exact hinj i j h1
    · exact hinj i j h1
    · have ha := congrArg Fin.val (hinj i (cycNxt j) h1); have hb := congrArg Fin.val (hinj (cycNxt i) j h2)
      dsimp [cycNxt] at ha hb; omega
    · exact absurd (hinj i (cycNxt i) (h1.trans h2.symm)) (by intro h; have := congrArg Fin.val h; dsimp [cycNxt] at this; omega)
  have hpick_z5 : ∀ S0 : Finset (Fin 13), S0 ⊆ S5P2 →
      ∃ (z : Fin 13 → Fin 13) (cz : Fin 13 → Fin 7),
        (∀ u ∈ S0, z u ∈ Q ∧ z u ∉ S c5 ∧ {u, z u} ∈ G2 ∧ cz u ≠ c5 ∧ u ∉ S (cz u) ∧ z u ∉ S (cz u)) ∧
        (∀ u1 ∈ S0, ∀ u2 ∈ S0, u1 ≠ u2 → z u1 ≠ z u2) := by
    intro S0
    induction S0 using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
    | @insert u0 S' hu0 ih =>
      intro hsub
      obtain ⟨z', cz', hz', hinj'⟩ := ih ((subset_insert u0 S').trans hsub)
      have hu0m := hsub (mem_insert_self _ _)
      have hdeg := hQ_nbrs_u c5 hSc5 u0 hu0m
      rw [hS5P_eq] at hdeg
      have hS'_lt : S'.card < S5P2.card := by
        have := card_le_card hsub; rw [card_insert_of_notMem hu0] at this; omega
      have hpos : 0 < ((Q.filter fun q => {u0, q} ∈ G2) \ S'.image z').card := by
        have hsd := card_sdiff_add_card_inter (Q.filter fun q => {u0, q} ∈ G2) (S'.image z')
        have hin : ((Q.filter fun q => {u0, q} ∈ G2) ∩ S'.image z').card ≤ S'.card :=
          (card_le_card inter_subset_right).trans card_image_le
        have hle3 : (S c5 ∩ P2).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5)
        dsimp only [S5P2] at hS'_lt; omega
      obtain ⟨z0, hz0⟩ := card_pos.mp hpos
      obtain ⟨hz0f, hz0not⟩ := mem_sdiff.mp hz0
      obtain ⟨hz0Q, hz0G2⟩ := mem_filter.mp hz0f
      have hz0_not5 : z0 ∉ S c5 := fun h5 => by
        have hu0z : u0 ≠ z0 := fun h => disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp hu0m).2).1 (h ▸ hz0Q)
        exact ((hG2_iff u0 z0 hu0z).mp hz0G2) A5.1 A5.2 ⟨hA5eq ▸ (mem_inter.mp hu0m).1, hA5eq ▸ h5⟩
      obtain ⟨c0, hc0ne, hu0not, hz0notS⟩ := hex_col_uz c5 u0 hu0m z0 hz0Q hz0G2
      refine ⟨fun u => if u = u0 then z0 else z' u, fun u => if u = u0 then c0 else cz' u, ?_, ?_⟩
      · intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · simp only [↓reduceIte]; exact ⟨hz0Q, hz0_not5, hz0G2, hc0ne, hu0not, hz0notS⟩
        · have hne : u ≠ u0 := fun h => hu0 (h ▸ hu'); simp only [hne, ↓reduceIte]; exact hz' u hu'
      · intro u1 h1 u2 h2 hne
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · have hne2 : u2 ≠ u1 := hne.symm; simp only [↓reduceIte, hne2]
          intro heq; exact hz0not (mem_image.mpr ⟨u2, h2', heq.symm⟩)
        · have hne1 : u1 ≠ u2 := hne; simp only [↓reduceIte, hne1]
          intro heq; exact hz0not (mem_image.mpr ⟨u1, h1', heq⟩)
        · have hne1 : u1 ≠ u0 := fun h => hu0 (h ▸ h1')
          have hne2 : u2 ≠ u0 := fun h => hu0 (h ▸ h2')
          simp only [hne1, hne2, ↓reduceIte]; exact hinj' u1 h1' u2 h2' hne
  obtain ⟨z, cz, hz_spec, hz_inj⟩ := hpick_z5 S5P2 Subset.rfl
  have hQavail_ge2 : 2 ≤ ((Q \ (T1.1 ∪ S c5)) \ S5P2.image z).card := by
    have hTQ : (Q ∩ T1.1).card ≤ if x0 ∈ Q then 1 else 0 := by
      split_ifs with hq
      · have hsub : Q ∩ T1.1 ⊆ {x0} := fun q hq' => by
          obtain ⟨hqQ, hqT⟩ := mem_inter.mp hq'; simp only [hT1_triple, mem_insert, mem_singleton] at hqT
          rcases hqT with rfl | rfl | rfl
          · exact absurd hqQ (disjoint_left.mp hPQ_disj hv1P)
          · exact absurd hqQ (disjoint_left.mp hPQ_disj hv2P)
          · exact mem_singleton_self _
        exact (card_le_card hsub).trans (by rw [card_singleton])
      · have hemp : Q ∩ T1.1 = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro q hq'; obtain ⟨hqQ, hqT⟩ := mem_inter.mp hq'
          simp only [hT1_triple, mem_insert, mem_singleton] at hqT
          rcases hqT with rfl | rfl | rfl
          · exact disjoint_left.mp hPQ_disj hv1P hqQ
          · exact disjoint_left.mp hPQ_disj hv2P hqQ
          · exact hq hqQ
        rw [hemp, card_empty]
    have hsd1 := card_sdiff_add_card_inter Q (T1.1 ∪ S c5)
    have hin1 : (Q ∩ (T1.1 ∪ S c5)).card ≤ (Q ∩ T1.1).card + (S c5 ∩ Q).card := by
      rw [inter_union_distrib_left]; exact (card_union_le _ _).trans (by rw [inter_comm Q (S c5)])
    have hsd2 := card_sdiff_add_card_inter (Q \ (T1.1 ∪ S c5)) (S5P2.image z)
    have hin2 : ((Q \ (T1.1 ∪ S c5)) ∩ S5P2.image z).card ≤ S5P2.card := (card_le_card inter_subset_right).trans card_image_le
    have hle3_5 : S5P2.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5)
    rcases hx0_or with ⟨hxQ, hw0⟩ | hxP2
    · rw [if_pos hxQ] at hTQ; omega
    · have hxnotQ : x0 ∉ Q := disjoint_left.mp hPQ_disj (mem_filter.mp hxP2).1
      rw [if_neg hxnotQ] at hTQ; omega
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < ((Q \ (T1.1 ∪ S c5)) \ S5P2.image z).card)
  obtain ⟨hq1_a, hq1_notz⟩ := mem_sdiff.mp hq1; obtain ⟨hq1Q, hq1_notTS⟩ := mem_sdiff.mp hq1_a
  obtain ⟨hq2_a, hq2_notz⟩ := mem_sdiff.mp hq2; obtain ⟨hq2Q, hq2_notTS⟩ := mem_sdiff.mp hq2_a
  have hq1_notT : q1 ∉ T1.1 := fun h => hq1_notTS (mem_union_left _ h)
  have hq1_not5 : q1 ∉ S c5 := fun h => hq1_notTS (mem_union_right _ h)
  have hq2_notT : q2 ∉ T1.1 := fun h => hq2_notTS (mem_union_left _ h)
  have hq2_not5 : q2 ∉ S c5 := fun h => hq2_notTS (mem_union_right _ h)
  obtain ⟨cq1, hcq1_ne5, hcq1_ne1, hq1_notc⟩ := hex_col_q_avoid2 c5 c1 q1 hq1Q
  obtain ⟨cq2, hcq2_ne5, hcq2_ne1, hq2_notc⟩ := hex_col_q_avoid2 c5 c1 q2 hq2Q
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    (if c = cq1 then {{v1, q1}} else ∅) ∪
    (if c = cq2 then {{v2, q2}} else ∅) ∪
    ((S5P2.filter fun u => cz u = c).image fun u => {u, z u})
  let forb (i : Fin 7) : Finset (Fin 7) :=
    ((univ.filter fun c : Fin 7 => (cyc i).1 ∈ S c).erase c5) ∪
    (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, (cyc i).1 ∈ e)
  have hforb_le2 : ∀ i : Fin 7, (forb i).card ≤ 2 := fun i => by
    let v := (cyc i).1; have hvP : v ∈ P := (cyc i).2
    change ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5 ∪ univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e).card ≤ 2
    have h1 := card_union_le ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5) (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e)
    by_cases hv1eq : v = v1
    · have ha : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card ≤ 1 :=
        card_erase_le.trans (by rw [hv_colors_card v, hv1eq, hv1_d1])
      have hb : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cq1} := by
        intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
        dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
        · rcases mem_union.mp h' with ha' | hb'
          · split_ifs at ha' with hcc; exact mem_singleton.mpr hcc; exact absurd ha' (notMem_empty _)
          · split_ifs at hb'
            · rw [mem_singleton.mp hb', mem_insert, mem_singleton] at hve
              rcases hve with h | h; exact absurd (hv1eq.symm.trans h) hv12; exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ hq2Q))
            · exact absurd hb' (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'; simp only [mem_insert, mem_singleton] at hve
          rcases hve with rfl | h
          · exact absurd (hv1eq ▸ (mem_inter.mp (mem_filter.mp hu).1).1) hv1_not5
          · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
      have h2 := (card_le_card hb).trans (by rw [card_singleton]); omega
    · by_cases hv2eq : v = v2
      · have ha : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card ≤ 1 :=
          card_erase_le.trans (by rw [hv_colors_card v, hv2eq, hv2_d1])
        have hb : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cq2} := by
          intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
          dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
          · rcases mem_union.mp h' with ha' | hb'
            · split_ifs at ha'
              · rw [mem_singleton.mp ha', mem_insert, mem_singleton] at hve
                rcases hve with h | h; exact absurd (hv2eq.symm.trans h) hv12.symm; exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ hq1Q))
              · exact absurd ha' (notMem_empty _)
            · split_ifs at hb' with hcc; exact mem_singleton.mpr hcc; exact absurd hb' (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'; simp only [mem_insert, mem_singleton] at hve
            rcases hve with rfl | h
            · exact absurd (hv2eq ▸ (mem_inter.mp (mem_filter.mp hu).1).1) hv2_not5
            · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
        have h2 := (card_le_card hb).trans (by rw [card_singleton]); omega
      · by_cases hv5 : v ∈ S c5
        · have hc5_in : c5 ∈ univ.filter fun c : Fin 7 => v ∈ S c := mem_filter.mpr ⟨mem_univ _, hv5⟩
          have ha : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card = 1 := by
            rw [card_erase_of_mem hc5_in, hv_colors_card v, hP2_d3 v hvP hv1eq hv2eq]
          have hb : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
            intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · rcases mem_union.mp h' with ha' | hb'
              · split_ifs at ha'
                · rw [mem_singleton.mp ha', mem_insert, mem_singleton] at hve
                  rcases hve with h | h; exact absurd h hv1eq; exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ hq1Q))
                · exact absurd ha' (notMem_empty _)
              · split_ifs at hb'
                · rw [mem_singleton.mp hb', mem_insert, mem_singleton] at hve
                  rcases hve with h | h; exact absurd h hv2eq; exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ hq2Q))
                · exact absurd hb' (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'; simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
              · exact absurd hvP (disjoint_right.mp hPQ_disj (h ▸ (hz_spec u (mem_filter.mp hu).1).1))
          have h2 := (card_le_card hb).trans (by rw [card_singleton]); omega
        · have ha : ((univ.filter fun c : Fin 7 => v ∈ S c).erase c5).card ≤ 2 :=
            card_erase_le.trans (by rw [hv_colors_card v, hP2_d3 v hvP hv1eq hv2eq])
          have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h' | h'
            · rcases mem_union.mp h' with ha' | hb'
              · split_ifs at ha'
                · rw [mem_singleton.mp ha', mem_insert, mem_singleton] at hve
                  rcases hve with h | h; exact hv1eq h; exact disjoint_left.mp hPQ_disj hvP (h ▸ hq1Q)
                · exact absurd ha' (notMem_empty _)
              · split_ifs at hb'
                · rw [mem_singleton.mp hb', mem_insert, mem_singleton] at hve
                  rcases hve with h | h; exact hv2eq h; exact disjoint_left.mp hPQ_disj hvP (h ▸ hq2Q)
                · exact absurd hb' (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h'; simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | h
              · exact hv5 (mem_inter.mp (mem_filter.mp hu).1).1
              · exact disjoint_left.mp hPQ_disj hvP (h ▸ (hz_spec u (mem_filter.mp hu).1).1)
          rw [hemp, union_empty]; exact ha
  have hN0_c5 : N0 c5 = ∅ := by
    dsimp only [N0]; rw [if_neg hcq1_ne5.symm, if_neg hcq2_ne5.symm, empty_union, empty_union, image_eq_empty, filter_eq_empty_iff]
    intro u hu; exact (hz_spec u hu).2.2.2.1
  have hforb_not5 : ∀ i : Fin 7, c5 ∉ forb i := fun i hc => by
    rcases mem_union.mp hc with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · obtain ⟨e, he, _⟩ := (mem_filter.mp h2).2; rw [hN0_c5] at he; exact notMem_empty _ he
  obtain ⟨col, hcol_mem, hcol_adj⟩ := list_color_odd_cycle7 c5 forb hforb_le2 hforb_not5
  let cycEdges (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (univ.filter fun i : Fin 7 => col i = c).image cycE
  have hcycEdges_disj : ∀ c : Fin 7, ∀ e1 ∈ cycEdges c, ∀ e2 ∈ cycEdges c, e1 ≠ e2 → Disjoint e1 e2 := by
    intro c e1 he1 e2 he2 hne
    obtain ⟨i1, hi1, rfl⟩ := mem_image.mp he1; obtain ⟨i2, hi2, rfl⟩ := mem_image.mp he2
    have hc1' : col i1 = c := (mem_filter.mp hi1).2; have hc2' : col i2 = c := (mem_filter.mp hi2).2
    have hi12 : i1 ≠ i2 := fun h => hne (congrArg cycE h)
    have hnot_nxt1 : cycNxt i1 ≠ i2 := fun h => hcol_adj i1 (by dsimp only [cycNxt] at h; rw [hc1', h, hc2'])
    have hnot_nxt2 : cycNxt i2 ≠ i1 := fun h => hcol_adj i2 (by dsimp only [cycNxt] at h; rw [hc2', h, hc1'])
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [cycE, mem_insert, mem_singleton] at hx1 hx2
    have hinj : ∀ a b : Fin 7, (cyc a).1 = (cyc b).1 → a = b := fun a b h => cyc.injective (Subtype.ext h)
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hi12 (hinj i1 i2 h)
    · exact hnot_nxt2 (hinj (cycNxt i2) i1 h.symm)
    · exact hnot_nxt1 (hinj (cycNxt i1) i2 h)
    · have ha := congrArg Fin.val (hinj (cycNxt i1) (cycNxt i2) h); dsimp [cycNxt] at ha; exact hi12 (Fin.ext (by omega))
  let V5 : Finset (Fin 13) := P2 \ S c5
  let G5 : Finset (Finset (Fin 13)) := (G2 \ univ.image cycE).filter fun e => e ⊆ V5
  let isMatch (K : Finset (Finset (Fin 13))) : Prop :=
    K ⊆ G5 ∧ ∀ e1 ∈ K, ∀ e2 ∈ K, e1 ≠ e2 → Disjoint e1 e2
  have : DecidablePred isMatch := fun K => by dsimp only [isMatch]; infer_instance
  let maxK : ℕ := Nat.findGreatest (fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k) 10
  have hmax_ex : ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = maxK :=
    Nat.findGreatest_spec (P := fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k)
      (Nat.zero_le 10) ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  obtain ⟨M5_rest, ⟨hM5r_sub, hM5r_disj⟩, hM5r_card⟩ := hmax_ex
  have hM5r_max : ∀ K : Finset (Finset (Fin 13)), isMatch K → K.card ≤ M5_rest.card := by
    intro K hK
    have hle10 : K.card ≤ 10 := by
      have h2 : 2 * K.card ≤ (K.biUnion id).card := by
        rw [card_biUnion]
        · have h2e : ∀ e ∈ K, (id e).card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hK.1 he)).1).1).2
          rw [sum_congr rfl h2e, sum_const, smul_eq_mul, mul_comm]
        · exact hK.2
      have h13 : (K.biUnion id).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega
    rw [hM5r_card]
    exact Nat.le_findGreatest (P := fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k) hle10 ⟨K, hK, rfl⟩
  have hV5_rem_le1 : (V5 \ M5_rest.biUnion id).card ≤ 1 := by
    have hV5_card : V5.card = 5 - S5P2.card := by
      have h := card_sdiff_add_card_inter P2 (S c5)
      rw [inter_comm, hP2_card] at h; change V5.card + S5P2.card = 5 at h; omega
    have hM5r_biU_sub : M5_rest.biUnion id ⊆ V5 := biUnion_subset.mpr fun e he => (mem_filter.mp (hM5r_sub he)).2
    have hM5r_biU_card : (M5_rest.biUnion id).card = 2 * M5_rest.card := by
      rw [card_biUnion]
      · have h2e : ∀ e ∈ M5_rest, (id e).card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hM5r_sub he)).1).1).2
        rw [sum_congr rfl h2e, sum_const, smul_eq_mul, mul_comm]
      · exact hM5r_disj
    have hsd : (V5 \ M5_rest.biUnion id).card + 2 * M5_rest.card = V5.card := by
      have h := card_sdiff_add_card_inter V5 (M5_rest.biUnion id)
      rw [inter_eq_right.mpr hM5r_biU_sub, hM5r_biU_card] at h; exact h
    have hC7_P2_le3 : ((univ.image cycE).filter fun e => e ⊆ P2).card ≤ 3 := by
      let j1 := cyc.symm ⟨v1, hv1P⟩; let j2 := cyc.symm ⟨v2, hv2P⟩
      have hj1v : (cyc j1).1 = v1 := by dsimp [j1]; rw [Equiv.apply_symm_apply]
      have hj2v : (cyc j2).1 = v2 := by dsimp [j2]; rw [Equiv.apply_symm_apply]
      let j1p : Fin 7 := ⟨(j1.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      let j2p : Fin 7 := ⟨(j2.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      have hj1p_nxt : cycNxt j1p = j1 := Fin.ext (by dsimp [cycNxt, j1p]; omega)
      have hj2p_nxt : cycNxt j2p = j2 := Fin.ext (by dsimp [cycNxt, j2p]; omega)
      have hv12_notG2 : ({v1, v2} : Finset (Fin 13)) ∉ G2 := fun h =>
        ((hG2_iff v1 v2 hv12).mp h) T1.1 T1.2 ⟨hv1_T1, hv2T1⟩
      have h4_dist : ({j1, j1p, j2, j2p} : Finset (Fin 7)).card = 4 := by
        have hne1 : j1 ≠ j1p := fun h => by have := congrArg Fin.val h; dsimp [j1p] at this; omega
        have hne2 : j2 ≠ j2p := fun h => by have := congrArg Fin.val h; dsimp [j2p] at this; omega
        have hj12 : j1 ≠ j2 := fun h => hv12 (hj1v.symm.trans ((congrArg (fun k => (cyc k).1) h).trans hj2v))
        have h1n2 : cycNxt j1 ≠ j2 := fun h => hv12_notG2 (by have := hcyc_G2 j1; rwa [hj1v, h, hj2v] at this)
        have h2n1 : cycNxt j2 ≠ j1 := fun h => hv12_notG2 (by rw [pair_comm]; have := hcyc_G2 j2; rwa [hj2v, h, hj1v] at this)
        have h1_j2p : j1 ≠ j2p := fun h => h1n2 (by rw [h, hj2p_nxt])
        have h2_j1p : j2 ≠ j1p := fun h => h2n1 (by rw [h, hj1p_nxt])
        have h1p_2p : j1p ≠ j2p := fun h => hj12 (by rw [← hj1p_nxt, h, hj2p_nxt])
        rw [card_insert_of_notMem (by simp [hne1, hj12, h1_j2p]),
            card_insert_of_notMem (by simp [h2_j1p.symm, h1p_2p]),
            card_pair hne2]
      have hsub : (univ.image cycE).filter (fun e => e ⊆ P2) ⊆ (univ \ ({j1, j1p, j2, j2p} : Finset (Fin 7))).image cycE := by
        intro e he; obtain ⟨heI, heP2⟩ := mem_filter.mp he
        obtain ⟨i, _, rfl⟩ := mem_image.mp heI
        refine mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, fun h4 => ?_⟩, rfl⟩
        simp only [mem_insert, mem_singleton] at h4
        have hnot1 : v1 ∉ P2 := by rw [hP2_eq_er]; intro h; exact (mem_erase.mp (mem_of_mem_erase h)).1 rfl
        have hnot2 : v2 ∉ P2 := by rw [hP2_eq_er]; intro h; exact (mem_erase.mp h).1 rfl
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hnot1 (heP2 (hj1v ▸ mem_insert_self _ _))
        · exact hnot1 (heP2 (by dsimp only [cycE]; rw [hj1p_nxt, hj1v]; exact mem_insert_of_mem (mem_singleton_self _)))
        · exact hnot2 (heP2 (hj2v ▸ mem_insert_self _ _))
        · exact hnot2 (heP2 (by dsimp only [cycE]; rw [hj2p_nxt, hj2v]; exact mem_insert_of_mem (mem_singleton_self _)))
      have h1 := (card_le_card hsub).trans card_image_le
      have hsd' := card_sdiff_add_card_inter (univ : Finset (Fin 7)) {j1, j1p, j2, j2p}
      rw [univ_inter, card_univ, Fintype.card_fin, h4_dist] at hsd'; omega
    have hC7_no_K3 : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
        ¬ ({a, b} ∈ univ.image cycE ∧ {a, c} ∈ univ.image cycE ∧ {b, c} ∈ univ.image cycE) := by
      intro a b c hab hac hbc ⟨h1, h2, h3⟩
      have hadj_idx : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ univ.image cycE →
          ∃ i j : Fin 7, (cyc i).1 = x ∧ (cyc j).1 = y ∧ (cycNxt i = j ∨ cycNxt j = i) := by
        intro x y hxy; obtain ⟨i, _, heq⟩ := mem_image.mp hxy
        have hx : x ∈ cycE i := heq ▸ mem_insert_self _ _
        have hy : y ∈ cycE i := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hxy_ne : x ≠ y := fun h => by
          have h2c : (cycE i).card = 2 := (mem_filter.mp (hcyc_G2 i)).2
          rw [heq, h, pair_eq_singleton, card_singleton] at h2c; omega
        simp only [cycE, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with h | h
        · exact absurd h.symm hxy_ne
        · exact ⟨i, cycNxt i, rfl, h.symm, Or.inl rfl⟩
        · exact ⟨cycNxt i, i, rfl, h.symm, Or.inr rfl⟩
        · exact absurd h.symm hxy_ne
      obtain ⟨ia, ib, hia, hib, h1d⟩ := hadj_idx a b h1
      obtain ⟨ia', ic, hia', hic, h2d⟩ := hadj_idx a c h2
      obtain ⟨ib', ic', hib', hic', h3d⟩ := hadj_idx b c h3
      have hinj : ∀ i j : Fin 7, (cyc i).1 = (cyc j).1 → i = j := fun i j h => cyc.injective (Subtype.ext h)
      have heq_a : ia' = ia := hinj _ _ (hia'.trans hia.symm)
      have heq_b : ib' = ib := hinj _ _ (hib'.trans hib.symm)
      have heq_c : ic' = ic := hinj _ _ (hic'.trans hic.symm)
      subst heq_a; subst heq_b; subst heq_c
      rcases h1d with h1' | h1' <;> rcases h2d with h2' | h2' <;> rcases h3d with h3' | h3'
      all_goals
        have v1' := congrArg Fin.val h1'; have v2' := congrArg Fin.val h2'; have v3' := congrArg Fin.val h3'
        dsimp [cycNxt] at v1' v2' v3'; omega
    rcases hx0_or with ⟨_, hw0⟩ | hx0P2
    · have hV5_eq : V5 = P2 := eq_of_subset_of_card_le sdiff_subset (by omega)
      have hG5_ge5 : 5 ≤ G5.card := by
        have hmiss_P2_le2 : ((P2.powersetCard 2).filter fun p => p ∉ G2).card ≤ 2 := by
          have hsub : (P2.powersetCard 2).filter (fun p => p ∉ G2) ⊆
              (L3.erase T1.1).biUnion (fun t => (t ∩ P).powersetCard 2) := by
            intro p hp; obtain ⟨hp2, hng⟩ := mem_filter.mp hp
            obtain ⟨hpP2, hpc2⟩ := mem_powersetCard.mp hp2
            obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hpc2
            have hex3 : ∃ t ∈ L3, a ∈ t ∧ b ∈ t := by
              by_contra hno3; exact hng ((hG2_iff a b hab).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
            obtain ⟨t, htL3, hat, hbt⟩ := hex3
            have hneT1 : t ≠ T1.1 := fun h => by
              have haT : a ∈ T1.1 := h ▸ hat; simp only [hT1_triple, mem_insert, mem_singleton] at haT
              have haP2 : a ∈ P2 := hpP2 (mem_insert_self _ _)
              rcases haT with rfl | rfl | rfl
              · rw [hP2_eq_er] at haP2; exact (mem_erase.mp (mem_of_mem_erase haP2)).1 rfl
              · rw [hP2_eq_er] at haP2; exact (mem_erase.mp haP2).1 rfl
              · have hbT : b ∈ T1.1 := h ▸ hbt; simp only [hT1_triple, mem_insert, mem_singleton] at hbT
                have hbP2 : b ∈ P2 := hpP2 (mem_insert_of_mem (mem_singleton_self _))
                rcases hbT with rfl | rfl | rfl
                · rw [hP2_eq_er] at hbP2; exact (mem_erase.mp (mem_of_mem_erase hbP2)).1 rfl
                · rw [hP2_eq_er] at hbP2; exact (mem_erase.mp hbP2).1 rfl
                · exact hab rfl
            refine mem_biUnion.mpr ⟨t, mem_erase.mpr ⟨hneT1, htL3⟩, mem_powersetCard.mpr ⟨?_, card_pair hab⟩⟩
            exact insert_subset (mem_inter.mpr ⟨hat, (mem_filter.mp (hpP2 (mem_insert_self _ _))).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbt, (mem_filter.mp (hpP2 (mem_insert_of_mem (mem_singleton_self _)))).1⟩))
          have h1 := (card_le_card hsub).trans card_biUnion_le
          have h2 : ∑ t ∈ L3.erase T1.1, ((t ∩ P).powersetCard 2).card ≤ 2 := by
            have hT1_1 : 1 ≤ (T1.1 ∩ P).card * ((T1.1 ∩ P).card - 1) / 2 := by
              have h2p : 2 ≤ (T1.1 ∩ P).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hv1_T1, hv1P⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2T1, hv2P⟩)))
                rwa [card_pair hv12] at this
              have hle3 : (T1.1 ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 T1.1 T1.2))
              have hfin : ∀ p : Fin 4, 2 ≤ p.1 → 1 ≤ p.1 * (p.1 - 1) / 2 := by decide
              exact hfin ⟨(T1.1 ∩ P).card, by omega⟩ h2p
            have hsp := sum_erase_add L3 (fun t => (t ∩ P).card * ((t ∩ P).card - 1) / 2) T1.2
            have hcongr : ∑ t ∈ L3.erase T1.1, ((t ∩ P).powersetCard 2).card =
                ∑ t ∈ L3.erase T1.1, (t ∩ P).card * ((t ∩ P).card - 1) / 2 :=
              sum_congr rfl fun t _ => by rw [card_powersetCard, Nat.choose_two_right]
            rw [hcongr]; omega
          exact h1.trans h2
        have hP2_sub : P2.powersetCard 2 ⊆ G5 ∪ ((P2.powersetCard 2).filter fun p => p ∉ G2) ∪ ((univ.image cycE).filter fun e => e ⊆ P2) := by
          intro p hp
          by_cases hG : p ∈ G2
          · by_cases hC : p ∈ univ.image cycE
            · exact mem_union_right _ (mem_filter.mpr ⟨hC, (mem_powersetCard.mp hp).1⟩)
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hG, hC⟩, hV5_eq.symm ▸ (mem_powersetCard.mp hp).1⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, hG⟩))
        have h10 : 10 ≤ G5.card + ((P2.powersetCard 2).filter fun p => p ∉ G2).card + ((univ.image cycE).filter fun e => e ⊆ P2).card := by
          have hle := (card_le_card hP2_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          rw [card_powersetCard, hP2_card] at hle; exact hle
        omega
      obtain ⟨e1, he1, e2, he2, hdisj12⟩ := max_match_ge2_fin5 V5 (by omega) G5
        (fun e he => ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2, (mem_filter.mp he).2⟩) hG5_ge5
      have hne12 : e1 ≠ e2 := fun h => by
        obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he1).1).1).2]; omega : 0 < e1.card)
        exact disjoint_left.mp hdisj12 hx (h ▸ hx)
      have h2le : 2 ≤ M5_rest.card := by
        have hval : isMatch ({e1, e2} : Finset (Finset (Fin 13))) :=
          ⟨insert_subset he1 (singleton_subset_iff.mpr he2), fun a ha b hb hne => by
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne
            · exact hdisj12
            · exact hdisj12.symm
            · exact absurd rfl hne⟩
        have := hM5r_max {e1, e2} hval; rwa [card_pair hne12] at this
      omega
    · have hP2_allG2 : ∀ p ∈ V5.powersetCard 2, p ∈ G2 := fun p hp => by
        obtain ⟨hpV, hp2⟩ := mem_powersetCard.mp hp
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp2
        have haP2 : a ∈ P2 := (mem_sdiff.mp (hpV (mem_insert_self _ _))).1
        have hbP2 : b ∈ P2 := (mem_sdiff.mp (hpV (mem_insert_of_mem (mem_singleton_self _)))).1
        refine hP2_complete hx0P2 a (mem_filter.mp haP2).1 b (mem_filter.mp hbP2).1 hab ?_
        rintro ⟨haT, hbT⟩; simp only [hT1_triple, mem_insert, mem_singleton] at haT hbT
        rw [hP2_eq_er] at haP2 hbP2
        have ha_eq : a = x0 := (haT.resolve_left (mem_erase.mp (mem_of_mem_erase haP2)).1).resolve_left (mem_erase.mp haP2).1
        have hb_eq : b = x0 := (hbT.resolve_left (mem_erase.mp (mem_of_mem_erase hbP2)).1).resolve_left (mem_erase.mp hbP2).1
        exact hab (ha_eq.trans hb_eq.symm)
      have hw_le3 : S5P2.card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5)
      by_cases hw0 : S5P2.card = 0
      · have hG5_ge5 : 5 ≤ G5.card := by
          have hsub : V5.powersetCard 2 ⊆ G5 ∪ ((univ.image cycE).filter fun e => e ⊆ P2) := fun p hp => by
            by_cases hC : p ∈ univ.image cycE
            · exact mem_union_right _ (mem_filter.mpr ⟨hC, (mem_powersetCard.mp hp).1.trans sdiff_subset⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hP2_allG2 p hp, hC⟩, (mem_powersetCard.mp hp).1⟩)
          have h10 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_powersetCard, hV5_card, hw0] at h10
          have hch : (5 - 0 : ℕ).choose 2 = 10 := by decide
          omega
        obtain ⟨e1, he1, e2, he2, hdisj12⟩ := max_match_ge2_fin5 V5 (by omega) G5
          (fun e he => ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2, (mem_filter.mp he).2⟩) hG5_ge5
        have hne12 : e1 ≠ e2 := fun h => by
          obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he1).1).1).2]; omega : 0 < e1.card)
          exact disjoint_left.mp hdisj12 hx (h ▸ hx)
        have h2le : 2 ≤ M5_rest.card := by
          have hval : isMatch ({e1, e2} : Finset (Finset (Fin 13))) :=
            ⟨insert_subset he1 (singleton_subset_iff.mpr he2), fun a ha b hb hne => by
              simp only [mem_insert, mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hne
              · exact hdisj12
              · exact hdisj12.symm
              · exact absurd rfl hne⟩
          have := hM5r_max {e1, e2} hval; rwa [card_pair hne12] at this
        omega
      · by_cases hw1 : S5P2.card = 1
        · have hV4 : V5.card = 4 := by omega
          obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < V5.card)
          obtain ⟨p2, hp2⟩ := card_pos.mp (by rw [card_erase_of_mem hp1, hV4]; omega : 0 < (V5.erase p1).card)
          obtain ⟨p3, p4, hp34, her2'⟩ := card_eq_two.mp (by rw [card_erase_of_mem hp2, card_erase_of_mem hp1, hV4] : ((V5.erase p1).erase p2).card = 2)
          have hp12 : p1 ≠ p2 := (mem_erase.mp hp2).1.symm
          have hp3m : p3 ∈ (V5.erase p1).erase p2 := by rw [her2']; exact mem_insert_self _ _
          have hp4m : p4 ∈ (V5.erase p1).erase p2 := by rw [her2']; exact mem_insert_of_mem (mem_singleton_self _)
          have hp13 : p1 ≠ p3 := (mem_erase.mp (mem_of_mem_erase hp3m)).1.symm
          have hp23 : p2 ≠ p3 := (mem_erase.mp hp3m).1.symm
          have hp14 : p1 ≠ p4 := (mem_erase.mp (mem_of_mem_erase hp4m)).1.symm
          have hp24 : p2 ≠ p4 := (mem_erase.mp hp4m).1.symm
          have hp1V : p1 ∈ V5 := hp1; have hp2V : p2 ∈ V5 := mem_of_mem_erase hp2
          have hp3V : p3 ∈ V5 := mem_of_mem_erase (mem_of_mem_erase hp3m)
          have hp4V : p4 ∈ V5 := mem_of_mem_erase (mem_of_mem_erase hp4m)
          have hpair_in_G5 : ∀ a b : Fin 13, a ∈ V5 → b ∈ V5 → a ≠ b → {a, b} ∉ univ.image cycE → {a, b} ∈ G5 :=
            fun a b ha hb hab hnotC => mem_filter.mpr ⟨mem_sdiff.mpr
              ⟨hP2_allG2 {a, b} (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair hab⟩), hnotC⟩,
              insert_subset ha (singleton_subset_iff.mpr hb)⟩
          have hC7_deg_le2 : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
              ¬ ({a, b} ∈ univ.image cycE ∧ {a, c} ∈ univ.image cycE ∧ {a, d} ∈ univ.image cycE) := by
            intro a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3⟩
            obtain ⟨i1, _, he1⟩ := mem_image.mp h1; obtain ⟨i2, _, he2⟩ := mem_image.mp h2; obtain ⟨i3, _, he3⟩ := mem_image.mp h3
            have hne12 : i1 ≠ i2 := fun h => by
              have : ({a, b} : Finset (Fin 13)) = {a, c} := he1.symm.trans (h ▸ he2)
              have hb_in : b ∈ ({a, c} : Finset (Fin 13)) := this ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hb_in; rcases hb_in with h' | h'; exact hab h'.symm; exact hbc h'
            have hne13 : i1 ≠ i3 := fun h => by
              have : ({a, b} : Finset (Fin 13)) = {a, d} := he1.symm.trans (h ▸ he3)
              have hb_in : b ∈ ({a, d} : Finset (Fin 13)) := this ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hb_in; rcases hb_in with h' | h'; exact hab h'.symm; exact hbd h'
            have hne23 : i2 ≠ i3 := fun h => by
              have : ({a, c} : Finset (Fin 13)) = {a, d} := he2.symm.trans (h ▸ he3)
              have hc_in : c ∈ ({a, d} : Finset (Fin 13)) := this ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hc_in; rcases hc_in with h' | h'; exact hac h'.symm; exact hcd h'
            have haP : a ∈ P := by
              have ha_in : a ∈ cycE i1 := he1 ▸ mem_insert_self _ _
              simp only [cycE, mem_insert, mem_singleton] at ha_in
              rcases ha_in with rfl | rfl; exact (cyc i1).2; exact (cyc (cycNxt i1)).2
            let ja := cyc.symm ⟨a, haP⟩
            have hjav : (cyc ja).1 = a := by dsimp [ja]; rw [Equiv.apply_symm_apply]
            let jap : Fin 7 := ⟨(ja.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
            have hin2 : ∀ i : Fin 7, a ∈ cycE i → i ∈ ({ja, jap} : Finset (Fin 7)) := fun i hi => by
              simp only [cycE, mem_insert, mem_singleton] at hi
              have hinj : ∀ x y : Fin 7, (cyc x).1 = (cyc y).1 → x = y := fun x y h => cyc.injective (Subtype.ext h)
              rcases hi with h | h
              · exact mem_insert.mpr (Or.inl (hinj i ja (h.symm.trans hjav.symm)))
              · have hn := congrArg Fin.val (hinj (cycNxt i) ja (h.symm.trans hjav.symm))
                dsimp [cycNxt] at hn; exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext (by dsimp [jap]; omega)))
            have hsub3 : ({i1, i2, i3} : Finset (Fin 7)) ⊆ {ja, jap} :=
              insert_subset (hin2 i1 (he1 ▸ mem_insert_self _ _))
                (insert_subset (hin2 i2 (he2 ▸ mem_insert_self _ _)) (singleton_subset_iff.mpr (hin2 i3 (he3 ▸ mem_insert_self _ _))))
            have h3c : ({i1, i2, i3} : Finset (Fin 7)).card = 3 := by rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
            have hle := card_le_card hsub3; have hle2 : ({ja, jap} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
          have hex_pm : (({p1, p2} : Finset (Fin 13)) ∉ univ.image cycE ∧ ({p3, p4} : Finset (Fin 13)) ∉ univ.image cycE) ∨
              (({p1, p3} : Finset (Fin 13)) ∉ univ.image cycE ∧ ({p2, p4} : Finset (Fin 13)) ∉ univ.image cycE) ∨
              (({p1, p4} : Finset (Fin 13)) ∉ univ.image cycE ∧ ({p2, p3} : Finset (Fin 13)) ∉ univ.image cycE) := by
            by_contra hnone; push Not at hnone
            have hm1 : ({p1, p2} : Finset (Fin 13)) ∈ univ.image cycE ∨ ({p3, p4} : Finset (Fin 13)) ∈ univ.image cycE := by
              by_contra h; push Not at h; exact h.2 (hnone.1 h.1)
            have hm2 : ({p1, p3} : Finset (Fin 13)) ∈ univ.image cycE ∨ ({p2, p4} : Finset (Fin 13)) ∈ univ.image cycE := by
              by_contra h; push Not at h; exact h.2 (hnone.2.1 h.1)
            have hm3 : ({p1, p4} : Finset (Fin 13)) ∈ univ.image cycE ∨ ({p2, p3} : Finset (Fin 13)) ∈ univ.image cycE := by
              by_contra h; push Not at h; exact h.2 (hnone.2.2 h.1)
            rcases hm1 with h12 | h34 <;> rcases hm2 with h13 | h24 <;> rcases hm3 with h14 | h23
            · exact hC7_deg_le2 p1 p2 p3 p4 hp12 hp13 hp14 hp23 hp24 hp34 ⟨h12, h13, h14⟩
            · exact hC7_no_K3 p1 p2 p3 hp12 hp13 hp23 ⟨h12, h13, h23⟩
            · exact hC7_no_K3 p1 p2 p4 hp12 hp14 hp24 ⟨h12, h14, h24⟩
            · exact hC7_deg_le2 p2 p1 p3 p4 hp12.symm hp23 hp24 hp13 hp14 hp34 ⟨by rwa [pair_comm], h23, h24⟩
            · exact hC7_no_K3 p1 p3 p4 hp13 hp14 hp34 ⟨h13, h14, h34⟩
            · exact hC7_deg_le2 p3 p1 p2 p4 hp13.symm hp23.symm hp34 hp12 hp14 hp24 ⟨by rwa [pair_comm], by rwa [pair_comm], h34⟩
            · exact hC7_deg_le2 p4 p1 p2 p3 hp14.symm hp24.symm hp34.symm hp12 hp13 hp23 ⟨by rwa [pair_comm], by rwa [pair_comm], by rwa [pair_comm]⟩
            · exact hC7_no_K3 p2 p3 p4 hp23 hp24 hp34 ⟨h23, h24, h34⟩
          have h2le : 2 ≤ M5_rest.card := by
            have hmk : ∀ a b c d : Fin 13, a ∈ V5 → b ∈ V5 → c ∈ V5 → d ∈ V5 →
                a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
                ({a, b} : Finset (Fin 13)) ∉ univ.image cycE → ({c, d} : Finset (Fin 13)) ∉ univ.image cycE →
                2 ≤ M5_rest.card := fun a b c d ha hb hc hd hab hac had hbc hbd hcd hn1 hn2 => by
              have hdisj : Disjoint ({a, b} : Finset (Fin 13)) {c, d} := by
                refine disjoint_left.mpr fun x h1 h2 => ?_; simp only [mem_insert, mem_singleton] at h1 h2
                rcases h1 with rfl | rfl <;> rcases h2 with h | h
                · exact hac h
                · exact had h
                · exact hbc h
                · exact hbd h
              have hne : ({a, b} : Finset (Fin 13)) ≠ {c, d} := fun h => disjoint_left.mp hdisj (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
              have hval : isMatch ({{a, b}, {c, d}} : Finset (Finset (Fin 13))) :=
                ⟨insert_subset (hpair_in_G5 a b ha hb hab hn1) (singleton_subset_iff.mpr (hpair_in_G5 c d hc hd hcd hn2)),
                  fun e1 h1 e2 h2 hne' => by
                    simp only [mem_insert, mem_singleton] at h1 h2
                    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                    · exact absurd rfl hne'
                    · exact hdisj
                    · exact hdisj.symm
                    · exact absurd rfl hne'⟩
              have := hM5r_max {{a, b}, {c, d}} hval; rwa [card_pair hne] at this
            rcases hex_pm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hmk p1 p2 p3 p4 hp1V hp2V hp3V hp4V hp12 hp13 hp14 hp23 hp24 hp34 h1 h2
            · exact hmk p1 p3 p2 p4 hp1V hp3V hp2V hp4V hp13 hp12 hp14 hp23.symm hp34 hp24 h1 h2
            · exact hmk p1 p4 p2 p3 hp1V hp4V hp2V hp3V hp14 hp12 hp13 hp24.symm hp34.symm hp23 h1 h2
          omega
        · by_cases hw2 : S5P2.card = 2
          · have hV3 : V5.card = 3 := by omega
            obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < V5.card)
            obtain ⟨p2, p3, hp23, her1'⟩ := card_eq_two.mp (by rw [card_erase_of_mem hp1, hV3] : (V5.erase p1).card = 2)
            have hp2m : p2 ∈ V5.erase p1 := by rw [her1']; exact mem_insert_self _ _
            have hp3m : p3 ∈ V5.erase p1 := by rw [her1']; exact mem_insert_of_mem (mem_singleton_self _)
            have hp12 : p1 ≠ p2 := (mem_erase.mp hp2m).1.symm
            have hp13 : p1 ≠ p3 := (mem_erase.mp hp3m).1.symm
            have hex_e : ∃ e ∈ G5, True := by
              by_contra hnone; push Not at hnone
              have h12 : ({p1, p2} : Finset (Fin 13)) ∈ univ.image cycE := by
                by_contra hnc
                exact hnone {p1, p2} (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hP2_allG2 _ (mem_powersetCard.mpr ⟨insert_subset hp1 (singleton_subset_iff.mpr (mem_of_mem_erase hp2m)), card_pair hp12⟩), hnc⟩, insert_subset hp1 (singleton_subset_iff.mpr (mem_of_mem_erase hp2m))⟩)
              have h13 : ({p1, p3} : Finset (Fin 13)) ∈ univ.image cycE := by
                by_contra hnc
                exact hnone {p1, p3} (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hP2_allG2 _ (mem_powersetCard.mpr ⟨insert_subset hp1 (singleton_subset_iff.mpr (mem_of_mem_erase hp3m)), card_pair hp13⟩), hnc⟩, insert_subset hp1 (singleton_subset_iff.mpr (mem_of_mem_erase hp3m))⟩)
              have h23 : ({p2, p3} : Finset (Fin 13)) ∈ univ.image cycE := by
                by_contra hnc
                exact hnone {p2, p3} (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hP2_allG2 _ (mem_powersetCard.mpr ⟨insert_subset (mem_of_mem_erase hp2m) (singleton_subset_iff.mpr (mem_of_mem_erase hp3m)), card_pair hp23⟩), hnc⟩, insert_subset (mem_of_mem_erase hp2m) (singleton_subset_iff.mpr (mem_of_mem_erase hp3m))⟩)
              exact hC7_no_K3 p1 p2 p3 hp12 hp13 hp23 ⟨h12, h13, h23⟩
            obtain ⟨e0, he0, _⟩ := hex_e
            have h1le : 1 ≤ M5_rest.card := by
              have := hM5r_max {e0} ⟨singleton_subset_iff.mpr he0, fun a ha b hb hne => by rw [mem_singleton.mp ha, mem_singleton.mp hb] at hne; exact absurd rfl hne⟩
              rwa [card_singleton] at this
            omega
          · have hw3 : S5P2.card = 3 := by omega
            have hV2 : V5.card = 2 := by omega
            have hV5_G5 : V5 ∈ G5 := mem_filter.mpr ⟨mem_sdiff.mpr
              ⟨hP2_allG2 V5 (mem_powersetCard.mpr ⟨Subset.rfl, hV2⟩), fun him => by
                obtain ⟨i, _, hi⟩ := mem_image.mp him; exact hcyc_avoid hx0P2 hw3 i hi⟩, Subset.rfl⟩
            have h1le : 1 ≤ M5_rest.card := by
              have := hM5r_max {V5} ⟨singleton_subset_iff.mpr hV5_G5, fun a ha b hb hne => by rw [mem_singleton.mp ha, mem_singleton.mp hb] at hne; exact absurd rfl hne⟩
              rwa [card_singleton] at this
            omega
  let M5 : Finset (Finset (Fin 13)) := insert {v1, q2} (insert {v2, q1} M5_rest)
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if c = c5 then M5 else N0 c ∪ cycEdges c
  have hN0_sub_biU : univ.biUnion N0 ⊆ univ.biUnion N := by
    intro e he; obtain ⟨c, _, hc⟩ := mem_biUnion.mp he
    have hcne : c ≠ c5 := fun h => by rw [h, hN0_c5] at hc; exact notMem_empty _ hc
    exact mem_biUnion.mpr ⟨c, mem_univ _, by dsimp only [N]; rw [if_neg hcne]; exact mem_union_left _ hc⟩
  have hM5_sub_biU : M5 ⊆ univ.biUnion N := fun e he =>
    mem_biUnion.mpr ⟨c5, mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact he⟩
  have hcycE_in_biU : ∀ i : Fin 7, cycE i ∈ univ.biUnion N := fun i =>
    mem_biUnion.mpr ⟨col i, mem_univ _, by
      dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem i)).1).1]
      exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
  have hN0_G2 : ∀ c, N0 c ⊆ G2 := fun c e he => by
    dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · rcases mem_union.mp h1 with ha | hb
      · split_ifs at ha; rw [mem_singleton.mp ha]; exact hv1_G2 q1 hq1_notT; exact absurd ha (notMem_empty _)
      · split_ifs at hb; rw [mem_singleton.mp hb]; exact hv2_G2 q2 (hT12_eq ▸ hq2_notT); exact absurd hb (notMem_empty _)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; exact (hz_spec u (mem_filter.mp hu).1).2.2.1
  have hN0_Q : ∀ c, ∀ e ∈ N0 c, (e ∩ Q).Nonempty := fun c e he => by
    dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
    · rcases mem_union.mp h1 with ha | hb
      · split_ifs at ha; rw [mem_singleton.mp ha]; exact ⟨q1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hq1Q⟩⟩; exact absurd ha (notMem_empty _)
      · split_ifs at hb; rw [mem_singleton.mp hb]; exact ⟨q2, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hq2Q⟩⟩; exact absurd hb (notMem_empty _)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
      exact ⟨z u, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), (hz_spec u (mem_filter.mp hu).1).1⟩⟩
  have hN0_ne_cyc : ∀ c, ∀ e ∈ N0 c, ∀ i : Fin 7, e ≠ cycE i := fun c e he i heq => by
    obtain ⟨q, hq⟩ := hN0_Q c e he
    have hsubP : cycE i ⊆ P := insert_subset (cyc i).2 (singleton_subset_iff.mpr (cyc (cycNxt i)).2)
    exact disjoint_left.mp hPQ_disj (hsubP (heq ▸ (mem_inter.mp hq).1)) (mem_inter.mp hq).2
  have hM5_sub_G2 : M5 ⊆ G2 := insert_subset (hv1_G2 q2 hq2_notT)
    (insert_subset (hv2_G2 q1 (hT12_eq ▸ hq1_notT)) fun e he => (mem_sdiff.mp (mem_filter.mp (hM5r_sub he)).1).1)
  have hM5_notC7 : ∀ e ∈ M5, ∀ i : Fin 7, e ≠ cycE i := fun e he i heq => by
    have hsubP : cycE i ⊆ P := insert_subset (cyc i).2 (singleton_subset_iff.mpr (cyc (cycNxt i)).2)
    rcases mem_insert.mp he with rfl | he1
    · exact disjoint_left.mp hPQ_disj (hsubP (heq ▸ mem_insert_of_mem (mem_singleton_self _))) hq2Q
    · rcases mem_insert.mp he1 with rfl | he2
      · exact disjoint_left.mp hPQ_disj (hsubP (heq ▸ mem_insert_of_mem (mem_singleton_self _))) hq1Q
      · exact (mem_sdiff.mp (mem_filter.mp (hM5r_sub he2)).1).2 (mem_image.mpr ⟨i, mem_univ _, heq.symm⟩)
  refine hno ⟨7, c3, N, hc3, ?_, ?_, ?_, ?_⟩
  · intro c e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
    · have hdisj_12 : Disjoint ({v1, q2} : Finset (Fin 13)) {v2, q1} := by
        refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hv12 h
        · exact disjoint_left.mp hPQ_disj hv1P (h ▸ hq1Q)
        · exact disjoint_right.mp hPQ_disj hq2Q (h ▸ hv2P)
        · exact hq12 h.symm
      have hdisj_1r : ∀ e ∈ M5_rest, Disjoint ({v1, q2} : Finset (Fin 13)) e := fun e he => by
        have heV5 : e ⊆ V5 := (mem_filter.mp (hM5r_sub he)).2
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have hxP2 : x ∈ P2 := (mem_sdiff.mp (heV5 hx2)).1
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · rw [hP2_eq_er] at hxP2; exact (mem_erase.mp (mem_of_mem_erase hxP2)).1 rfl
        · exact disjoint_right.mp hPQ_disj hq2Q (mem_filter.mp hxP2).1
      have hdisj_2r : ∀ e ∈ M5_rest, Disjoint ({v2, q1} : Finset (Fin 13)) e := fun e he => by
        have heV5 : e ⊆ V5 := (mem_filter.mp (hM5r_sub he)).2
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have hxP2 : x ∈ P2 := (mem_sdiff.mp (heV5 hx2)).1
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · rw [hP2_eq_er] at hxP2; exact (mem_erase.mp hxP2).1 rfl
        · exact disjoint_right.mp hPQ_disj hq1Q (mem_filter.mp hxP2).1
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · rcases mem_insert.mp h2' with rfl | h2''; exact hdisj_12; exact hdisj_1r e2 h2''
      · rcases mem_insert.mp h1' with rfl | h1''; exact hdisj_12.symm; exact (hdisj_1r e1 h1'').symm
      · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
        · exact absurd rfl hne
        · exact hdisj_2r e2 h2''
        · exact (hdisj_2r e1 h1'').symm
        · exact hM5r_disj e1 h1'' e2 h2'' hne
    · have hN0_disj : ∀ e1 ∈ N0 c, ∀ e2 ∈ N0 c, e1 ≠ e2 → Disjoint e1 e2 := by
        intro a ha b hb hab; dsimp only [N0] at ha hb
        have h12 : Disjoint ({v1, q1} : Finset (Fin 13)) {v2, q2} := by
          refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hv12 h
          · exact disjoint_left.mp hPQ_disj hv1P (h ▸ hq2Q)
          · exact disjoint_right.mp hPQ_disj hq1Q (h ▸ hv2P)
          · exact hq12 h
        have h1u : ∀ u ∈ S5P2, Disjoint ({v1, q1} : Finset (Fin 13)) {u, z u} := fun u hu => by
          refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hv1_not5 (h ▸ (mem_inter.mp hu).1)
          · exact disjoint_left.mp hPQ_disj hv1P (h ▸ (hz_spec u hu).1)
          · exact disjoint_right.mp hPQ_disj hq1Q (h ▸ (mem_filter.mp (mem_inter.mp hu).2).1)
          · exact hq1_notz (mem_image.mpr ⟨u, hu, h.symm⟩)
        have h2u : ∀ u ∈ S5P2, Disjoint ({v2, q2} : Finset (Fin 13)) {u, z u} := fun u hu => by
          refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hv2_not5 (h ▸ (mem_inter.mp hu).1)
          · exact disjoint_left.mp hPQ_disj hv2P (h ▸ (hz_spec u hu).1)
          · exact disjoint_right.mp hPQ_disj hq2Q (h ▸ (mem_filter.mp (mem_inter.mp hu).2).1)
          · exact hq2_notz (mem_image.mpr ⟨u, hu, h.symm⟩)
        rcases mem_union.mp ha with ha' | ha' <;> rcases mem_union.mp hb with hb' | hb'
        · rcases mem_union.mp ha' with ha1 | ha2 <;> rcases mem_union.mp hb' with hb1 | hb2
          · split_ifs at ha1 hb1; rw [mem_singleton.mp ha1, mem_singleton.mp hb1] at hab; exact absurd rfl hab; exact absurd ha1 (notMem_empty _)
          · split_ifs at ha1; split_ifs at hb2; rw [mem_singleton.mp ha1, mem_singleton.mp hb2]; exact h12; exact absurd hb2 (notMem_empty _); exact absurd ha1 (notMem_empty _)
          · split_ifs at ha2; split_ifs at hb1; rw [mem_singleton.mp ha2, mem_singleton.mp hb1]; exact h12.symm; exact absurd hb1 (notMem_empty _); exact absurd ha2 (notMem_empty _)
          · split_ifs at ha2 hb2; rw [mem_singleton.mp ha2, mem_singleton.mp hb2] at hab; exact absurd rfl hab; exact absurd ha2 (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb'
          rcases mem_union.mp ha' with ha1 | ha2
          · split_ifs at ha1; rw [mem_singleton.mp ha1]; exact h1u u (mem_filter.mp hu).1; exact absurd ha1 (notMem_empty _)
          · split_ifs at ha2; rw [mem_singleton.mp ha2]; exact h2u u (mem_filter.mp hu).1; exact absurd ha2 (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha'
          rcases mem_union.mp hb' with hb1 | hb2
          · split_ifs at hb1; rw [mem_singleton.mp hb1]; exact (h1u u (mem_filter.mp hu).1).symm; exact absurd hb1 (notMem_empty _)
          · split_ifs at hb2; rw [mem_singleton.mp hb2]; exact (h2u u (mem_filter.mp hu).1).symm; exact absurd hb2 (notMem_empty _)
        · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp ha'; obtain ⟨u2, hu2, rfl⟩ := mem_image.mp hb'
          have hu12 : u1 ≠ u2 := fun h => hab (by rw [h])
          have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
          refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hu12 h
          · exact disjoint_left.mp hPQ_disj (mem_filter.mp (mem_inter.mp (mem_filter.mp hu1).1).2).1 (h ▸ (hz_spec u2 (mem_filter.mp hu2).1).1)
          · exact disjoint_right.mp hPQ_disj (hz_spec u1 (mem_filter.mp hu1).1).1 (h ▸ (mem_filter.mp (mem_inter.mp (mem_filter.mp hu2).1).2).1)
          · exact hz12 h
      have hN0_disj_cyc : ∀ a ∈ N0 c, ∀ f ∈ cycEdges c, Disjoint a f := by
        intro a ha f hf; obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
        have hc : col i = c := (mem_filter.mp hi).2
        have hnotf := (mem_sdiff.mp (hcol_mem i)).2; rw [hc] at hnotf
        refine disjoint_left.mpr fun x hx1 hx2 => ?_; simp only [cycE, mem_insert, mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact hnotf (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hx1⟩)))
        · exact hnotf (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hx1⟩)))
      rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
      · exact hN0_disj e1 h1' e2 h2' hne
      · exact hN0_disj_cyc e1 h1' e2 h2'
      · exact (hN0_disj_cyc e2 h2' e1 h1').symm
      · exact hcycEdges_disj c e1 h1' e2 h2' hne
  · intro A e he
    have hdisjS : Disjoint e (S (c3 A)) := by
      dsimp only [N] at he; split_ifs at he with hc5
      · rw [hc5]
        rcases mem_insert.mp he with rfl | he1
        · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact hv1_not5 hS'; exact hq2_not5 hS'
        · rcases mem_insert.mp he1 with rfl | he2
          · refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hv2_not5 hS'; exact hq1_not5 hS'
          · exact disjoint_left.mpr fun x hx hx5 => (mem_sdiff.mp ((mem_filter.mp (hM5r_sub he2)).2 hx)).2 hx5
      · rcases mem_union.mp he with h1 | h2
        · dsimp only [N0] at h1; rcases mem_union.mp h1 with h1' | h1'
          · rcases mem_union.mp h1' with ha | hb
            · split_ifs at ha with hcc
              · rw [mem_singleton.mp ha, hcc]
                refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl; exact hcq1_ne1 ((hv1_S_iff cq1).mp hS'); exact hq1_notc hS'
              · exact absurd ha (notMem_empty _)
            · split_ifs at hb with hcc
              · rw [mem_singleton.mp hb, hcc]
                refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl; exact hcq2_ne1 (hc12_eq ▸ (hv2_S_iff cq2).mp hS'); exact hq2_notc hS'
              · exact absurd hb (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1'; rw [← (mem_filter.mp hu).2]
            refine disjoint_left.mpr fun x hx hS' => ?_; simp only [mem_insert, mem_singleton] at hx
            rcases hx with hxu | hxz
            · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.2.1 (hxu ▸ hS')
            · exact (hz_spec u (mem_filter.mp hu).1).2.2.2.2.2 (hxz ▸ hS')
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
          have hc : col i = c3 A := (mem_filter.mp hi).2
          have hnotf := (mem_sdiff.mp (hcol_mem i)).2; rw [hc] at hnotf
          refine disjoint_left.mpr fun x hxe hxS => ?_; simp only [cycE, mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact hnotf (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
          · exact hnotf (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
    exact hdisjS.symm.mono_left fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
  · intro v
    have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
      fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
    by_cases hvP : v ∈ P
    · let j := cyc.symm ⟨v, hvP⟩
      have hjv : (cyc j).1 = v := by dsimp [j]; rw [Equiv.apply_symm_apply]
      let jprev : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
      have he12_ne : cycE j ≠ cycE jprev := fun h => by
        have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
      by_cases hv1eq : v = v1
      · have hne_q : ({v1, q2} : Finset (Fin 13)) ≠ {v1, q1} := fun heq => by
          have hq2in : q2 ∈ ({v1, q1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hq2in
          rcases hq2in with h | h; exact disjoint_left.mp hPQ_disj hv1P (h ▸ hq2Q); exact hq12 h.symm
        have h4sub : ({({v1, q2} : Finset (Fin 13)), {v1, q1}, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv1_G2 q2 hq2_notT, hv1eq.symm ▸ mem_insert_self _ _⟩, hM5_sub_biU (mem_insert_self _ _)⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv1_G2 q1 hq1_notT, hv1eq.symm ▸ mem_insert_self _ _⟩,
              hN0_sub_biU (mem_biUnion.mpr ⟨cq1, mem_univ _, mem_union_left _ (mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _))⟩)⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
        have h4card : ({({v1, q2} : Finset (Fin 13)), {v1, q1}, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 4 := by
          have hq1_inN0 : ({v1, q1} : Finset (Fin 13)) ∈ N0 cq1 :=
            mem_union_left _ (mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _))
          rw [card_insert_of_notMem (by simp [hne_q, hM5_notC7 _ (mem_insert_self _ _) j, hM5_notC7 _ (mem_insert_self _ _) jprev]),
              card_insert_of_notMem (by simp [hN0_ne_cyc cq1 _ hq1_inN0 j, hN0_ne_cyc cq1 _ hq1_inN0 jprev]),
              card_pair he12_ne]
        have h4le : 4 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h4card ▸ card_le_card h4sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          have hd1 : d3 v = 1 := by rw [hv1eq]; exact hv1_d1
          have hdeg := hG2_deg v; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      · by_cases hv2eq : v = v2
        · have hne_q : ({v2, q1} : Finset (Fin 13)) ≠ {v2, q2} := fun heq => by
            have hq1in : q1 ∈ ({v2, q2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hq1in
            rcases hq1in with h | h; exact disjoint_left.mp hPQ_disj hv2P (h ▸ hq1Q); exact hq12 h
          have h4sub : ({({v2, q1} : Finset (Fin 13)), {v2, q2}, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv2_G2 q1 (hT12_eq ▸ hq1_notT), hv2eq.symm ▸ mem_insert_self _ _⟩,
                hM5_sub_biU (mem_insert_of_mem (mem_insert_self _ _))⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hv2_G2 q2 (hT12_eq ▸ hq2_notT), hv2eq.symm ▸ mem_insert_self _ _⟩,
                hN0_sub_biU (mem_biUnion.mpr ⟨cq2, mem_univ _, mem_union_left _ (mem_union_right _ (by rw [if_pos rfl]; exact mem_singleton_self _))⟩)⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
          have h4card : ({({v2, q1} : Finset (Fin 13)), {v2, q2}, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 4 := by
            have hq2_inN0 : ({v2, q2} : Finset (Fin 13)) ∈ N0 cq2 :=
              mem_union_left _ (mem_union_right _ (by rw [if_pos rfl]; exact mem_singleton_self _))
            rw [card_insert_of_notMem (by simp [hne_q, hM5_notC7 _ (mem_insert_of_mem (mem_insert_self _ _)) j, hM5_notC7 _ (mem_insert_of_mem (mem_insert_self _ _)) jprev]),
                card_insert_of_notMem (by simp [hN0_ne_cyc cq2 _ hq2_inN0 j, hN0_ne_cyc cq2 _ hq2_inN0 jprev]),
                card_pair he12_ne]
          have h4le : 4 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h4card ▸ card_le_card h4sub
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            have hd1 : d3 v = 1 := by rw [hv2eq]; exact hv2_d1
            have hdeg := hG2_deg v; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
        · have hpair_sub : ({cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
          have h2le : 2 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := by
            have := card_le_card hpair_sub; rwa [card_pair he12_ne] at this
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, hP2_d3 v hvP hv1eq hv2eq] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
    · have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hvP
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
        (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, hdQ4 v hvQ])
      omega
  · intro B hB_sub hB_ne
    have hB_rem_sub : (B.erase v1).erase v2 ⊆ V5 \ M5_rest.biUnion id := by
      intro v hv
      obtain ⟨hv2ne, hv'⟩ := mem_erase.mp hv; obtain ⟨hv1ne, hvB⟩ := mem_erase.mp hv'
      have hv_eq13 : 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13 :=
        (mem_filter.mp (hB_sub hvB)).2
      have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
        fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
      have hvP : v ∈ P := by
        by_contra hnotP
        have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hnotP
        have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
          (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, hdQ4 v hvQ])
        omega
      have hvP2 : v ∈ P2 := hP2_eq_er ▸ mem_erase.mpr ⟨hv2ne, mem_erase.mpr ⟨hv1ne, hvP⟩⟩
      let j := cyc.symm ⟨v, hvP⟩
      have hjv : (cyc j).1 = v := by dsimp [j]; rw [Equiv.apply_symm_apply]
      let jprev : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
      have he12_ne : cycE j ≠ cycE jprev := fun h => by
        have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
      have hv_not5 : v ∉ S c5 := fun hv5 => by
        have huS5 : v ∈ S5P2 := mem_inter.mpr ⟨hv5, hvP2⟩
        have he3N0 : ({v, z v} : Finset (Fin 13)) ∈ N0 (cz v) :=
          mem_union_right _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨huS5, rfl⟩, rfl⟩)
        have h3sub : ({({v, z v} : Finset (Fin 13)), cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN0_G2 (cz v) he3N0, mem_insert_self _ _⟩, hN0_sub_biU (mem_biUnion.mpr ⟨cz v, mem_univ _, he3N0⟩)⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
        have h3card : ({({v, z v} : Finset (Fin 13)), cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hN0_ne_cyc (cz v) _ he3N0 j, hN0_ne_cyc (cz v) _ he3N0 jprev]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdP2 v hvP2] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      have hv_notM5r : v ∉ M5_rest.biUnion id := fun hM => by
        obtain ⟨e3, he3, hve3⟩ := mem_biUnion.mp hM
        have he3M5 : e3 ∈ M5 := mem_insert_of_mem (mem_insert_of_mem he3)
        have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩, hM5_sub_biU he3M5⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 j, hjv ▸ mem_insert_self _ _⟩, hcycE_in_biU j⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcyc_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, hcycE_in_biU jprev⟩
        have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hM5_notC7 e3 he3M5 j, hM5_notC7 e3 he3M5 jprev]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdP2 v hvP2] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvP2, hv_not5⟩, hv_notM5r⟩
    have hB_rem_le1 : ((B.erase v1).erase v2).card ≤ 1 := (card_le_card hB_rem_sub).trans hV5_rem_le1
    have hv12_notG2 : ({v1, v2} : Finset (Fin 13)) ∉ G2 := fun h =>
      ((hG2_iff v1 v2 hv12).mp h) T1.1 T1.2 ⟨hv1_T1, hv2T1⟩
    have hdeg_le_rem : ∀ x ∈ B, (x = v1 ∨ x = v2) →
        (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ ((B.erase v1).erase v2).card := by
      intro x hxB hx12
      refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
      · intro e he
        obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
        obtain ⟨heM, he2⟩ := mem_filter.mp (mem_sdiff.mp he1).1
        have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
        simp only [hne, ↓reduceDIte]
        obtain ⟨hyx, hye⟩ := mem_erase.mp hne.choose_spec
        have hyB : hne.choose ∈ B := heB hye
        have heG2 : e ∈ G2 := mem_filter.mpr ⟨hML heM, he2⟩
        have he_eq : e = {x, hne.choose} := (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [card_pair hyx.symm, he2])).symm
        rcases hx12 with rfl | rfl
        · have hy2 : hne.choose ≠ v2 := fun h => hv12_notG2 (by rw [← h, ← he_eq]; exact heG2)
          exact mem_erase.mpr ⟨hy2, mem_erase.mpr ⟨hyx, hyB⟩⟩
        · have hy1 : hne.choose ≠ v1 := fun h => hv12_notG2 (by rw [pair_comm, ← h, ← he_eq]; exact heG2)
          exact mem_erase.mpr ⟨hyx, mem_erase.mpr ⟨hy1, hyB⟩⟩
      · intro e1 he1 e2 he2 hEq
        obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1; obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
        have h12 : e1.card = 2 := (mem_filter.mp (mem_sdiff.mp he1').1).2
        have h22 : e2.card = 2 := (mem_filter.mp (mem_sdiff.mp he2').1).2
        have hne1 : (e1.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1, h12]; omega)
        have hne2 : (e2.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx2, h22]; omega)
        simp only [hne1, hne2, ↓reduceDIte] at hEq
        obtain ⟨hy1, hy1e⟩ := mem_erase.mp hne1.choose_spec
        obtain ⟨hy2, hy2e⟩ := mem_erase.mp hne2.choose_spec
        have h1eq : e1 = {x, hne1.choose} := (eq_of_subset_of_card_le (insert_subset hx1 (singleton_subset_iff.mpr hy1e)) (by rw [card_pair hy1.symm, h12])).symm
        have h2eq : e2 = {x, hne2.choose} := (eq_of_subset_of_card_le (insert_subset hx2 (singleton_subset_iff.mpr hy2e)) (by rw [card_pair hy2.symm, h22])).symm
        rw [h1eq, h2eq, hEq]
    by_cases hv1B : v1 ∈ B
    · exact ⟨v1, hv1B, (hdeg_le_rem v1 hv1B (Or.inl rfl)).trans hB_rem_le1⟩
    · by_cases hv2B : v2 ∈ B
      · exact ⟨v2, hv2B, (hdeg_le_rem v2 hv2B (Or.inr rfl)).trans hB_rem_le1⟩
      · have hB_eq : (B.erase v1).erase v2 = B := by rw [erase_eq_of_notMem hv1B, erase_eq_of_notMem hv2B]
        have hB_le1 : B.card ≤ 1 := hB_eq ▸ hB_rem_le1
        obtain ⟨x, hxB⟩ := hB_ne
        refine ⟨x, hxB, ?_⟩
        have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B.erase x).card := by
          refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
          · intro e he; obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
            have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he1).1).2
            have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
            simp only [hne, ↓reduceDIte]; obtain ⟨hyx, hye⟩ := mem_erase.mp hne.choose_spec
            exact mem_erase.mpr ⟨hyx, heB hye⟩
          · intro e1 he1 e2 he2 hEq
            obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1; obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
            have h12 : e1.card = 2 := (mem_filter.mp (mem_sdiff.mp he1').1).2
            have h22 : e2.card = 2 := (mem_filter.mp (mem_sdiff.mp he2').1).2
            have hne1 : (e1.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1, h12]; omega)
            have hne2 : (e2.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx2, h22]; omega)
            simp only [hne1, hne2, ↓reduceDIte] at hEq
            obtain ⟨hy1, hy1e⟩ := mem_erase.mp hne1.choose_spec
            obtain ⟨hy2, hy2e⟩ := mem_erase.mp hne2.choose_spec
            have h1eq : e1 = {x, hne1.choose} := (eq_of_subset_of_card_le (insert_subset hx1 (singleton_subset_iff.mpr hy1e)) (by rw [card_pair hy1.symm, h12])).symm
            have h2eq : e2 = {x, hne2.choose} := (eq_of_subset_of_card_le (insert_subset hx2 (singleton_subset_iff.mpr hy2e)) (by rw [card_pair hy2.symm, h22])).symm
            rw [h1eq, h2eq, hEq]
        rw [card_erase_of_mem hxB] at hsub; omega


theorem h4_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro L L3 d3 P hsize hlin hcov hb3 hM h12 _hmax4 hd4 hP7 hn3 hcol7
  obtain ⟨M, hML, hL3M, _hMdeg, hno⟩ := hM
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol7
  let Q : Finset (Fin 13) := univ.filter fun v => 3 ≤ d3 v
  let G2 : Finset (Finset (Fin 13)) := L.filter fun e => e.card = 2
  have ctx := h4_build_ctx L M c3 S hsize hlin hcov hb3 hML hL3M hno h12 hd4 hP7 hn3 hc3 hS hScard
  by_cases h4a : ∃ vstar ∈ P, d3 vstar = 0
  · exact h4a_proof L M c3 S ctx h4a
  · obtain ⟨v1, v2, T1, T2, bctx⟩ := h4b_build_ctx L M c3 S ctx h4a
    let P2 := P.filter fun v => d3 v = 2
    let c1 := c3 T1; let c2 := c3 T2
    by_cases hb1 : (c1 = 5 ∧ c2 = 6) ∨ (c1 = 6 ∧ c2 = 5)
    · exact h4b_branch1 L M c3 S ctx v1 v2 T1 T2 bctx hb1
    · have hS5_card := bctx.hS5_card; have hS6_card := bctx.hS6_card
      have hv1_S_iff := bctx.hv1_S_iff; have hv2_S_iff := bctx.hv2_S_iff
      have hcol_card3 := ctx.hcol_card3; have hP2_eq_er := bctx.hP2_eq_er
      have hPQ_disj := ctx.hPQ_disj; have hPQ_union := ctx.hPQ_union
      have h3_L3 := ctx.h3_L3; have hT2_eq := bctx.hT2_eq
      have hv12 := bctx.hv12; have hv1_T1 := bctx.hv1_T1
      have hex_c5 : ∃ c5 : Fin 7, (S c5).card = 3 ∧ v1 ∉ S c5 ∧ v2 ∉ S c5 := by
        by_cases h5 : v1 ∉ S 5 ∧ v2 ∉ S 5
        · exact ⟨5, hS5_card, h5.1, h5.2⟩
        · refine ⟨6, hS6_card, ?_, ?_⟩
          · intro h6
            have hc16 : c1 = 6 := ((hv1_S_iff 6).mp h6).symm
            by_cases hv15 : v1 ∈ S 5
            · exact absurd (((hv1_S_iff 5).mp hv15).trans hc16) (by decide)
            · have hv25 : v2 ∈ S 5 := by by_contra h; exact h5 ⟨hv15, h⟩
              exact hb1 (Or.inr ⟨hc16, ((hv2_S_iff 5).mp hv25).symm⟩)
          · intro h6
            have hc26 : c2 = 6 := ((hv2_S_iff 6).mp h6).symm
            by_cases hv25 : v2 ∈ S 5
            · exact absurd (((hv2_S_iff 5).mp hv25).trans hc26) (by decide)
            · have hv15 : v1 ∈ S 5 := by by_contra h; exact h5 ⟨h, hv25⟩
              exact hb1 (Or.inl ⟨((hv1_S_iff 5).mp hv15).symm, hc26⟩)
      obtain ⟨c5, hSc5, hv1_not5, hv2_not5⟩ := hex_c5
      obtain ⟨A5, hA5c, hA5eq⟩ := hcol_card3 c5 hSc5
      have hc1_ne5 : c1 ≠ c5 := fun h => hv1_not5 ((hv1_S_iff c5).mpr h.symm)
      have hc2_ne5 : c2 ≠ c5 := fun h => hv2_not5 ((hv2_S_iff c5).mpr h.symm)
      have hS5P_eq : S c5 ∩ P = S c5 ∩ P2 := by
        rw [show P2 = (P.erase v1).erase v2 from hP2_eq_er]
        ext x; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨hx5, hxP⟩; exact ⟨hx5, fun h => hv2_not5 (h ▸ hx5), fun h => hv1_not5 (h ▸ hx5), hxP⟩
        · rintro ⟨hx5, _, _, hxP⟩; exact ⟨hx5, hxP⟩
      let S5P2 := S c5 ∩ P2
      let C5 : Finset (Fin 7) := (univ.erase c5).erase c1
      have hC5_card : C5.card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_ne5, mem_univ _⟩), card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin]
      have hS5Q_card : (S c5 ∩ Q).card = 3 - S5P2.card := by
        have h := card_union_of_disjoint (s := A5.1 ∩ P) (t := A5.1 ∩ Q) (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A5.1 A5.2, ← hA5eq, hS5P_eq] at h
        dsimp only [S5P2]; omega
      by_cases hv2T1 : v2 ∉ T1.1
      · exact h4b_branch2a L M c3 S ctx v1 v2 T1 T2 bctx c5 A5 hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hC5_card hS5Q_card hv2T1
      · push Not at hv2T1
        have hT12_eq : T1 = T2 := Subtype.ext (mem_singleton.mp (hT2_eq ▸ mem_filter.mpr ⟨T1.2, hv2T1⟩))
        have hc12_eq : c1 = c2 := congrArg c3 hT12_eq
        have her2 : ((T1.1.erase v1).erase v2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2T1⟩), card_erase_of_mem hv1_T1, h3_L3 T1.1 T1.2]
        obtain ⟨x0, hx0_eq⟩ := card_eq_one.mp her2
        have hx0_mem : x0 ∈ (T1.1.erase v1).erase v2 := by rw [hx0_eq]; exact mem_singleton_self _
        obtain ⟨hx0_ne2, hx0_mem1⟩ := mem_erase.mp hx0_mem
        obtain ⟨hx0_ne1, hx0_T1⟩ := mem_erase.mp hx0_mem1
        have hT1_triple : T1.1 = {v1, v2, x0} := by
          have hsub : ({v1, v2, x0} : Finset (Fin 13)) ⊆ T1.1 := insert_subset hv1_T1 (insert_subset hv2T1 (singleton_subset_iff.mpr hx0_T1))
          have hcard3 : ({v1, v2, x0} : Finset (Fin 13)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hv12, hx0_ne1.symm]), card_pair hx0_ne2.symm]
          exact (eq_of_subset_of_card_le hsub (by rw [hcard3, h3_L3 T1.1 T1.2])).symm
        by_cases h2bi : x0 ∈ Q ∧ 1 ≤ S5P2.card
        · exact h4b_branch2bi L M c3 S ctx v1 v2 T1 T2 bctx c5 A5 hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hC5_card hS5Q_card hv2T1 hT12_eq hc12_eq x0 hx0_ne2 hx0_ne1 hx0_T1 hT1_triple h2bi
        · exact h4b_branch2bii L M c3 S ctx v1 v2 T1 T2 bctx c5 A5 hSc5 hv1_not5 hv2_not5 hA5c hA5eq hc1_ne5 hc2_ne5 hS5P_eq hS5Q_card hv2T1 hT12_eq hc12_eq x0 hx0_ne2 hx0_ne1 hx0_T1 hT1_triple h2bi

end E19H1R1H3H4

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  exact E19H1R1H3H4.h4_solution
