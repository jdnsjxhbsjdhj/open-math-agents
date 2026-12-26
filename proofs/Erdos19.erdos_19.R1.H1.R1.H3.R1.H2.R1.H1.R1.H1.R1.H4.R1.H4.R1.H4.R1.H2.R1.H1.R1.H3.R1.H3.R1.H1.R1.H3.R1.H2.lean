import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2`

Pure graph-theoretic closure of `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 2`:
1. Every `v ∈ P` has `d_3(v) = 2`, `Q = Q_4 (4) ∪ Q_3 (2)`, and `∑_{t ∈ L_3} C(|t ∩ P|, 2) ≤ 7`,
   so `G_2[P]` satisfies Chvátal's condition on `Fin 7` and has a Hamiltonian cycle `C_7`.
2. Pick `c5 ∈ {5, 6}` with `|S(c5) ∩ Q_3| ≤ 1`. Pre-cover `u_cov ⊆ S(c5) ∩ P` with `0`, `1`, or `2`
   `P-Q` edges `N_0` in `Fin 7 \ {c5}` so `|(S(c5) ∩ (P ∪ Q_3)) \ u_cov| ≤ 1`.
3. Color `C_7` into `Fin 7 \ {c5}` avoiding `N_0` on `u_cov` via the odd-cycle parity list-coloring lemma.
4. Take a maximum matching `M_5` in Color `c5` on `((P ∪ Q_3) \ u_cov) \ S(c5)` avoiding `C_7`.
5. Every tight set `B` lies in `((P ∪ Q_3) \ u_cov) \ Cov(M_5)`, so `|B ∩ S(c5)| ≤ 1` and
   `B \ S(c5)` is independent in `G_2 \ ⋃ N`, hence `B` has a vertex of `B`-degree `≤ 1`.
-/

namespace E19H1R1H3H2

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

set_option maxHeartbeats 1600000 in
theorem h2_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro L L3 d3 P hsize hlin hcov hb3 hM h12 _hmax4 hd4 hP7 hn3 hcol7
  obtain ⟨M, hML, hL3M, _hMdeg, hno⟩ := hM
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol7
  -- Basic triple & degree counting
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb =>
    le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2
  have hsum36 : ∑ v : Fin 13, d3 v = 36 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp
    rw [h1, sum_congr rfl h3_L3, sum_const, smul_eq_mul, h12]
  let Q := univ.filter fun v : Fin 13 => 3 ≤ d3 v
  let Q3 := univ.filter fun v : Fin 13 => d3 v = 3
  let Q4 := univ.filter fun v : Fin 13 => d3 v = 4
  have hPQ_disj : Disjoint P Q := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hQ6 : Q.card = 6 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ_union, card_univ, Fintype.card_fin, hP7] at h; omega
  have hQ34_disj : Disjoint Q3 Q4 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hQ34_union : Q3 ∪ Q4 = Q := by
    ext v; simp only [Q, Q3, Q4, mem_union, mem_filter, mem_univ, true_and]
    have := hd4 v; omega
  have hQ4_card : Q4.card = 4 := by
    have h := card_union_of_disjoint hQ34_disj
    rw [hQ34_union, hQ6, hn3] at h; omega
  have hsumQ22 : ∑ v ∈ Q, d3 v = 22 := by
    rw [← hQ34_union, sum_union hQ34_disj]
    have h3 : ∑ v ∈ Q3, d3 v = 6 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, hn3]
    have h4 : ∑ v ∈ Q4, d3 v = 16 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, hQ4_card]
    omega
  have hsumP14 : ∑ v ∈ P, d3 v = 14 := by
    have hsp := sum_union (f := d3) hPQ_disj
    rw [hPQ_union, hsum36, hsumQ22] at hsp; omega
  have hdP2 : ∀ v ∈ P, d3 v = 2 := by
    intro v hv; by_contra hne
    have hlt : d3 v < 2 := by have := (mem_filter.mp hv).2; omega
    have hltS := sum_lt_sum (s := P) (f := d3) (g := fun _ => 2)
      (fun u hu => (mem_filter.mp hu).2) ⟨v, hv, hlt⟩
    rw [sum_const, smul_eq_mul, hP7] at hltS; omega
  -- Graph G2 characterization & degrees
  let G2 := L.filter fun e => e.card = 2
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
        obtain ⟨he1G, hv1⟩ := mem_filter.mp he1
        obtain ⟨he2G, hv2⟩ := mem_filter.mp he2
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
        obtain ⟨huv, hut1⟩ := mem_erase.mp hu1
        obtain ⟨_, hut2⟩ := mem_erase.mp hu2
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hut1, hut2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩))
        have h2 := card_le_card hsub; rw [card_pair huv] at h2
        have h1 := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
        omega
    have hdisj : Disjoint (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t)
        (univ.filter fun u : Fin 13 => u ≠ v ∧ ∀ t ∈ L3, ¬ (v ∈ t ∧ u ∈ t)) := by
      refine disjoint_filter.mpr fun u _ h1 h2 => ?_
      obtain ⟨_, t, ht, hvt, hut⟩ := h1; exact h2.2 t ht ⟨hvt, hut⟩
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
  -- Step 1: Bound missing P-pairs ≤ 7 and prove G2[P] has a Hamiltonian cycle C_7!
  have hqpb_le15 : ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 15 := by
    have h1 : ∀ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 = ((t ∩ Q).powersetCard 2).card := fun t _ => by
      rw [card_powersetCard, Nat.choose_two_right]
    rw [sum_congr rfl h1, ← card_biUnion]
    · have hsub : L3.biUnion (fun t => (t ∩ Q).powersetCard 2) ⊆ Q.powersetCard 2 :=
        biUnion_subset.mpr fun t _ => powersetCard_mono inter_subset_right
      exact (card_le_card hsub).trans (by rw [card_powersetCard, hQ6]; decide)
    · intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1
      obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2
      have hsub : p ⊆ t1 ∩ t2 := subset_inter (hp1s.trans inter_subset_left) (hp2s.trans inter_subset_left)
      have h2 := card_le_card hsub; rw [hp1c] at h2
      have h1' := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne; omega
  have hsum_tQ : ∑ t ∈ L3, (t ∩ Q).card = 22 := by
    have h1 : ∑ v ∈ Q, d3 v = ∑ t ∈ L3, (t ∩ Q).card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp [mem_inter, and_comm]
    rw [← h1, hsumQ22]
  have hsum_pPairs_le7 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 ≤ 7 := by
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
      obtain ⟨huv, hu1'⟩ := mem_erase.mp hu1
      obtain ⟨_, hu2'⟩ := mem_erase.mp hu2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1').1, (mem_inter.mp hu2').1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩))
      have h2 := card_le_card hsub; rw [card_pair huv] at h2
      have h1 := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
      omega
  have hnonP_le4 : ∀ v ∈ P, nonP v ≤ 4 := by
    intro v hvP; rw [hnonP_eq v hvP]
    calc ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1)
        ≤ ∑ _t ∈ L3.filter (fun t => v ∈ t), 2 := sum_le_sum fun t ht => by
          have := (card_le_card (inter_subset_left (s₁ := t) (s₂ := P))).trans (le_of_eq (h3_L3 t (mem_filter.mp ht).1)); omega
      _ = 4 := by rw [sum_const, smul_eq_mul]; change d3 v * 2 = 4; rw [hdP2 v hvP]
  let eP : Fin 7 ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP7])).symm
  let adjP : Fin 7 → Fin 7 → Prop := fun i j => i ≠ j ∧ {(eP i).1, (eP j).1} ∈ G2
  have hP_sym : ∀ i j, adjP i j → adjP j i := fun i j ⟨hne, h1⟩ => ⟨hne.symm, by rwa [pair_comm]⟩
  have hP_irr : ∀ i, ¬ adjP i i := fun i ⟨h, _⟩ => h rfl
  have hdegP_eq : ∀ i : Fin 7, (univ.filter fun j : Fin 7 => adjP i j).card = 6 - nonP (eP i).1 := by
    intro i
    let v := (eP i).1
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
    have hnon_eq : (univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∉ G2).card = nonP v := by
      refine card_bij (fun j _ => (eP j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, hji, hng⟩ := mem_filter.mp hj
        have hvj : (eP j).1 ≠ v := fun h => hji (eP.injective (Subtype.ext h))
        have hex3 : ∃ t ∈ L3, v ∈ t ∧ (eP j).1 ∈ t := by
          by_contra hno3
          exact hng ((hG2_iff v (eP j).1 hvj.symm).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
        exact mem_filter.mpr ⟨(eP j).2, hvj, hex3⟩
      · intro j1 _ j2 _ h; exact eP.injective (Subtype.ext h)
      · intro u hu
        obtain ⟨huP, huv, t, htL3, hvt, hut⟩ := mem_filter.mp hu
        let j := eP.symm ⟨u, huP⟩
        have hjv : (eP j).1 = u := by dsimp [j]; rw [Equiv.apply_symm_apply]
        have hji : j ≠ i := fun h => huv (by rw [← hjv, h])
        refine ⟨j, mem_filter.mpr ⟨mem_univ _, hji, fun hg => ((hG2_iff v (eP j).1 (hjv.symm ▸ huv.symm)).mp hg) t htL3 ⟨hvt, hjv ▸ hut⟩⟩, hjv⟩
    have heq_adj : (univ.filter fun j : Fin 7 => adjP i j) = univ.filter fun j : Fin 7 => j ≠ i ∧ {v, (eP j).1} ∈ G2 := by
      ext j; simp only [adjP, v, mem_filter, mem_univ, true_and, ne_comm]
    rw [heq_adj]; change _ = 6 - nonP v; omega
  let Ptri := L3.filter fun t => t ⊆ P
  have hPtri_le2 : Ptri.card ≤ 2 := by
    have h3le : 3 * Ptri.card ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      calc 3 * Ptri.card = ∑ _t ∈ Ptri, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ Ptri, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_congr rfl fun t ht => by
            rw [inter_eq_left.mpr (mem_filter.mp ht).2, h3_L3 t (mem_filter.mp ht).1]
        _ ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hP_min2 : ∀ i : Fin 7, 2 ≤ (univ.filter fun j : Fin 7 => adjP i j).card := fun i => by
    rw [hdegP_eq i]; have := hnonP_le4 (eP i).1 (eP i).2; omega
  have hP_cnt2 : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2).card ≤ 1 := by
    refine card_le_one.mpr fun i1 hi1 i2 hi2 => ?_
    have hn4 : ∀ i : Fin 7, (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2 → nonP (eP i).1 = 4 := fun i hi => by
      rw [hdegP_eq i] at hi; have := hnonP_le4 (eP i).1 (eP i).2; omega
    have hboth_Ptri : ∀ i : Fin 7, nonP (eP i).1 = 4 → ∀ t ∈ L3.filter (fun t => (eP i).1 ∈ t), t ∈ Ptri := by
      intro i h4 t ht
      by_contra hnot
      have hlt3 : (t ∩ P).card ≤ 2 := by
        have hle : (t ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 t (mem_filter.mp ht).1))
        by_contra hge3
        have heq : t ∩ P = t := eq_of_subset_of_card_le inter_subset_left (by rw [h3_L3 t (mem_filter.mp ht).1]; omega)
        exact hnot (mem_filter.mpr ⟨(mem_filter.mp ht).1, heq ▸ inter_subset_right⟩)
      have hsum_lt : ∑ s ∈ L3.filter (fun s => (eP i).1 ∈ s), ((s ∩ P).card - 1) < 4 := by
        have hlt := sum_lt_sum (s := L3.filter fun s => (eP i).1 ∈ s)
          (f := fun s => (s ∩ P).card - 1) (g := fun _ => 2)
          (fun s hs => by have := (card_le_card (inter_subset_left (s₁ := s) (s₂ := P))).trans (le_of_eq (h3_L3 s (mem_filter.mp hs).1)); omega)
          ⟨t, ht, by omega⟩
        rw [sum_const, smul_eq_mul] at hlt
        have hc2 : (L3.filter fun s => (eP i).1 ∈ s).card = 2 := hdP2 (eP i).1 (eP i).2
        omega
      rw [← hnonP_eq (eP i).1 (eP i).2] at hsum_lt; omega
    have hsub1 : L3.filter (fun t => (eP i1).1 ∈ t) ⊆ Ptri := hboth_Ptri i1 (hn4 i1 (mem_filter.mp hi1).2)
    have hsub2 : L3.filter (fun t => (eP i2).1 ∈ t) ⊆ Ptri := hboth_Ptri i2 (hn4 i2 (mem_filter.mp hi2).2)
    have heq1 : L3.filter (fun t => (eP i1).1 ∈ t) = Ptri :=
      eq_of_subset_of_card_le hsub1 (by change Ptri.card ≤ d3 (eP i1).1; rw [hdP2 (eP i1).1 (eP i1).2]; exact hPtri_le2)
    have heq2 : L3.filter (fun t => (eP i2).1 ∈ t) = Ptri :=
      eq_of_subset_of_card_le hsub2 (by change Ptri.card ≤ d3 (eP i2).1; rw [hdP2 (eP i2).1 (eP i2).2]; exact hPtri_le2)
    have hPtri2 : Ptri.card = 2 := by rw [← heq1]; exact hdP2 (eP i1).1 (eP i1).2
    obtain ⟨T1, T2, hT12, hPeq⟩ := card_eq_two.mp hPtri2
    have h1T1 : (eP i1).1 ∈ T1 := (mem_filter.mp (show T1 ∈ L3.filter fun t => (eP i1).1 ∈ t by rw [heq1, hPeq]; exact mem_insert_self _ _)).2
    have h1T2 : (eP i1).1 ∈ T2 := (mem_filter.mp (show T2 ∈ L3.filter fun t => (eP i1).1 ∈ t by rw [heq1, hPeq]; exact mem_insert_of_mem (mem_singleton_self _))).2
    have h2T1 : (eP i2).1 ∈ T1 := (mem_filter.mp (show T1 ∈ L3.filter fun t => (eP i2).1 ∈ t by rw [heq2, hPeq]; exact mem_insert_self _ _)).2
    have h2T2 : (eP i2).1 ∈ T2 := (mem_filter.mp (show T2 ∈ L3.filter fun t => (eP i2).1 ∈ t by rw [heq2, hPeq]; exact mem_insert_of_mem (mem_singleton_self _))).2
    by_contra hne
    have hvne : (eP i1).1 ≠ (eP i2).1 := fun h => hne (eP.injective (Subtype.ext h))
    have hsub : ({(eP i1).1, (eP i2).1} : Finset (Fin 13)) ⊆ T1 ∩ T2 :=
      insert_subset (mem_inter.mpr ⟨h1T1, h1T2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2T1, h2T2⟩))
    have h2 := card_le_card hsub; rw [card_pair hvne] at h2
    have hT1L := (mem_filter.mp (mem_filter.mp (by rw [hPeq]; exact mem_insert_self _ _ : T1 ∈ Ptri)).1).1
    have hT2L := (mem_filter.mp (mem_filter.mp (by rw [hPeq]; exact mem_insert_of_mem (mem_singleton_self _) : T2 ∈ Ptri)).1).1
    have h1 := hlin T1 hT1L T2 hT2L hT12; omega
  have hP_cnt3 : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3).card ≤ 3 := by
    have hge3_in_Ptri : ∀ i : Fin 7, 3 ≤ nonP (eP i).1 → ∃ T ∈ Ptri, (eP i).1 ∈ T := by
      intro i hge3; by_contra hnone; push Not at hnone
      have hle2 : nonP (eP i).1 ≤ 2 := by
        rw [hnonP_eq (eP i).1 (eP i).2]
        calc ∑ t ∈ L3.filter (fun t => (eP i).1 ∈ t), ((t ∩ P).card - 1)
            ≤ ∑ _t ∈ L3.filter (fun t => (eP i).1 ∈ t), 1 := sum_le_sum fun t ht => by
              have hle3 : (t ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := t) (s₂ := P))).trans (le_of_eq (h3_L3 t (mem_filter.mp ht).1))
              have hlt3 : (t ∩ P).card ≠ 3 := fun heq3 =>
                hnone t (mem_filter.mpr ⟨(mem_filter.mp ht).1, (eq_of_subset_of_card_le inter_subset_left
                  (by rw [h3_L3 t (mem_filter.mp ht).1, heq3])) ▸ inter_subset_right⟩) (mem_filter.mp ht).2
              omega
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact hdP2 (eP i).1 (eP i).2
      omega
    by_cases hp0 : Ptri.card = 0
    · have hemp : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro i hi
        have h3 : 3 ≤ nonP (eP i).1 := by have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; omega
        obtain ⟨T, hT, _⟩ := hge3_in_Ptri i h3
        have := card_pos.mpr ⟨T, hT⟩; omega
      rw [hemp, card_empty]; omega
    · by_cases hp1 : Ptri.card = 1
      · obtain ⟨T0, hT0⟩ := card_eq_one.mp hp1
        have hT0L3 : T0 ∈ L3 := (mem_filter.mp (show T0 ∈ Ptri by rw [hT0]; exact mem_singleton_self _)).1
        have hinj : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3).card ≤ T0.card := by
          refine card_le_card_of_injOn (fun i => (eP i).1) ?_ ?_
          · intro i hi
            have h3 : 3 ≤ nonP (eP i).1 := by have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; omega
            obtain ⟨T, hT, hmem⟩ := hge3_in_Ptri i h3
            rw [hT0, mem_singleton] at hT; exact hT ▸ hmem
          · intro i1 _ i2 _ h; exact eP.injective (Subtype.ext h)
        rw [h3_L3 T0 hT0L3] at hinj; exact hinj
      · have hp2 : Ptri.card = 2 := by omega
        obtain ⟨T1, T2, hT12, hPeq⟩ := card_eq_two.mp hp2
        let Rest2 := (L3 \ Ptri).filter fun t => (t ∩ P).card = 2
        have hRest2_le1 : Rest2.card ≤ 1 := by
          have hsum_Ptri : ∑ s ∈ Ptri, (s ∩ P).card * ((s ∩ P).card - 1) / 2 = 6 := by
            rw [sum_congr rfl fun s hs => by rw [inter_eq_left.mpr (mem_filter.mp hs).2, h3_L3 s (mem_filter.mp hs).1]]
            rw [sum_const, smul_eq_mul, hp2]
          have hsum_Rest2 : ∑ s ∈ Rest2, (s ∩ P).card * ((s ∩ P).card - 1) / 2 = Rest2.card := by
            rw [sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]]
            rw [sum_const, smul_eq_mul]; change Rest2.card * 1 = Rest2.card; rw [mul_one]
          have hdisj : Disjoint Ptri Rest2 :=
            disjoint_right.mpr fun s hs => (mem_sdiff.mp (mem_filter.mp hs).1).2
          have hsub : Ptri ∪ Rest2 ⊆ L3 :=
            union_subset (filter_subset _ _) ((filter_subset _ _).trans sdiff_subset)
          have hle := sum_le_sum_of_subset (f := fun s => (s ∩ P).card * ((s ∩ P).card - 1) / 2) hsub
          rw [sum_union hdisj, hsum_Ptri, hsum_Rest2] at hle; omega
        have hT12_le1 : (T1 ∩ T2).card ≤ 1 := by
          have hT1L := (mem_filter.mp (mem_filter.mp (show T1 ∈ Ptri by rw [hPeq]; exact mem_insert_self _ _)).1).1
          have hT2L := (mem_filter.mp (mem_filter.mp (show T2 ∈ Ptri by rw [hPeq]; exact mem_insert_of_mem (mem_singleton_self _))).1).1
          exact hlin T1 hT1L T2 hT2L hT12
        let Target := (T1 ∩ T2) ∪ Rest2.biUnion (fun t => t ∩ P)
        have hTarget_le3 : Target.card ≤ 3 := by
          have h1 : Target.card ≤ (T1 ∩ T2).card + (Rest2.biUnion (fun t => t ∩ P)).card :=
            card_union_le (T1 ∩ T2) (Rest2.biUnion (fun t => t ∩ P))
          have h2 : (Rest2.biUnion (fun t => t ∩ P)).card ≤ 2 := by
            have h2a : (Rest2.biUnion (fun t => t ∩ P)).card ≤ ∑ t ∈ Rest2, (t ∩ P).card := card_biUnion_le
            rw [sum_congr rfl fun t ht => (mem_filter.mp ht).2, sum_const, smul_eq_mul] at h2a
            change (Rest2.biUnion (fun t => t ∩ P)).card ≤ Rest2.card * 2 at h2a; omega
          omega
        have hinj : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3).card ≤ Target.card := by
          refine card_le_card_of_injOn (fun i => (eP i).1) ?_ ?_
          · intro i hi
            have h3 : 3 ≤ nonP (eP i).1 := by have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; omega
            by_cases hall_in : ∀ t ∈ L3.filter (fun t => (eP i).1 ∈ t), t ∈ Ptri
            · have heq : L3.filter (fun t => (eP i).1 ∈ t) = Ptri :=
                eq_of_subset_of_card_le (fun t ht => hall_in t ht)
                  (by change Ptri.card ≤ d3 (eP i).1; rw [hdP2 (eP i).1 (eP i).2]; exact hPtri_le2)
              have h1 := (mem_filter.mp (show T1 ∈ L3.filter fun t => (eP i).1 ∈ t by rw [heq, hPeq]; exact mem_insert_self _ _)).2
              have h2 := (mem_filter.mp (show T2 ∈ L3.filter fun t => (eP i).1 ∈ t by rw [heq, hPeq]; exact mem_insert_of_mem (mem_singleton_self _))).2
              exact mem_union_left _ (mem_inter.mpr ⟨h1, h2⟩)
            · push Not at hall_in
              obtain ⟨t0, ht0_mem, ht0_notP⟩ := hall_in
              have ht0_L3 : t0 ∈ L3 := (mem_filter.mp ht0_mem).1
              have ht0_v : (eP i).1 ∈ t0 := (mem_filter.mp ht0_mem).2
              have ht0_eq2 : (t0 ∩ P).card = 2 := by
                have hle2 : (t0 ∩ P).card ≤ 2 := by
                  have hle3 : (t0 ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := t0) (s₂ := P))).trans (le_of_eq (h3_L3 t0 ht0_L3))
                  by_contra hge3
                  have heq : t0 ∩ P = t0 := eq_of_subset_of_card_le inter_subset_left (by rw [h3_L3 t0 ht0_L3]; omega)
                  exact ht0_notP (mem_filter.mpr ⟨ht0_L3, heq ▸ inter_subset_right⟩)
                by_contra hne2
                have hle1 : (t0 ∩ P).card ≤ 1 := by omega
                have hsum_le2 : nonP (eP i).1 ≤ 2 := by
                  rw [hnonP_eq (eP i).1 (eP i).2]
                  have h1 := sum_erase_add (L3.filter fun s => (eP i).1 ∈ s) (fun s => (s ∩ P).card - 1) ht0_mem
                  have her : ((L3.filter fun s => (eP i).1 ∈ s).erase t0).card = 1 := by
                    rw [card_erase_of_mem ht0_mem]; change d3 (eP i).1 - 1 = 1; rw [hdP2 (eP i).1 (eP i).2]
                  obtain ⟨s0, hs0⟩ := card_eq_one.mp her
                  rw [← h1, hs0, sum_singleton]
                  have hs0_in : s0 ∈ L3.filter fun s => (eP i).1 ∈ s := mem_of_mem_erase (by rw [hs0]; exact mem_singleton_self _)
                  have hs0_le3 : (s0 ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := s0) (s₂ := P))).trans (le_of_eq (h3_L3 s0 (mem_filter.mp hs0_in).1))
                  omega
                omega
              exact mem_union_right _ (mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht0_L3, ht0_notP⟩, ht0_eq2⟩, mem_inter.mpr ⟨ht0_v, (eP i).2⟩⟩)
          · intro i1 _ i2 _ h; exact eP.injective (Subtype.ext h)
        exact hinj.trans hTarget_le3
  obtain ⟨cyc, hcyc⟩ := chvatal_ham_cycle_fin7 adjP hP_sym hP_irr
    (by convert hP_min2) (by convert hP_cnt2) (by convert hP_cnt3)
  let cycV (i : Fin 7) : Fin 13 := (eP (cyc i)).1
  let cycNxt (i : Fin 7) : Fin 7 := ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
  let cycE (i : Fin 7) : Finset (Fin 13) := {cycV i, cycV (cycNxt i)}
  -- Step 2: Single-triple characterization of S 5 and S 6, pick c5 ∈ {5, 6} with |S c5 ∩ Q3| ≤ 1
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
  have hS5_card : (S 5).card = 3 := by rw [hScard]; decide
  have hS6_card : (S 6).card = 3 := by rw [hScard]; decide
  obtain ⟨A5_0, hA5_0c, hA5_0eq⟩ := hcol_card3 5 hS5_card
  obtain ⟨A6_0, hA6_0c, hA6_0eq⟩ := hcol_card3 6 hS6_card
  have hS56_le1 : (S 5 ∩ S 6).card ≤ 1 := by
    have hne : A5_0.1 ≠ A6_0.1 := fun h => by
      have : A5_0 = A6_0 := Subtype.ext h
      exact absurd (hA5_0c.symm.trans ((congrArg c3 this).trans hA6_0c)) (by decide)
    rw [hA5_0eq, hA6_0eq]; exact hlin A5_0.1 (mem_filter.mp A5_0.2).1 A6_0.1 (mem_filter.mp A6_0.2).1 hne
  have hex_c5 : ∃ c5 : Fin 7, (S c5).card = 3 ∧ (S c5 ∩ Q3).card ≤ 1 := by
    by_cases h5q : (S 5 ∩ Q3).card ≤ 1
    · exact ⟨5, hS5_card, h5q⟩
    · refine ⟨6, hS6_card, ?_⟩
      by_contra h6q
      have h5eq : S 5 ∩ Q3 = Q3 := eq_of_subset_of_card_le inter_subset_right (by rw [hn3]; omega)
      have h6eq : S 6 ∩ Q3 = Q3 := eq_of_subset_of_card_le inter_subset_right (by rw [hn3]; omega)
      have hsub : Q3 ⊆ S 5 ∩ S 6 := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (h5eq ▸ hx)).1, (mem_inter.mp (h6eq ▸ hx)).1⟩
      have := card_le_card hsub; rw [hn3] at this; omega
  obtain ⟨c5, hSc5_card, hSc5_Q3⟩ := hex_c5
  obtain ⟨A5, hA5c, hA5eq⟩ := hcol_card3 c5 hSc5_card
  let U := P ∪ Q3
  -- Step 3: Build precover u_cov ⊆ S c5 ∩ P and N0 : Fin 7 → Finset (Finset (Fin 13))
  have hv_colors_card : ∀ v : Fin 13, (univ.filter fun c : Fin 7 => v ∈ S c).card = d3 v := by
    intro v
    refine card_bij (fun c hc => ((hS c v).mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
    · intro c hc
      have hsp := ((hS c v).mp (mem_filter.mp hc).2).choose_spec
      exact mem_filter.mpr ⟨((hS c v).mp (mem_filter.mp hc).2).choose.2, hsp.2⟩
    · intro c1 hc1 c2 hc2 heq
      have hsp1 := ((hS c1 v).mp (mem_filter.mp hc1).2).choose_spec
      have hsp2 := ((hS c2 v).mp (mem_filter.mp hc2).2).choose_spec
      have hsub : ((hS c1 v).mp (mem_filter.mp hc1).2).choose = ((hS c2 v).mp (mem_filter.mp hc2).2).choose := Subtype.ext heq
      exact hsp1.1.symm.trans ((congrArg c3 hsub).trans hsp2.1)
    · intro b hb
      obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
      let c := c3 ⟨b, hbL3⟩
      have hvc : v ∈ S c := (hS c v).mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
      refine ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩, ?_⟩
      have hsp := ((hS c v).mp hvc).choose_spec
      by_contra hne
      have hneq : ((hS c v).mp hvc).choose ≠ ⟨b, hbL3⟩ := fun h => hne (congrArg Subtype.val h)
      exact hc3 _ _ hneq ⟨v, mem_inter.mpr ⟨hsp.2, hvb⟩⟩ hsp.1
  -- Helper: for any u ∈ S c5 ∩ P and z ∈ Q with {u, z} ∈ G2, there exists c ≠ c5 with u ∉ S c and z ∉ S c
  have hex_col_uz : ∀ u ∈ S c5 ∩ P, ∀ z ∈ Q, {u, z} ∈ G2 → ∃ c : Fin 7, c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c := by
    intro u hu z hzQ huzG2
    obtain ⟨hu5, huP⟩ := mem_inter.mp hu
    have hz_not5 : z ∉ S c5 := fun hz5 => by
      have huz : u ≠ z := fun h => disjoint_left.mp hPQ_disj huP (h ▸ hzQ)
      exact ((hG2_iff u z huz).mp huzG2) A5.1 A5.2 ⟨hA5eq ▸ hu5, hA5eq ▸ hz5⟩
    let Cu := (univ.filter fun c : Fin 7 => u ∈ S c).erase c5
    let Cz := univ.filter fun c : Fin 7 => z ∈ S c
    have hCu_card : Cu.card = 1 := by
      have h5in : c5 ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, hu5⟩
      dsimp only [Cu]; rw [card_erase_of_mem h5in, hv_colors_card u, hdP2 u huP]
    have hCz_card : Cz.card ≤ 4 := by rw [hv_colors_card z]; exact hd4 z
    have hforb_le5 : (Cu ∪ Cz).card ≤ 5 := (card_union_le _ _).trans (by omega)
    have hsub : (univ.erase c5) \ (Cu ∪ Cz) ⊆ univ.filter fun c : Fin 7 => c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c := by
      intro c hc
      obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
      have hne5 : c ≠ c5 := (mem_erase.mp hc5).1
      rw [mem_union] at hnot; push Not at hnot
      refine mem_filter.mpr ⟨mem_univ _, hne5, ?_, ?_⟩
      · intro huS; exact hnot.1 (mem_erase.mpr ⟨hne5, mem_filter.mpr ⟨mem_univ _, huS⟩⟩)
      · intro hzS; exact hnot.2 (mem_filter.mpr ⟨mem_univ _, hzS⟩)
    have hpos : 0 < ((univ.erase c5) \ (Cu ∪ Cz)).card := by
      have hsd := card_sdiff_add_card_inter (univ.erase c5) (Cu ∪ Cz)
      have hin : ((univ.erase c5) ∩ (Cu ∪ Cz)).card ≤ 5 := (card_le_card inter_subset_right).trans hforb_le5
      rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    exact ⟨c, (mem_filter.mp (hsub hc)).2⟩
  -- Helper: Q-neighbors of u ∈ S c5 ∩ P in G2
  have hQ_nbrs : ∀ u ∈ S c5 ∩ P, (Q.filter fun q => {u, q} ∈ G2).card ≥ 6 - (3 - (S c5 ∩ P).card) - 2 := by
    intro u hu
    obtain ⟨hu5, huP⟩ := mem_inter.mp hu
    have huA5 : u ∈ A5.1 := hA5eq ▸ hu5
    have hdu : d3 u = 2 := hdP2 u huP
    have hA5_in : A5.1 ∈ L3.filter (fun t => u ∈ t) := mem_filter.mpr ⟨A5.2, huA5⟩
    obtain ⟨B, hB⟩ := card_pos.mp (by rw [card_erase_of_mem hA5_in]; change 0 < d3 u - 1; omega :
      0 < ((L3.filter fun t => u ∈ t).erase A5.1).card)
    obtain ⟨hBA5, hBmem⟩ := mem_erase.mp hB
    obtain ⟨hBL3, huB⟩ := mem_filter.mp hBmem
    have hTs_eq : (L3.filter fun t => u ∈ t) = {A5.1, B} := by
      have hsub : ({A5.1, B} : Finset (Finset (Fin 13))) ⊆ L3.filter fun t => u ∈ t :=
        insert_subset hA5_in (singleton_subset_iff.mpr hBmem)
      have hdu' : (L3.filter fun t => u ∈ t).card = 2 := hdu
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hBA5.symm]; exact le_of_eq hdu')).symm
    have hbad_sub : (Q.filter fun q => {u, q} ∉ G2) ⊆ (A5.1 ∩ Q) ∪ (B ∩ Q) := by
      intro q hq
      obtain ⟨hqQ, hng⟩ := mem_filter.mp hq
      have huq : u ≠ q := fun h => disjoint_left.mp hPQ_disj huP (h ▸ hqQ)
      have hex3 : ∃ t ∈ L3, u ∈ t ∧ q ∈ t := by
        by_contra hno3
        exact hng ((hG2_iff u q huq).mpr fun t ht ⟨h1, h2⟩ => hno3 ⟨t, ht, h1, h2⟩)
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
  have hex_N0 : ∃ (u_cov : Finset (Fin 13)) (N0 : Fin 7 → Finset (Finset (Fin 13))),
      u_cov ⊆ S c5 ∩ P ∧
      ((S c5 ∩ U) \ u_cov).card ≤ 1 ∧
      N0 c5 = ∅ ∧
      (∀ c, N0 c ⊆ G2) ∧
      (∀ c, ∀ e1 ∈ N0 c, ∀ e2 ∈ N0 c, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ N0 c, e ⊆ u_cov ∪ Q ∧ (e ∩ Q).Nonempty) ∧
      (∀ u ∈ u_cov, ∃ c : Fin 7, ∃ e ∈ N0 c, u ∈ e) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e).card ≤ if v ∈ u_cov then 1 else 0) := by
    have hU_split : (S c5 ∩ U).card = (S c5 ∩ P).card + (S c5 ∩ Q3).card := by
      have hdisj : Disjoint (S c5 ∩ P) (S c5 ∩ Q3) :=
        disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hPQ_disj (mem_inter.mp h1).2 (hQ34_union ▸ mem_union_left _ (mem_inter.mp h2).2)
      rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left]
    have hU_le3 : (S c5 ∩ U).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5_card)
    by_cases hw1 : (S c5 ∩ U).card ≤ 1
    · refine ⟨∅, fun _ => ∅, empty_subset _, by simpa using hw1, rfl,
        fun _ => empty_subset _, by simp, by simp, by simp, by simp, fun v _ => by simp⟩
    · by_cases hw2 : (S c5 ∩ U).card = 2
      · have hP_pos : 0 < (S c5 ∩ P).card := by omega
        obtain ⟨u1, hu1⟩ := card_pos.mp hP_pos
        have hqn1 := hQ_nbrs u1 hu1
        obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => {u1, q} ∈ G2).card)
        obtain ⟨hz1Q, hz1G2⟩ := mem_filter.mp hz1
        obtain ⟨c1, hc1ne, hu1not, hz1not⟩ := hex_col_uz u1 hu1 z1 hz1Q hz1G2
        let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c => if c = c1 then {{u1, z1}} else ∅
        refine ⟨{u1}, N0, singleton_subset_iff.mpr hu1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hsub : ({u1} : Finset (Fin 13)) ⊆ S c5 ∩ U :=
            singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu1).1, mem_union_left _ (mem_inter.mp hu1).2⟩)
          have hsd := card_sdiff_add_card_inter (S c5 ∩ U) {u1}
          rw [inter_eq_right.mpr hsub, card_singleton, hw2] at hsd; omega
        · dsimp only [N0]; rw [if_neg hc1ne.symm]
        · intro c; dsimp only [N0]; split_ifs; exact singleton_subset_iff.mpr hz1G2; exact empty_subset _
        · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2; split_ifs at he1 he2
          · rw [mem_singleton.mp he1, mem_singleton.mp he2] at hne; exact absurd rfl hne
          · exact absurd he1 (notMem_empty _)
        · intro c e he; dsimp only [N0] at he; split_ifs at he with hcc
          · rw [mem_singleton.mp he, hcc]
            refine disjoint_left.mpr fun x hx hS' => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hu1not hS'; exact hz1not hS'
          · exact absurd he (notMem_empty _)
        · intro c e he; dsimp only [N0] at he; split_ifs at he
          · rw [mem_singleton.mp he]
            exact ⟨insert_subset (mem_union_left _ (mem_singleton_self _)) (singleton_subset_iff.mpr (mem_union_right _ hz1Q)),
              ⟨z1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz1Q⟩⟩⟩
          · exact absurd he (notMem_empty _)
        · intro u hu; rw [mem_singleton.mp hu]
          exact ⟨c1, {u1, z1}, by dsimp only [N0]; rw [if_pos rfl]; exact mem_singleton_self _, mem_insert_self _ _⟩
        · intro v hvP
          by_cases hvu : v = u1
          · rw [if_pos (mem_singleton.mpr hvu)]
            have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c1} := by
              intro c hc; obtain ⟨e, he, _⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; split_ifs at he with hcc
              · exact mem_singleton.mpr hcc
              · exact absurd he (notMem_empty _)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          · rw [if_neg (by simpa [mem_singleton] using hvu)]
            have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro c hc
              obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; split_ifs at he
              · rw [mem_singleton.mp he, mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl
                · exact hvu rfl
                · exact disjoint_left.mp hPQ_disj hvP hz1Q
              · exact absurd he (notMem_empty _)
            rw [hemp, card_empty]
      · have hw3 : (S c5 ∩ U).card = 3 := by omega
        have hP_ge2 : 2 ≤ (S c5 ∩ P).card := by omega
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (S c5 ∩ P).card)
        have hqn1 := hQ_nbrs u1 hu1
        have hqn2 := hQ_nbrs u2 hu2
        obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => {u1, q} ∈ G2).card)
        obtain ⟨hz1Q, hz1G2⟩ := mem_filter.mp hz1
        obtain ⟨z2, hz2⟩ := card_pos.mp (by
          by_cases hmem : z1 ∈ Q.filter fun q => {u2, q} ∈ G2
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega :
          0 < ((Q.filter fun q => {u2, q} ∈ G2).erase z1).card)
        obtain ⟨hz21, hz2'⟩ := mem_erase.mp hz2
        obtain ⟨hz2Q, hz2G2⟩ := mem_filter.mp hz2'
        obtain ⟨c1, hc1ne, hu1not, hz1not⟩ := hex_col_uz u1 hu1 z1 hz1Q hz1G2
        obtain ⟨c2, hc2ne, hu2not, hz2not⟩ := hex_col_uz u2 hu2 z2 hz2Q hz2G2
        let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
          (if c = c1 then {{u1, z1}} else ∅) ∪ (if c = c2 then {{u2, z2}} else ∅)
        have hdisj12 : Disjoint ({u1, z1} : Finset (Fin 13)) {u2, z2} := by
          refine disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact hu12 h
          · exact disjoint_left.mp hPQ_disj (mem_inter.mp hu1).2 (h ▸ hz2Q)
          · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ (mem_inter.mp hu2).2)
          · exact hz21.symm h
        refine ⟨{u1, u2}, N0, insert_subset hu1 (singleton_subset_iff.mpr hu2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hsub : ({u1, u2} : Finset (Fin 13)) ⊆ S c5 ∩ U :=
            insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1).1, mem_union_left _ (mem_inter.mp hu1).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu2).1, mem_union_left _ (mem_inter.mp hu2).2⟩))
          have hsd := card_sdiff_add_card_inter (S c5 ∩ U) {u1, u2}
          rw [inter_eq_right.mpr hsub, card_pair hu12, hw3] at hsd; omega
        · dsimp only [N0]; rw [if_neg hc1ne.symm, if_neg hc2ne.symm, empty_union]
        · intro c; dsimp only [N0]
          refine union_subset ?_ ?_
          · split_ifs; exact singleton_subset_iff.mpr hz1G2; exact empty_subset _
          · split_ifs; exact singleton_subset_iff.mpr hz2G2; exact empty_subset _
        · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2
          rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
          · split_ifs at h1 h2; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne; exact absurd h1 (notMem_empty _)
          · split_ifs at h1; split_ifs at h2; rw [mem_singleton.mp h1, mem_singleton.mp h2]; exact hdisj12
            exact absurd h2 (notMem_empty _); exact absurd h1 (notMem_empty _)
          · split_ifs at h1; split_ifs at h2; rw [mem_singleton.mp h1, mem_singleton.mp h2]; exact hdisj12.symm
            exact absurd h2 (notMem_empty _); exact absurd h1 (notMem_empty _)
          · split_ifs at h1 h2; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne; exact absurd h1 (notMem_empty _)
        · intro c e he; dsimp only [N0] at he
          rcases mem_union.mp he with h | h
          · split_ifs at h with hcc
            · rw [mem_singleton.mp h, hcc]
              refine disjoint_left.mpr fun x hx hS' => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact hu1not hS'; exact hz1not hS'
            · exact absurd h (notMem_empty _)
          · split_ifs at h with hcc
            · rw [mem_singleton.mp h, hcc]
              refine disjoint_left.mpr fun x hx hS' => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact hu2not hS'; exact hz2not hS'
            · exact absurd h (notMem_empty _)
        · intro c e he; dsimp only [N0] at he
          rcases mem_union.mp he with h | h
          · split_ifs at h
            · rw [mem_singleton.mp h]
              exact ⟨insert_subset (mem_union_left _ (mem_insert_self _ _)) (singleton_subset_iff.mpr (mem_union_right _ hz1Q)),
                ⟨z1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz1Q⟩⟩⟩
            · exact absurd h (notMem_empty _)
          · split_ifs at h
            · rw [mem_singleton.mp h]
              exact ⟨insert_subset (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) (singleton_subset_iff.mpr (mem_union_right _ hz2Q)),
                ⟨z2, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz2Q⟩⟩⟩
            · exact absurd h (notMem_empty _)
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with h | h
          · rw [h]; exact ⟨c1, {u1, z1}, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _), mem_insert_self _ _⟩
          · rw [h]; exact ⟨c2, {u2, z2}, mem_union_right _ (by rw [if_pos rfl]; exact mem_singleton_self _), mem_insert_self _ _⟩
        · intro v hvP
          by_cases h1 : v = u1
          · rw [if_pos (by rw [h1]; exact mem_insert_self _ _)]
            have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c1} := by
              intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; rcases mem_union.mp he with ha | hb
              · split_ifs at ha with hcc; exact mem_singleton.mpr hcc; exact absurd ha (notMem_empty _)
              · split_ifs at hb
                · rw [mem_singleton.mp hb, mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact absurd h1 hu12.symm
                  · exact absurd hvP (disjoint_right.mp hPQ_disj hz2Q)
                · exact absurd hb (notMem_empty _)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          · by_cases h2 : v = u2
            · rw [if_pos (by rw [h2]; exact mem_insert_of_mem (mem_singleton_self _))]
              have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c2} := by
                intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with ha | hb
                · split_ifs at ha
                  · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl
                    · exact absurd h2 hu12
                    · exact absurd hvP (disjoint_right.mp hPQ_disj hz1Q)
                  · exact absurd ha (notMem_empty _)
                · split_ifs at hb with hcc; exact mem_singleton.mpr hcc; exact absurd hb (notMem_empty _)
              exact (card_le_card hsub).trans (by rw [card_singleton])
            · rw [if_neg (by simp [mem_insert, mem_singleton, h1, h2])]
              have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro c hc
                obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with ha | hb
                · split_ifs at ha
                  · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl; exact h1 rfl; exact disjoint_left.mp hPQ_disj hvP hz1Q
                  · exact absurd ha (notMem_empty _)
                · split_ifs at hb
                  · rw [mem_singleton.mp hb, mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl; exact h2 rfl; exact disjoint_left.mp hPQ_disj hvP hz2Q
                  · exact absurd hb (notMem_empty _)
              rw [hemp, card_empty]
  obtain ⟨u_cov, N0, hucov_sub, hA5_rem_le1, hN0_c5, hN0_G2, hN0_disj, hN0_S, hN0_end, hucov_hit, hN0_Pdeg⟩ := hex_N0
  -- Step 4: Color C_7 in Fin 7 \ {c5} avoiding N0 on u_cov via list_color_odd_cycle7!
  let forb (i : Fin 7) : Finset (Fin 7) :=
    ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5) ∪
    (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, cycV i ∈ e)
  have hforb_le2 : ∀ i : Fin 7, (forb i).card ≤ 2 := fun i => by
    have hvP : cycV i ∈ P := (eP (cyc i)).2
    have h1 : (forb i).card ≤ ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card +
        (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, cycV i ∈ e).card :=
      card_union_le _ _
    have h2 := hN0_Pdeg (cycV i) hvP
    by_cases hu : cycV i ∈ u_cov
    · rw [if_pos hu] at h2
      have h5in : c5 ∈ univ.filter fun c : Fin 7 => cycV i ∈ S c :=
        mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (hucov_sub hu)).1⟩
      have her : ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card = 1 := by
        rw [card_erase_of_mem h5in, hv_colors_card (cycV i), hdP2 (cycV i) hvP]
      omega
    · rw [if_neg hu] at h2
      have hle2 : ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card ≤ 2 :=
        (card_erase_le).trans (by rw [hv_colors_card (cycV i), hdP2 (cycV i) hvP])
      omega
  have hforb_not5 : ∀ i : Fin 7, c5 ∉ forb i := fun i hc => by
    rcases mem_union.mp hc with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · obtain ⟨e, he, _⟩ := (mem_filter.mp h2).2
      rw [hN0_c5] at he; exact notMem_empty _ he
  obtain ⟨col, hcol_mem, hcol_adj⟩ := list_color_odd_cycle7 c5 forb hforb_le2 hforb_not5
  let cycEdges (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (univ.filter fun i : Fin 7 => col i = c).image cycE
  -- Cycle edge properties
  have hcycE_G2 : ∀ i : Fin 7, cycE i ∈ G2 := fun i => (hcyc i).2
  have hcycE_inj : Function.Injective cycE := by
    intro i j heq
    have hi_in : cycV i ∈ cycE j := heq ▸ mem_insert_self _ _
    have hn_in : cycV (cycNxt i) ∈ cycE j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cycE, mem_insert, mem_singleton] at hi_in hn_in
    have hinj : ∀ a b : Fin 7, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
    rcases hi_in with h1 | h1 <;> rcases hn_in with h2 | h2
    · exact hinj i j h1
    · exact hinj i j h1
    · have ha := congrArg Fin.val (hinj i (cycNxt j) h1)
      have hb := congrArg Fin.val (hinj (cycNxt i) j h2)
      dsimp [cycNxt] at ha hb; omega
    · exact absurd (hinj i (cycNxt i) (h1.trans h2.symm)) (by intro h; have := congrArg Fin.val h; dsimp [cycNxt] at this; omega)
  have hcycEdges_disj : ∀ c : Fin 7, ∀ e1 ∈ cycEdges c, ∀ e2 ∈ cycEdges c, e1 ≠ e2 → Disjoint e1 e2 := by
    intro c e1 he1 e2 he2 hne
    obtain ⟨i1, hi1, rfl⟩ := mem_image.mp he1
    obtain ⟨i2, hi2, rfl⟩ := mem_image.mp he2
    have hc1 : col i1 = c := (mem_filter.mp hi1).2
    have hc2 : col i2 = c := (mem_filter.mp hi2).2
    have hi12 : i1 ≠ i2 := fun h => hne (congrArg cycE h)
    have hnot_nxt1 : cycNxt i1 ≠ i2 := fun h => hcol_adj i1 (by dsimp only [cycNxt] at h; rw [hc1, h, hc2])
    have hnot_nxt2 : cycNxt i2 ≠ i1 := fun h => hcol_adj i2 (by dsimp only [cycNxt] at h; rw [hc2, h, hc1])
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [cycE, mem_insert, mem_singleton] at hx1 hx2
    have hinj : ∀ a b : Fin 7, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hi12 (hinj i1 i2 h)
    · exact hnot_nxt2 (hinj (cycNxt i2) i1 h.symm)
    · exact hnot_nxt1 (hinj (cycNxt i1) i2 h)
    · have ha := congrArg Fin.val (hinj (cycNxt i1) (cycNxt i2) h); dsimp [cycNxt] at ha
      exact hi12 (Fin.ext (by omega))
  -- Step 5: Maximum matching M5 in Color c5 on (U \ u_cov) \ S c5 avoiding C_7!
  let V5 := (U \ u_cov) \ S c5
  let G5 := (G2 \ univ.image cycE).filter fun e => e ⊆ V5
  let isMatch (M5 : Finset (Finset (Fin 13))) : Prop :=
    M5 ⊆ G5 ∧ ∀ e1 ∈ M5, ∀ e2 ∈ M5, e1 ≠ e2 → Disjoint e1 e2
  let kMax := Nat.findGreatest (fun k => ∃ M5, isMatch M5 ∧ M5.card = k) 10
  have hex0 : ∃ M5, isMatch M5 ∧ M5.card = 0 := ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  have hM5_ex : ∃ M5, isMatch M5 ∧ M5.card = kMax :=
    Nat.findGreatest_spec (P := fun k => ∃ M5, isMatch M5 ∧ M5.card = k) (m := 0) (Nat.zero_le _) hex0
  obtain ⟨M5, ⟨hM5_sub, hM5_disj⟩, hM5_card⟩ := hM5_ex
  have hM5_max : ∀ M5', isMatch M5' → M5'.card ≤ M5.card := by
    intro M5' hM5'
    have hle10 : M5'.card ≤ 10 := by
      have hbi : (M5'.biUnion fun e => e).card = 2 * M5'.card := by
        rw [card_biUnion (fun e1 he1 e2 he2 hne => hM5'.2 e1 he1 e2 he2 hne)]
        rw [sum_congr rfl fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hM5'.1 he)).1).1).2,
          sum_const, smul_eq_mul, mul_comm]
      have hle13 : (M5'.biUnion fun e => e).card ≤ 13 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
    rw [hM5_card]
    exact Nat.le_findGreatest hle10 ⟨M5', hM5', rfl⟩
  have hM5_sub_G2 : M5 ⊆ G2 := fun e he => (mem_sdiff.mp (mem_filter.mp (hM5_sub he)).1).1
  have hM5_notC7 : ∀ e ∈ M5, ∀ i : Fin 7, e ≠ cycE i := fun e he i h =>
    (mem_sdiff.mp (mem_filter.mp (hM5_sub he)).1).2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
  have hM5_disj_S5 : ∀ e ∈ M5, Disjoint e (S c5) := fun e he =>
    disjoint_left.mpr fun x hxe hx5 => (mem_sdiff.mp ((mem_filter.mp (hM5_sub he)).2 hxe)).2 hx5
  -- Step 6: Assemble N and close via hno!
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if c = c5 then M5 else N0 c ∪ cycEdges c
  refine hno ⟨7, c3, N, hc3, ?_, ?_, ?_, ?_⟩
  · -- Matching in each color c
    intro c e1 he1 e2 he2 hne
    dsimp only [N] at he1 he2
    split_ifs at he1 he2 with h5
    · exact hM5_disj e1 he1 e2 he2 hne
    · rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
      · exact hN0_disj c e1 h1 e2 h2 hne
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
        have hc : col i = c := (mem_filter.mp hi).2
        have hnotf := (mem_sdiff.mp (hcol_mem i)).2
        rw [hc] at hnotf
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have h1_end := (hN0_end c e1 h1).1 hx1
        simp only [cycE, mem_insert, mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact hnotf (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e1, h1, hx1⟩)))
        · exact hnotf (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e1, h1, hx1⟩)))
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        have hc : col i = c := (mem_filter.mp hi).2
        have hnotf := (mem_sdiff.mp (hcol_mem i)).2
        rw [hc] at hnotf
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [cycE, mem_insert, mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact hnotf (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e2, h2, hx2⟩)))
        · exact hnotf (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e2, h2, hx2⟩)))
      · exact hcycEdges_disj c e1 h1 e2 h2 hne
  · -- Disjointness from triples A ∈ L3 of color c3 A
    intro A e he
    have hAS : A.1 ⊆ S (c3 A) := fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
    refine Disjoint.mono_left hAS ?_
    dsimp only [N] at he
    split_ifs at he with h5
    · rw [h5]; exact (hM5_disj_S5 e he).symm
    · rcases mem_union.mp he with h | h
      · exact (hN0_S (c3 A) e h).symm
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        have hcm := hcol_mem i
        rw [(mem_filter.mp hi).2] at hcm
        obtain ⟨hcne5, hnotf⟩ := mem_sdiff.mp hcm
        have hne5 : c3 A ≠ c5 := (mem_erase.mp hcne5).1
        refine disjoint_right.mpr fun x hx hS' => ?_
        simp only [cycE, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hnotf (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hne5, mem_filter.mpr ⟨mem_univ _, hS'⟩⟩)))
        · exact hnotf (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hne5, mem_filter.mpr ⟨mem_univ _, hS'⟩⟩)))
  · -- Degree ≤ 13 at every v ∈ Fin 13
    intro v
    have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
      fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
    by_cases hvP : v ∈ P
    · let j := cyc.symm (eP.symm ⟨v, hvP⟩)
      have hjv : cycV j = v := by dsimp [cycV, j]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let jprev : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
      have he1_in : cycE j ∈ univ.biUnion N := by
        refine mem_biUnion.mpr ⟨col j, mem_univ _, ?_⟩
        dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem j)).1).1]
        exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
      have he2_in : cycE jprev ∈ univ.biUnion N := by
        refine mem_biUnion.mpr ⟨col jprev, mem_univ _, ?_⟩
        dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem jprev)).1).1]
        exact mem_union_right _ (mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
      have he12_ne : cycE j ≠ cycE jprev := fun h => by
        have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
      have hpair_sub : ({cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
          (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, he1_in⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
      have h2le : 2 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := by
        have := card_le_card hpair_sub; rwa [card_pair he12_ne] at this
      have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 6 := by
        have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
        rw [hG2_deg v, hdP2 v hvP] at h; omega
      have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff
      omega
    · have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hvP
      have hd3ge : 3 ≤ d3 v := (mem_filter.mp hvQ).2
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 6 :=
        (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v]; omega)
      omega
  · -- No 2-core in B: |B ∩ S c5| ≤ 1 and B \ S c5 is independent in G2 \ univ.biUnion N!
    intro B hB_sub hB_ne
    have hB_loc : ∀ v ∈ B, v ∈ U \ u_cov ∧ ¬ ∃ e ∈ M5, v ∈ e := by
      intro v hvB
      have hv_eq13 : 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13 :=
        (mem_filter.mp (hB_sub hvB)).2
      have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
        fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
      have hvU : v ∈ U := by
        by_contra hnotU
        have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left (fun h => hnotU (mem_union_left _ h))
        have hvQ4 : v ∈ Q4 := (mem_union.mp (hQ34_union.symm ▸ hvQ)).resolve_left (fun h => hnotU (mem_union_right _ h))
        have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
          (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, (mem_filter.mp hvQ4).2])
        omega
      have hv_not_ucov : v ∉ u_cov := by
        intro hvu
        have hvP : v ∈ P := (mem_inter.mp (hucov_sub hvu)).2
        obtain ⟨c0, e3, he3N0, hve3⟩ := hucov_hit v hvu
        have hc0_ne5 : c0 ≠ c5 := fun h => by rw [h, hN0_c5] at he3N0; exact notMem_empty _ he3N0
        let j := cyc.symm (eP.symm ⟨v, hvP⟩)
        have hjv : cycV j = v := by dsimp [cycV, j]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        let jprev : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
        have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
        have he1_in : cycE j ∈ univ.biUnion N := mem_biUnion.mpr ⟨col j, mem_univ _, by
          dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem j)).1).1]
          exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
        have he2_in : cycE jprev ∈ univ.biUnion N := mem_biUnion.mpr ⟨col jprev, mem_univ _, by
          dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem jprev)).1).1]
          exact mem_union_right _ (mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
        have he3_in : e3 ∈ univ.biUnion N := mem_biUnion.mpr ⟨c0, mem_univ _, by
          dsimp only [N]; rw [if_neg hc0_ne5]; exact mem_union_left _ he3N0⟩
        have he12_ne : cycE j ≠ cycE jprev := fun h => by
          have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
        have hne_cyc : ∀ i : Fin 7, e3 ≠ cycE i := fun i heq => by
          obtain ⟨z, hz⟩ := (hN0_end c0 e3 he3N0).2
          obtain ⟨hze3, hzQ⟩ := mem_inter.mp hz
          have hsub_P : cycE i ⊆ P := insert_subset (eP (cyc i)).2 (singleton_subset_iff.mpr (eP (cyc (cycNxt i))).2)
          exact disjoint_left.mp hPQ_disj (hsub_P (heq ▸ hze3)) hzQ
        have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN0_G2 c0 he3N0, hve3⟩, he3_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, he1_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
        have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne_cyc j, hne_cyc jprev]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdP2 v hvP] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      have hv_not_M5 : ¬ ∃ e ∈ M5, v ∈ e := by
        rintro ⟨e3, he3M5, hve3⟩
        have he3_in : e3 ∈ univ.biUnion N := mem_biUnion.mpr ⟨c5, mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact he3M5⟩
        rcases mem_union.mp hvU with hvP | hvQ3
        · let j := cyc.symm (eP.symm ⟨v, hvP⟩)
          have hjv : cycV j = v := by dsimp [cycV, j]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          let jprev : Fin 7 := ⟨(j.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
          have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
          have he1_in : cycE j ∈ univ.biUnion N := mem_biUnion.mpr ⟨col j, mem_univ _, by
            dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem j)).1).1]
            exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
          have he2_in : cycE jprev ∈ univ.biUnion N := mem_biUnion.mpr ⟨col jprev, mem_univ _, by
            dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem jprev)).1).1]
            exact mem_union_right _ (mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
          have he12_ne : cycE j ≠ cycE jprev := fun h => by
            have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
          have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩, he3_in⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, he1_in⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
          have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem (by simp [hM5_notC7 e3 he3M5 j, hM5_notC7 e3 he3M5 jprev]), card_pair he12_ne]
          have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, hdP2 v hvP] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
        · have h1le : 1 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card :=
            card_pos.mpr ⟨e3, mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩, he3_in⟩⟩
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, (mem_filter.mp hvQ3).2] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      exact ⟨mem_sdiff.mpr ⟨hvU, hv_not_ucov⟩, hv_not_M5⟩
    have hB_S5_le1 : (B ∩ S c5).card ≤ 1 := by
      have hsub : B ∩ S c5 ⊆ (S c5 ∩ U) \ u_cov := fun v hv => by
        obtain ⟨hvB, hv5⟩ := mem_inter.mp hv
        obtain ⟨hvU, hnotu⟩ := mem_sdiff.mp (hB_loc v hvB).1
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv5, hvU⟩, hnotu⟩
      exact (card_le_card hsub).trans hA5_rem_le1
    by_cases hB_out : (B \ S c5).Nonempty
    · obtain ⟨x, hx⟩ := hB_out
      obtain ⟨hxB, hxnot5⟩ := mem_sdiff.mp hx
      refine ⟨x, hxB, ?_⟩
      have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B ∩ S c5).card := by
        refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
        · intro e he
          obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
          obtain ⟨heM2, he_notN⟩ := mem_sdiff.mp he1
          obtain ⟨heM, he2⟩ := mem_filter.mp heM2
          have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
          simp only [hne, ↓reduceDIte]
          obtain ⟨hyx, hye⟩ := mem_erase.mp hne.choose_spec
          have hyB : hne.choose ∈ B := heB hye
          refine mem_inter.mpr ⟨hyB, ?_⟩
          by_contra hynot5
          -- Both x and y = hne.choose are in B \ S c5 ⊆ V5, and e ∈ G2 \ C7, contradicting maximality of M5!
          have heG2 : e ∈ G2 := mem_filter.mpr ⟨hML heM, he2⟩
          have he_notC7 : e ∉ univ.image cycE := fun him => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp him
            exact he_notN (mem_biUnion.mpr ⟨col i, mem_univ _, by
              dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem i)).1).1]
              exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩)
          have he_eq : e = {x, hne.choose} := (eq_of_subset_of_card_le
            (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [card_pair hyx.symm, he2])).symm
          have heV5 : e ⊆ V5 := by
            rw [he_eq]
            exact insert_subset (mem_sdiff.mpr ⟨(hB_loc x hxB).1, hxnot5⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(hB_loc hne.choose hyB).1, hynot5⟩))
          have heG5 : e ∈ G5 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨heG2, he_notC7⟩, heV5⟩
          have he_disj_M5 : ∀ f ∈ M5, Disjoint e f := fun f hf => by
            refine disjoint_left.mpr fun z hze hzf => ?_
            rw [he_eq, mem_insert, mem_singleton] at hze
            rcases hze with hzx | hzy
            · exact (hB_loc x hxB).2 ⟨f, hf, hzx ▸ hzf⟩
            · exact (hB_loc hne.choose hyB).2 ⟨f, hf, hzy ▸ hzf⟩
          have he_notM5 : e ∉ M5 := fun hm => (hB_loc x hxB).2 ⟨e, hm, hxe⟩
          have hM5'_valid : isMatch (insert e M5) := by
            refine ⟨insert_subset heG5 hM5_sub, ?_⟩
            intro e1 h1 e2 h2 hne'
            rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
            · exact absurd rfl hne'
            · exact he_disj_M5 e2 h2'
            · exact (he_disj_M5 e1 h1').symm
            · exact hM5_disj e1 h1' e2 h2' hne'
          have := hM5_max (insert e M5) hM5'_valid
          rw [card_insert_of_notMem he_notM5] at this; omega
        · intro e1 he1 e2 he2 hEq
          obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1
          obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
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
      exact hsub.trans hB_S5_le1
    · have hB_sub_S5 : B ⊆ B ∩ S c5 := fun x hx =>
        mem_inter.mpr ⟨hx, by by_contra hnot5; exact hB_out ⟨x, mem_sdiff.mpr ⟨hx, hnot5⟩⟩⟩
      have hB_le1 : B.card ≤ 1 := (card_le_card hB_sub_S5).trans hB_S5_le1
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
          obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1
          obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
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

end E19H1R1H3H2

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  exact E19H1R1H3H2.h2_solution
