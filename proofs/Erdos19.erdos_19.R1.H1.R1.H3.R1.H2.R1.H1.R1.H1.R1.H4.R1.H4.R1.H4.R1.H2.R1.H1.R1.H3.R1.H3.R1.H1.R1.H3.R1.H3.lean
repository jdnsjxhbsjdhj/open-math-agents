import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3`

Pure graph-theoretic closure of `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 7`, `n_3 = 1`:
1. `P = P_2 (6) ∪ {v*}` (`d_3(v*) = 1`), `Q = Q_4 (5) ∪ {q*}` (`d_3(q*) = 3`), and `∑_{t ∈ L_3} C(|t ∩ P|, 2) ≤ 5`,
   so `G_2[P]` satisfies Chvátal's condition on `Fin 7` and has a Hamiltonian cycle `C_7`.
2. Pick `c5 ∈ {5, 6}` with `v* ∉ S(c5)`. Pre-cover ALL of `S(c5) ∩ P_2`, plus `{v*, q_0}` (and `{q*, y_0}` when
   `q* ∈ S(c5)`), in `Fin 7 \ {c5}` using pairwise vertex-disjoint edges `N_0` (plus one post-`C_7` edge `{q*, y_0}`
   if `q* ∈ S(c5) ∩ T*` and `y_0 ∈ P_2`).
3. Color `C_7` into `Fin 7 \ {c5}` avoiding `N_0` via the odd-cycle parity list-coloring lemma.
4. In Color `c5`, match `v*` to `w_5 ∈ (V \ S(c5)) \ (N_{C_7}(v*) ∪ {q_0})` and extend maximally on
   `((P_2 ∪ {q*}) \ Cov) \ (S(c5) ∪ {w_5})` avoiding `C_7`.
5. Every vertex satisfies `deg ≤ 13`, `B ∩ S(c5) = ∅`, and `B \ {v*}` is independent in `G_2 \ ⋃ N`, so `B` has no 2-core.
-/

namespace E19H1R1H3H3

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
  · have hL0_ge3 : 3 ≤ (L 0).card := by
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
theorem h3_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro L L3 d3 P hsize hlin hcov hb3 hM h12 _hmax4 hd4 hP7 hn3 hcol7
  obtain ⟨M, hML, hL3M, _hMdeg, hno⟩ := hM
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol7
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
  have hQ4_card : Q4.card = 5 := by
    have h := card_union_of_disjoint hQ34_disj
    rw [hQ34_union, hQ6, hn3] at h; omega
  obtain ⟨qstar, hQ3_eq⟩ := card_eq_one.mp hn3
  have hqstar_Q3 : qstar ∈ Q3 := by dsimp [Q3]; rw [hQ3_eq]; exact mem_singleton_self _
  have hqstar_d3 : d3 qstar = 3 := (mem_filter.mp hqstar_Q3).2
  have hqstar_Q : qstar ∈ Q := hQ34_union ▸ mem_union_left _ hqstar_Q3
  have hsumQ23 : ∑ v ∈ Q, d3 v = 23 := by
    rw [← hQ34_union, sum_union hQ34_disj]
    have h3 : ∑ v ∈ Q3, d3 v = 3 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, hn3]
    have h4 : ∑ v ∈ Q4, d3 v = 20 := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, hQ4_card]
    omega
  have hsumP13 : ∑ v ∈ P, d3 v = 13 := by
    have hsp := sum_union (f := d3) hPQ_disj
    rw [hPQ_union, hsum36, hsumQ23] at hsp; omega
  -- P has unique vertex vstar with d3 vstar = 1, and P2 = P \ {vstar} (size 6) all have d3 = 2!
  have hex_vstar : ∃ vstar ∈ P, d3 vstar = 1 ∧ ∀ v ∈ P, v ≠ vstar → d3 v = 2 := by
    have hlt2 : ∃ v ∈ P, d3 v < 2 := by
      by_contra hall; push Not at hall
      have hge14 : 14 ≤ ∑ v ∈ P, d3 v := by
        calc 14 = ∑ _v ∈ P, 2 := by rw [sum_const, smul_eq_mul, hP7]
          _ ≤ ∑ v ∈ P, d3 v := sum_le_sum hall
      omega
    obtain ⟨vstar, hvstarP, hvlt2⟩ := hlt2
    have hrest_le : ∑ v ∈ P.erase vstar, d3 v ≤ 12 := by
      calc ∑ v ∈ P.erase vstar, d3 v ≤ ∑ _v ∈ P.erase vstar, 2 :=
            sum_le_sum fun v hv => (mem_filter.mp (mem_of_mem_erase hv)).2
        _ = 12 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvstarP, hP7]
    have hsp := sum_erase_add P d3 hvstarP
    have hv1 : d3 vstar = 1 := by omega
    have hrest_eq : ∑ v ∈ P.erase vstar, d3 v = 12 := by omega
    refine ⟨vstar, hvstarP, hv1, fun v hvP hne => ?_⟩
    by_contra hne2
    have hv_er : v ∈ P.erase vstar := mem_erase.mpr ⟨hne, hvP⟩
    have hv_lt2 : d3 v < 2 := by have := (mem_filter.mp hvP).2; omega
    have hltS := sum_lt_sum (s := P.erase vstar) (f := d3) (g := fun _ => 2)
      (fun u hu => (mem_filter.mp (mem_of_mem_erase hu)).2) ⟨v, hv_er, hv_lt2⟩
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvstarP, hP7] at hltS; omega
  obtain ⟨vstar, hvstarP, hvstar_d3, hP2_d3⟩ := hex_vstar
  let P2 := P.erase vstar
  have hP2_card : P2.card = 6 := by rw [card_erase_of_mem hvstarP, hP7]
  have hdP2 : ∀ v ∈ P2, d3 v = 2 := fun v hv => hP2_d3 v (mem_of_mem_erase hv) (mem_erase.mp hv).1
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
  -- Step 1: Bound missing P-pairs ≤ 5 ⇒ |Ptri| ≤ 1 ⇒ nonP v ≤ 3 ⇒ G2[P] has Hamiltonian cycle C_7!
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
  have hsum_tQ : ∑ t ∈ L3, (t ∩ Q).card = 23 := by
    have h1 : ∑ v ∈ Q, d3 v = ∑ t ∈ L3, (t ∩ Q).card := by
      simp_rw [d3, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      congr 1; ext v; simp [mem_inter, and_comm]
    rw [← h1, hsumQ23]
  have hsum_pPairs_le5 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 ≤ 5 := by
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
  let Ptri := L3.filter fun t => t ⊆ P
  have hPtri_le1 : Ptri.card ≤ 1 := by
    have h3le : 3 * Ptri.card ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      calc 3 * Ptri.card = ∑ _t ∈ Ptri, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ Ptri, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_congr rfl fun t ht => by
            rw [inter_eq_left.mpr (mem_filter.mp ht).2, h3_L3 t (mem_filter.mp ht).1]
        _ ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hnonP_le3 : ∀ v ∈ P, nonP v ≤ 3 := by
    intro v hvP; rw [hnonP_eq v hvP]
    by_cases hv1 : d3 v ≤ 1
    · calc ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1)
          ≤ ∑ _t ∈ L3.filter (fun t => v ∈ t), 2 := sum_le_sum fun t ht => by
            have := (card_le_card (inter_subset_left (s₁ := t) (s₂ := P))).trans (le_of_eq (h3_L3 t (mem_filter.mp ht).1)); omega
        _ = d3 v * 2 := by rw [sum_const, smul_eq_mul]
        _ ≤ 3 := by omega
    · have hdv2 : d3 v = 2 := by have := (mem_filter.mp hvP).2; omega
      have hnot_all : ∃ t ∈ L3.filter (fun t => v ∈ t), t ∉ Ptri := by
        by_contra hall; push Not at hall
        have hle := card_le_card (show L3.filter (fun t => v ∈ t) ⊆ Ptri from hall)
        change d3 v ≤ Ptri.card at hle; omega
      obtain ⟨t0, ht0, ht0_notP⟩ := hnot_all
      have ht0_le2 : (t0 ∩ P).card ≤ 2 := by
        have hle3 : (t0 ∩ P).card ≤ 3 := (card_le_card (inter_subset_left (s₁ := t0) (s₂ := P))).trans (le_of_eq (h3_L3 t0 (mem_filter.mp ht0).1))
        by_contra hge3
        have heq : t0 ∩ P = t0 := eq_of_subset_of_card_le inter_subset_left (by rw [h3_L3 t0 (mem_filter.mp ht0).1]; omega)
        exact ht0_notP (mem_filter.mpr ⟨(mem_filter.mp ht0).1, heq ▸ inter_subset_right⟩)
      have hlt := sum_lt_sum (s := L3.filter fun s => v ∈ s) (f := fun s => (s ∩ P).card - 1) (g := fun _ => 2)
        (fun s hs => by have := (card_le_card (inter_subset_left (s₁ := s) (s₂ := P))).trans (le_of_eq (h3_L3 s (mem_filter.mp hs).1)); omega)
        ⟨t0, ht0, by omega⟩
      rw [sum_const, smul_eq_mul] at hlt
      change _ < d3 v * 2 at hlt; omega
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
  have hP_min2 : ∀ i : Fin 7, 2 ≤ (univ.filter fun j : Fin 7 => adjP i j).card := fun i => by
    rw [hdegP_eq i]; have := hnonP_le3 (eP i).1 (eP i).2; omega
  have hP_cnt2 : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2).card ≤ 1 := by
    have hemp : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 2) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro i hi
      have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; have := hnonP_le3 (eP i).1 (eP i).2; omega
    rw [hemp, card_empty]; omega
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
          _ ≤ 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact (mem_filter.mp (eP i).2).2
      omega
    by_cases hp0 : Ptri.card = 0
    · have hemp : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro i hi
        have h3 : 3 ≤ nonP (eP i).1 := by have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; omega
        obtain ⟨T, hT, _⟩ := hge3_in_Ptri i h3
        have := card_pos.mpr ⟨T, hT⟩; omega
      rw [hemp, card_empty]; omega
    · have hp1 : Ptri.card = 1 := by omega
      obtain ⟨T0, hT0⟩ := card_eq_one.mp hp1
      have hT0L3 : T0 ∈ L3 := (mem_filter.mp (show T0 ∈ Ptri by rw [hT0]; exact mem_singleton_self _)).1
      have hinj : (univ.filter fun i : Fin 7 => (univ.filter fun j : Fin 7 => adjP i j).card ≤ 3).card ≤ T0.card := by
        refine card_le_card_of_injOn (fun i => (eP i).1) ?_ ?_
        · intro i hi
          have h3 : 3 ≤ nonP (eP i).1 := by have := (mem_filter.mp hi).2; rw [hdegP_eq i] at this; omega
          obtain ⟨T, hT, hmem⟩ := hge3_in_Ptri i h3
          rw [hT0, mem_singleton] at hT; exact hT ▸ hmem
        · intro i1 _ i2 _ h; exact eP.injective (Subtype.ext h)
      rw [h3_L3 T0 hT0L3] at hinj; exact hinj
  obtain ⟨cyc, hcyc⟩ := chvatal_ham_cycle_fin7 adjP hP_sym hP_irr
    (by convert hP_min2) (by convert hP_cnt2) (by convert hP_cnt3)
  let cycV (i : Fin 7) : Fin 13 := (eP (cyc i)).1
  let cycNxt (i : Fin 7) : Fin 7 := ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by decide)⟩
  let cycE (i : Fin 7) : Finset (Fin 13) := {cycV i, cycV (cycNxt i)}
  -- Step 2: Color properties, unique triple T* of vstar, pick c5 ∈ {5, 6} avoiding vstar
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
  obtain ⟨Tstar_set, hTstar_eq⟩ := card_eq_one.mp hvstar_d3
  have hTstar_in : Tstar_set ∈ L3.filter fun t => vstar ∈ t := by rw [hTstar_eq]; exact mem_singleton_self _
  obtain ⟨hTstar_L3, hvstar_Tstar⟩ := mem_filter.mp hTstar_in
  let Tstar : ↑L3 := ⟨Tstar_set, hTstar_L3⟩
  let cstar : Fin 7 := c3 Tstar
  have hvstar_in_S_iff : ∀ c : Fin 7, vstar ∈ S c ↔ c = cstar := fun c => by
    constructor
    · intro hvc
      obtain ⟨A, rfl, hvA⟩ := (hS c vstar).mp hvc
      have hAin : A.1 ∈ ({Tstar_set} : Finset (Finset (Fin 13))) := hTstar_eq ▸ mem_filter.mpr ⟨A.2, hvA⟩
      have hAeq : A = Tstar := Subtype.ext (mem_singleton.mp hAin)
      exact congrArg c3 hAeq
    · rintro rfl; exact (hS cstar vstar).mpr ⟨Tstar, rfl, hvstar_Tstar⟩
  have hS5_card : (S 5).card = 3 := by rw [hScard]; decide
  have hS6_card : (S 6).card = 3 := by rw [hScard]; decide
  have hex_c5 : ∃ c5 : Fin 7, (S c5).card = 3 ∧ vstar ∉ S c5 := by
    by_cases h5 : vstar ∉ S 5
    · exact ⟨5, hS5_card, h5⟩
    · refine ⟨6, hS6_card, fun h6 => ?_⟩
      push Not at h5
      have hc5 := (hvstar_in_S_iff 5).mp h5
      have hc6 := (hvstar_in_S_iff 6).mp h6
      exact absurd (hc5.trans hc6.symm) (by decide)
  obtain ⟨c5, hSc5_card, hvstar_not5⟩ := hex_c5
  obtain ⟨A5, hA5c, hA5eq⟩ := hcol_card3 c5 hSc5_card
  have hcstar_ne5 : cstar ≠ c5 := fun h => hvstar_not5 ((hvstar_in_S_iff c5).mpr h.symm)
  -- Helper: for any u ∈ S c5 ∩ P2 and z ∈ Q with {u, z} ∈ G2, ∃ c ≠ c5 with u ∉ S c ∧ z ∉ S c
  have hex_col_uz : ∀ u ∈ S c5 ∩ P2, ∀ z ∈ Q, {u, z} ∈ G2 → ∃ c : Fin 7, c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c := by
    intro u hu z hzQ huzG2
    obtain ⟨hu5, huP2⟩ := mem_inter.mp hu
    let Cu := (univ.filter fun c : Fin 7 => u ∈ S c).erase c5
    let Cz := univ.filter fun c : Fin 7 => z ∈ S c
    have h5in : c5 ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, hu5⟩
    have hCu_card : Cu.card = 1 := by dsimp only [Cu]; rw [card_erase_of_mem h5in, hv_colors_card u, hdP2 u huP2]
    have hCz_card : Cz.card ≤ 4 := by rw [hv_colors_card z]; exact hd4 z
    have hforb_le5 : (Cu ∪ Cz).card ≤ 5 := (card_union_le _ _).trans (by omega)
    have hsub : (univ.erase c5) \ (Cu ∪ Cz) ⊆ univ.filter fun c : Fin 7 => c ≠ c5 ∧ u ∉ S c ∧ z ∉ S c := by
      intro c hc; obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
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
  -- Helper: for z ∈ Q \ S c5 with {vstar, z} ∈ G2, ∃ c ≠ c5 with vstar ∉ S c ∧ z ∉ S c
  have hex_col_vstar : ∀ z ∈ Q, z ∉ S c5 → ∃ c : Fin 7, c ≠ c5 ∧ vstar ∉ S c ∧ z ∉ S c := by
    intro z hzQ hznot5
    let Cz := univ.filter fun c : Fin 7 => z ∈ S c
    have hCz_card : Cz.card ≤ 4 := by rw [hv_colors_card z]; exact hd4 z
    have hforb_le5 : (insert cstar Cz).card ≤ 5 := (card_insert_le _ _).trans (by omega)
    have hsub : (univ.erase c5) \ (insert cstar Cz) ⊆ univ.filter fun c : Fin 7 => c ≠ c5 ∧ vstar ∉ S c ∧ z ∉ S c := by
      intro c hc; obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
      have hne5 : c ≠ c5 := (mem_erase.mp hc5).1
      rw [mem_insert] at hnot; push Not at hnot
      exact mem_filter.mpr ⟨mem_univ _, hne5, fun h => hnot.1 ((hvstar_in_S_iff c).mp h), fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    have hpos : 0 < ((univ.erase c5) \ (insert cstar Cz)).card := by
      have hsd := card_sdiff_add_card_inter (univ.erase c5) (insert cstar Cz)
      have hin : ((univ.erase c5) ∩ insert cstar Cz).card ≤ 5 := (card_le_card inter_subset_right).trans hforb_le5
      rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    exact ⟨c, (mem_filter.mp (hsub hc)).2⟩
  -- Helper: Q-neighbors of u ∈ S c5 ∩ P2 in G2
  have hQ_nbrs : ∀ u ∈ S c5 ∩ P2, (Q.filter fun q => {u, q} ∈ G2).card ≥ 6 - (3 - (S c5 ∩ P2).card) - 2 := by
    intro u hu
    obtain ⟨hu5, huP2⟩ := mem_inter.mp hu
    have huP : u ∈ P := mem_of_mem_erase huP2
    have huA5 : u ∈ A5.1 := hA5eq ▸ hu5
    have hdu : d3 u = 2 := hdP2 u huP2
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
    have hA5P_eq : A5.1 ∩ P = S c5 ∩ P2 := by
      ext x; simp only [P2, mem_inter, mem_erase]
      constructor
      · rintro ⟨hx5, hxP⟩; exact ⟨hA5eq.symm ▸ hx5, fun h => hvstar_not5 (h ▸ hA5eq.symm ▸ hx5), hxP⟩
      · rintro ⟨hx5, _, hxP⟩; exact ⟨hA5eq ▸ hx5, hxP⟩
    have hA5Q : (A5.1 ∩ Q).card = 3 - (S c5 ∩ P2).card := by
      have h := card_union_of_disjoint (s := A5.1 ∩ P) (t := A5.1 ∩ Q)
        (hPQ_disj.mono inter_subset_right inter_subset_right)
      rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A5.1 A5.2, hA5P_eq] at h; omega
    have hBQ : (B ∩ Q).card ≤ 2 := by
      have hsub : B ∩ Q ⊆ B.erase u := fun x hx =>
        mem_erase.mpr ⟨fun h => disjoint_left.mp hPQ_disj huP (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem huB, h3_L3 B hBL3])
    have hbad_le : (Q.filter fun q => {u, q} ∉ G2).card ≤ (3 - (S c5 ∩ P2).card) + 2 :=
      (card_le_card hbad_sub).trans ((card_union_le _ _).trans (by omega))
    have hsp := card_filter_add_card_filter_not (s := Q) (p := fun q => {u, q} ∈ G2)
    rw [hQ6] at hsp; omega
  -- Helper: Q-neighbors of vstar in G2 (at least 4, and outside S c5 at least 1 + |S c5 ∩ P2|; if qstar ∈ Tstar then at least 2 + |S c5 ∩ P2| in Q4 \ S c5!)
  have hvstar_Q_nbrs : ∀ q ∈ Q, q ∉ Tstar_set → {vstar, q} ∈ G2 := by
    intro q hqQ hqnotT
    have hvq : vstar ≠ q := fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ hqQ)
    refine (hG2_iff vstar q hvq).mpr fun t htL3 ⟨hvt, hqt⟩ => ?_
    have htin : t ∈ ({Tstar_set} : Finset (Finset (Fin 13))) := hTstar_eq ▸ mem_filter.mpr ⟨htL3, hvt⟩
    exact hqnotT (mem_singleton.mp htin ▸ hqt)
  have hTstar_Q_le2 : (Tstar_set ∩ Q).card ≤ 2 := by
    have hsub : Tstar_set ∩ Q ⊆ Tstar_set.erase vstar := fun x hx =>
      mem_erase.mpr ⟨fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvstar_Tstar, h3_L3 Tstar_set hTstar_L3])
  -- Helper: inductively choose distinct Q-partners for any subset S0 ⊆ S c5 ∩ P2 avoiding a forbidden set Fq ⊆ Q
  have hpick_partners : ∀ (S0 : Finset (Fin 13)) (Fq : Finset (Fin 13)),
      S0 ⊆ S c5 ∩ P2 →
      (∀ u ∈ S0, S0.card + Fq.card ≤ (Q.filter fun q => {u, q} ∈ G2).card) →
      ∃ (z : Fin 13 → Fin 13) (c : Fin 13 → Fin 7),
        (∀ u ∈ S0, z u ∈ Q \ Fq ∧ {u, z u} ∈ G2 ∧ c u ≠ c5 ∧ u ∉ S (c u) ∧ z u ∉ S (c u)) ∧
        (∀ u1 ∈ S0, ∀ u2 ∈ S0, u1 ≠ u2 → z u1 ≠ z u2) := by
    intro S0
    induction S0 using Finset.induction_on with
    | empty => intro Fq _ _; exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
    | @insert u0 S' hu0 ih =>
      intro Fq hsub hdeg
      have hS'_sub : S' ⊆ S c5 ∩ P2 := (subset_insert u0 S').trans hsub
      have hdeg' : ∀ u ∈ S', S'.card + Fq.card ≤ (Q.filter fun q => {u, q} ∈ G2).card := fun u hu => by
        have := hdeg u (mem_insert_of_mem hu); rw [card_insert_of_notMem hu0] at this; omega
      obtain ⟨z', c', hz', hinj'⟩ := ih Fq hS'_sub hdeg'
      have hu0_deg := hdeg u0 (mem_insert_self _ _)
      rw [card_insert_of_notMem hu0] at hu0_deg
      let used := Fq ∪ S'.image z'
      have hused_le : used.card ≤ Fq.card + S'.card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      have hpos : 0 < ((Q.filter fun q => {u0, q} ∈ G2) \ used).card := by
        have hsd := card_sdiff_add_card_inter (Q.filter fun q => {u0, q} ∈ G2) used
        have hin : ((Q.filter fun q => {u0, q} ∈ G2) ∩ used).card ≤ used.card := card_le_card inter_subset_right
        omega
      obtain ⟨z0, hz0⟩ := card_pos.mp hpos
      obtain ⟨hz0f, hz0not⟩ := mem_sdiff.mp hz0
      obtain ⟨hz0Q, hz0G2⟩ := mem_filter.mp hz0f
      obtain ⟨c0, hc0ne, hu0not, hz0notS⟩ := hex_col_uz u0 (hsub (mem_insert_self _ _)) z0 hz0Q hz0G2
      refine ⟨fun u => if u = u0 then z0 else z' u, fun u => if u = u0 then c0 else c' u, ?_, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · simp only [↓reduceIte]
          exact ⟨mem_sdiff.mpr ⟨hz0Q, fun h => hz0not (mem_union_left _ h)⟩, hz0G2, hc0ne, hu0not, hz0notS⟩
        · have hne : u ≠ u0 := fun h => hu0 (h ▸ hu')
          simp only [hne, ↓reduceIte]; exact hz' u hu'
      · intro u1 hu1 u2 hu2 hne
        rcases mem_insert.mp hu1 with rfl | h1 <;> rcases mem_insert.mp hu2 with rfl | h2
        · exact absurd rfl hne
        · have hne2 : u2 ≠ u1 := hne.symm
          simp only [↓reduceIte, hne2]
          intro heq; exact hz0not (mem_union_right _ (mem_image.mpr ⟨u2, h2, heq.symm⟩))
        · have hne1 : u1 ≠ u2 := hne
          simp only [↓reduceIte, hne1]
          intro heq; exact hz0not (mem_union_right _ (mem_image.mpr ⟨u1, h1, heq⟩))
        · have hne1 : u1 ≠ u0 := fun h => hu0 (h ▸ h1)
          have hne2 : u2 ≠ u0 := fun h => hu0 (h ▸ h2)
          simp only [hne1, hne2, ↓reduceIte]; exact hinj' u1 h1 u2 h2 hne
  -- Step 3: Build pre-C_7 matching family N0 covering ALL of S c5 ∩ P2, {vstar, q0}, and (when possible) qstar,
  -- plus an optional post-C_7 vertex y0_P2 ∈ P2 \ S c5 when qstar ∈ S c5 ∩ Tstar_set and T2 ∩ P2 nonempty!
  -- Actually bundle everything cleanly into one unified construction:
  -- We produce:
  --   N0 : Fin 7 → Finset (Finset (Fin 13))
  --   q0 : Fin 13 (the partner of vstar in N0, with q0 ∈ Q)
  --   and a Prop/witness that qstar is EITHER already covered by N0, OR qstar ∉ S c5,
  --   OR ∃ y0 ∈ P2 \ S c5, {qstar, y0} ∈ G2 ∧ ∃ c_big ∈ {cstar, c_q}, y0 ∈ S c_big (so after C_7 we add {qstar, y0}!).
  let U0 := P2 ∪ Q3
  have hex_pre : ∃ (N0 : Fin 7 → Finset (Finset (Fin 13))) (q0 : Fin 13),
      q0 ∈ Q ∧
      N0 c5 = ∅ ∧
      (∀ c, N0 c ⊆ G2) ∧
      (∀ c, ∀ e1 ∈ N0 c, ∀ e2 ∈ N0 c, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ c1 c2, c1 ≠ c2 → Disjoint (N0 c1) (N0 c2)) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ N0 c, e ⊆ (S c5 ∩ P2) ∪ {vstar} ∪ Q ∧ (e ∩ Q).Nonempty) ∧
      (∀ c, ∀ e ∈ N0 c, vstar ∈ e → e = {vstar, q0}) ∧
      (∃ c : Fin 7, {vstar, q0} ∈ N0 c) ∧
      (∀ u ∈ S c5 ∩ P2, ∃ c : Fin 7, ∃ e ∈ N0 c, u ∈ e) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e).card ≤
        if v ∈ (S c5 ∩ P2) ∪ {vstar} then 1 else 0) ∧
      (qstar ∉ S c5 ∨ (∃ c : Fin 7, ∃ e ∈ N0 c, qstar ∈ e) ∨
        (qstar ∈ S c5 ∧ (∀ c, ∀ e ∈ N0 c, qstar ∉ e) ∧
          ∃ y0 ∈ P2 \ S c5, {qstar, y0} ∈ G2 ∧ (univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c ∧ y0 ∈ S c).card ≤ 1)) := by
    -- Helper to assemble N0 from a list of pairwise vertex-disjoint edges with colors ≠ c5!
    -- Case 1: qstar ∉ S c5
    by_cases hq5 : qstar ∉ S c5
    · -- Pick q0 ∈ (Q \ Tstar_set) \ S c5
      have hA5P_eq : A5.1 ∩ P = S c5 ∩ P2 := by
        ext x; simp only [P2, mem_inter, mem_erase]
        constructor
        · rintro ⟨hx5, hxP⟩; exact ⟨hA5eq.symm ▸ hx5, fun h => hvstar_not5 (h ▸ hA5eq.symm ▸ hx5), hxP⟩
        · rintro ⟨hx5, _, hxP⟩; exact ⟨hA5eq ▸ hx5, hxP⟩
      have hS5Q : (S c5 ∩ Q).card = 3 - (S c5 ∩ P2).card := by
        have h := card_union_of_disjoint (s := A5.1 ∩ P) (t := A5.1 ∩ Q)
          (hPQ_disj.mono inter_subset_right inter_subset_right)
        rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A5.1 A5.2, hA5P_eq, ← hA5eq] at h; omega
      have hq0_pos : 0 < ((Q \ Tstar_set) \ S c5).card := by
        have h1 := card_sdiff_add_card_inter Q Tstar_set
        have h2 : (Q ∩ Tstar_set).card ≤ 2 := by rw [inter_comm]; exact hTstar_Q_le2
        have h3 := card_sdiff_add_card_inter (Q \ Tstar_set) (S c5)
        have h4 : ((Q \ Tstar_set) ∩ S c5).card ≤ (S c5 ∩ Q).card :=
          card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
        have hle3 : (S c5 ∩ Q).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5_card)
        omega
      obtain ⟨q0, hq0⟩ := card_pos.mp hq0_pos
      obtain ⟨hq0_QT, hq0_not5⟩ := mem_sdiff.mp hq0
      obtain ⟨hq0Q, hq0_notT⟩ := mem_sdiff.mp hq0_QT
      have hq0G2 : {vstar, q0} ∈ G2 := hvstar_Q_nbrs q0 hq0Q hq0_notT
      obtain ⟨c0, hc0ne, hvstar_notc0, hq0_notc0⟩ := hex_col_vstar q0 hq0Q hq0_not5
      -- Pick distinct Q-partners for S c5 ∩ P2 avoiding {q0}
      obtain ⟨z, cz, hz_spec, hz_inj⟩ := hpick_partners (S c5 ∩ P2) {q0} Subset.rfl (fun u hu => by
        have := hQ_nbrs u hu
        have hle3 : (S c5 ∩ P2).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hSc5_card)
        rw [card_singleton]; omega)
      let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
        (if c = c0 then {{vstar, q0}} else ∅) ∪
        (((S c5 ∩ P2).filter fun u => cz u = c).image fun u => {u, z u})
      refine ⟨N0, q0, hq0Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl hq5⟩
      · dsimp only [N0]; rw [if_neg hc0ne.symm, empty_union, image_eq_empty, filter_eq_empty_iff]
        intro u hu; exact (hz_spec u hu).2.2.1
      · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
        · split_ifs at h; rw [mem_singleton.mp h]; exact hq0G2; exact absurd h (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact (hz_spec u (mem_filter.mp hu).1).2.1
      · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2
        have hdisj_v : ∀ u ∈ S c5 ∩ P2, Disjoint ({vstar, q0} : Finset (Fin 13)) {u, z u} := fun u hu => by
          have hz_mem := (hz_spec u hu).1
          obtain ⟨hzQ, hzne⟩ := mem_sdiff.mp hz_mem
          have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp hu).2
          have huv : vstar ≠ u := (mem_erase.mp (mem_inter.mp hu).2).1.symm
          refine disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact huv h
          · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hzQ)
          · exact disjoint_right.mp hPQ_disj hq0Q (h ▸ huP)
          · exact hzne (mem_singleton.mpr h.symm)
        rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
        · split_ifs at h1 h2; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne; exact absurd h1 (notMem_empty _)
        · split_ifs at h1
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; rw [mem_singleton.mp h1]; exact hdisj_v u (mem_filter.mp hu).1
          · exact absurd h1 (notMem_empty _)
        · split_ifs at h2
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; rw [mem_singleton.mp h2]; exact (hdisj_v u (mem_filter.mp hu).1).symm
          · exact absurd h2 (notMem_empty _)
        · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1
          obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2
          have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
          have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
          have hu1P : u1 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2
          have hu2P : u2 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu2).1).2
          have hz1Q : z u1 ∈ Q := (mem_sdiff.mp (hz_spec u1 (mem_filter.mp hu1).1).1).1
          have hz2Q : z u2 ∈ Q := (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1
          refine disjoint_left.mpr fun x hx1 hx2 => ?_
          simp only [mem_insert, mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hu12 h
          · exact disjoint_left.mp hPQ_disj hu1P (h ▸ hz2Q)
          · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ hu2P)
          · exact hz12 h
      · intro c1 c2 hne
        refine disjoint_left.mpr fun e h1 h2 => ?_
        dsimp only [N0] at h1 h2
        rcases mem_union.mp h1 with ha | ha <;> rcases mem_union.mp h2 with hb | hb
        · split_ifs at ha with h1c
          · split_ifs at hb with h2c; exact hne (h1c.trans h2c.symm); exact absurd hb (notMem_empty _)
          · exact absurd ha (notMem_empty _)
        · split_ifs at ha
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
            have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp ha ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hv_in
            rcases hv_in with h | h
            · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
            · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
          · exact absurd ha (notMem_empty _)
        · split_ifs at hb
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
            have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp hb ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hv_in
            rcases hv_in with h | h
            · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
            · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
          · exact absurd hb (notMem_empty _)
        · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp ha
          obtain ⟨u2, hu2, heq⟩ := mem_image.mp hb
          have hu1_in : u1 ∈ ({u2, z u2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hu1_in
          rcases hu1_in with rfl | h
          · exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
          · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2)
              (h ▸ (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1)
      · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
        · split_ifs at h with hcc
          · rw [mem_singleton.mp h, hcc]
            refine disjoint_left.mpr fun x hx hS' => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hvstar_notc0 hS'; exact hq0_notc0 hS'
          · exact absurd h (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
          obtain ⟨hu5, hcz⟩ := mem_filter.mp hu
          rw [← hcz]
          refine disjoint_left.mpr fun x hx hS' => ?_
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with hxu | hxz; exact (hz_spec u hu5).2.2.2.1 (hxu ▸ hS'); exact (hz_spec u hu5).2.2.2.2 (hxz ▸ hS')
      · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
        · split_ifs at h
          · rw [mem_singleton.mp h]
            exact ⟨insert_subset (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
                (singleton_subset_iff.mpr (mem_union_right _ hq0Q)),
              ⟨q0, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hq0Q⟩⟩⟩
          · exact absurd h (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
          have hzQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
          exact ⟨insert_subset (mem_union_left _ (mem_union_left _ (mem_filter.mp hu).1))
              (singleton_subset_iff.mpr (mem_union_right _ hzQ)),
            ⟨z u, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hzQ⟩⟩⟩
      · intro c e he hve; dsimp only [N0] at he; rcases mem_union.mp he with h | h
        · split_ifs at h; exact mem_singleton.mp h; exact absurd h (notMem_empty _)
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with h | h
          · exact absurd h.symm (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
          · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
      · exact ⟨c0, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _)⟩
      · intro u hu; exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩), mem_insert_self _ _⟩
      · intro v hvP
        by_cases hvv : v = vstar
        · rw [if_pos (mem_union_right _ (mem_singleton.mpr hvv))]
          have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c0} := by
            intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
            dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h with hcc; exact mem_singleton.mpr hcc; exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with rfl | rfl
              · exact absurd hvv (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
              · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · by_cases hvu : v ∈ S c5 ∩ P2
          · rw [if_pos (mem_union_left _ hvu)]
            have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
              intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; rcases mem_union.mp he with h | h
              · split_ifs at h
                · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact absurd rfl hvv
                  · exact absurd hvP (disjoint_right.mp hPQ_disj hq0Q)
                · exact absurd h (notMem_empty _)
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                simp only [mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl
                · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
                · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          · rw [if_neg (by simp [hvu, hvv])]
            have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro c hc
              obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; rcases mem_union.mp he with h | h
              · split_ifs at h
                · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl; exact hvv rfl; exact disjoint_left.mp hPQ_disj hvP hq0Q
                · exact absurd h (notMem_empty _)
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                simp only [mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl
                · exact hvu (mem_filter.mp hu).1
                · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
            rw [hemp, card_empty]
    · push Not at hq5
      -- qstar ∈ S c5!
      have hS5P2_le2 : (S c5 ∩ P2).card ≤ 2 := by
        have hdisj : Disjoint (S c5 ∩ P2) {qstar} :=
          disjoint_singleton_right.mpr fun h => disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp h).2) hqstar_Q
        have hsub : (S c5 ∩ P2) ∪ {qstar} ⊆ S c5 := union_subset inter_subset_left (singleton_subset_iff.mpr hq5)
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj, card_singleton, hSc5_card] at hle; omega
      by_cases hqT : qstar ∉ Tstar_set
      · -- Case 2: qstar ∈ S c5, qstar ∉ Tstar_set ⇒ {vstar, qstar} ∈ G2! Use q0 = qstar!
        have hq0G2 : {vstar, qstar} ∈ G2 := hvstar_Q_nbrs qstar hqstar_Q hqT
        -- Find c0 ≠ c5 avoiding vstar and qstar (qstar ∈ S c5 and d3 qstar = 3 ⇒ only 2 colors in Fin 7 \ {c5}!)
        have hex_c0 : ∃ c0 : Fin 7, c0 ≠ c5 ∧ vstar ∉ S c0 ∧ qstar ∉ S c0 := by
          let Cq := (univ.filter fun c : Fin 7 => qstar ∈ S c).erase c5
          have h5in : c5 ∈ univ.filter fun c : Fin 7 => qstar ∈ S c := mem_filter.mpr ⟨mem_univ _, hq5⟩
          have hCq_card : Cq.card = 2 := by dsimp only [Cq]; rw [card_erase_of_mem h5in, hv_colors_card qstar, hqstar_d3]
          have hforb_le3 : (insert cstar Cq).card ≤ 3 := (card_insert_le _ _).trans (by omega)
          have hsub : (univ.erase c5) \ (insert cstar Cq) ⊆ univ.filter fun c : Fin 7 => c ≠ c5 ∧ vstar ∉ S c ∧ qstar ∉ S c := by
            intro c hc; obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
            have hne5 : c ≠ c5 := (mem_erase.mp hc5).1
            rw [mem_insert] at hnot; push Not at hnot
            exact mem_filter.mpr ⟨mem_univ _, hne5, fun h => hnot.1 ((hvstar_in_S_iff c).mp h),
              fun h => hnot.2 (mem_erase.mpr ⟨hne5, mem_filter.mpr ⟨mem_univ _, h⟩⟩)⟩
          have hpos : 0 < ((univ.erase c5) \ (insert cstar Cq)).card := by
            have hsd := card_sdiff_add_card_inter (univ.erase c5) (insert cstar Cq)
            have hin : ((univ.erase c5) ∩ insert cstar Cq).card ≤ 3 := (card_le_card inter_subset_right).trans hforb_le3
            rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd; omega
          obtain ⟨c0, hc0⟩ := card_pos.mp hpos
          exact ⟨c0, (mem_filter.mp (hsub hc0)).2⟩
        obtain ⟨c0, hc0ne, hvstar_notc0, hqstar_notc0⟩ := hex_c0
        obtain ⟨z, cz, hz_spec, hz_inj⟩ := hpick_partners (S c5 ∩ P2) {qstar} Subset.rfl (fun u hu => by
          have := hQ_nbrs u hu; rw [card_singleton]; omega)
        let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
          (if c = c0 then {{vstar, qstar}} else ∅) ∪
          (((S c5 ∩ P2).filter fun u => cz u = c).image fun u => {u, z u})
        refine ⟨N0, qstar, hqstar_Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          Or.inr (Or.inl ⟨c0, {vstar, qstar}, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _), mem_insert_of_mem (mem_singleton_self _)⟩)⟩
        · dsimp only [N0]; rw [if_neg hc0ne.symm, empty_union, image_eq_empty, filter_eq_empty_iff]
          intro u hu; exact (hz_spec u hu).2.2.1
        · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
          · split_ifs at h; rw [mem_singleton.mp h]; exact hq0G2; exact absurd h (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact (hz_spec u (mem_filter.mp hu).1).2.1
        · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2
          have hdisj_v : ∀ u ∈ S c5 ∩ P2, Disjoint ({vstar, qstar} : Finset (Fin 13)) {u, z u} := fun u hu => by
            obtain ⟨hzQ, hzne⟩ := mem_sdiff.mp (hz_spec u hu).1
            have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp hu).2
            have huv : vstar ≠ u := (mem_erase.mp (mem_inter.mp hu).2).1.symm
            refine disjoint_left.mpr fun x h1 h2 => ?_
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact huv h
            · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hzQ)
            · exact disjoint_right.mp hPQ_disj hqstar_Q (h ▸ huP)
            · exact hzne (mem_singleton.mpr h.symm)
          rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
          · split_ifs at h1 h2; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne; exact absurd h1 (notMem_empty _)
          · split_ifs at h1
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; rw [mem_singleton.mp h1]; exact hdisj_v u (mem_filter.mp hu).1
            · exact absurd h1 (notMem_empty _)
          · split_ifs at h2
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; rw [mem_singleton.mp h2]; exact (hdisj_v u (mem_filter.mp hu).1).symm
            · exact absurd h2 (notMem_empty _)
          · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1
            obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2
            have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
            have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
            have hu1P : u1 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2
            have hu2P : u2 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu2).1).2
            have hz1Q : z u1 ∈ Q := (mem_sdiff.mp (hz_spec u1 (mem_filter.mp hu1).1).1).1
            have hz2Q : z u2 ∈ Q := (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1
            refine disjoint_left.mpr fun x hx1 hx2 => ?_
            simp only [mem_insert, mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · exact hu12 h
            · exact disjoint_left.mp hPQ_disj hu1P (h ▸ hz2Q)
            · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ hu2P)
            · exact hz12 h
        · intro c1 c2 hne
          refine disjoint_left.mpr fun e h1 h2 => ?_
          dsimp only [N0] at h1 h2
          rcases mem_union.mp h1 with ha | ha <;> rcases mem_union.mp h2 with hb | hb
          · split_ifs at ha with h1c
            · split_ifs at hb with h2c; exact hne (h1c.trans h2c.symm); exact absurd hb (notMem_empty _)
            · exact absurd ha (notMem_empty _)
          · split_ifs at ha
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
              have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp ha ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with h | h
              · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
              · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
            · exact absurd ha (notMem_empty _)
          · split_ifs at hb
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
              have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp hb ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with h | h
              · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
              · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
            · exact absurd hb (notMem_empty _)
          · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp ha
            obtain ⟨u2, hu2, heq⟩ := mem_image.mp hb
            have hu1_in : u1 ∈ ({u2, z u2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hu1_in
            rcases hu1_in with rfl | h
            · exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
            · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2)
                (h ▸ (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1)
        · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
          · split_ifs at h with hcc
            · rw [mem_singleton.mp h, hcc]
              refine disjoint_left.mpr fun x hx hS' => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvstar_notc0 hS'; exact hqstar_notc0 hS'
            · exact absurd h (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
            obtain ⟨hu5, hcz⟩ := mem_filter.mp hu
            rw [← hcz]
            refine disjoint_left.mpr fun x hx hS' => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with hxu | hxz; exact (hz_spec u hu5).2.2.2.1 (hxu ▸ hS'); exact (hz_spec u hu5).2.2.2.2 (hxz ▸ hS')
        · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
          · split_ifs at h
            · rw [mem_singleton.mp h]
              exact ⟨insert_subset (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
                  (singleton_subset_iff.mpr (mem_union_right _ hqstar_Q)),
                ⟨qstar, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hqstar_Q⟩⟩⟩
            · exact absurd h (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
            have hzQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
            exact ⟨insert_subset (mem_union_left _ (mem_union_left _ (mem_filter.mp hu).1))
                (singleton_subset_iff.mpr (mem_union_right _ hzQ)),
              ⟨z u, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hzQ⟩⟩⟩
        · intro c e he hve; dsimp only [N0] at he; rcases mem_union.mp he with h | h
          · split_ifs at h; exact mem_singleton.mp h; exact absurd h (notMem_empty _)
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | h
            · exact absurd h.symm (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
            · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
        · exact ⟨c0, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _)⟩
        · intro u hu; exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩), mem_insert_self _ _⟩
        · intro v hvP
          by_cases hvv : v = vstar
          · rw [if_pos (mem_union_right _ (mem_singleton.mpr hvv))]
            have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c0} := by
              intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
              dsimp only [N0] at he; rcases mem_union.mp he with h | h
              · split_ifs at h with hcc; exact mem_singleton.mpr hcc; exact absurd h (notMem_empty _)
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                simp only [mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl
                · exact absurd hvv (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
                · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          · by_cases hvu : v ∈ S c5 ∩ P2
            · rw [if_pos (mem_union_left _ hvu)]
              have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
                intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with h | h
                · split_ifs at h
                  · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl; exact absurd rfl hvv; exact absurd hvP (disjoint_right.mp hPQ_disj hqstar_Q)
                  · exact absurd h (notMem_empty _)
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                  simp only [mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
                  · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
              exact (card_le_card hsub).trans (by rw [card_singleton])
            · rw [if_neg (by simp [hvu, hvv])]
              have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro c hc
                obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with h | h
                · split_ifs at h
                  · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl; exact hvv rfl; exact disjoint_left.mp hPQ_disj hvP hqstar_Q
                  · exact absurd h (notMem_empty _)
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                  simp only [mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact hvu (mem_filter.mp hu).1
                  · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
              rw [hemp, card_empty]
      · push Not at hqT
        -- Case 3: qstar ∈ S c5 ∩ Tstar_set!
        -- Find the 3rd triple Bq through qstar (distinct from A5 and Tstar)!
        have hA5_in_q : A5.1 ∈ L3.filter fun t => qstar ∈ t := mem_filter.mpr ⟨A5.2, hA5eq ▸ hq5⟩
        have hTstar_in_q : Tstar.1 ∈ L3.filter fun t => qstar ∈ t := mem_filter.mpr ⟨Tstar.2, hqT⟩
        have hA5_ne_Tstar : A5.1 ≠ Tstar.1 := fun h => hcstar_ne5 (hA5c.symm.trans (congrArg c3 (Subtype.ext h))).symm
        have her2 : (((L3.filter fun t => qstar ∈ t).erase A5.1).erase Tstar.1).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hA5_ne_Tstar.symm, hTstar_in_q⟩), card_erase_of_mem hA5_in_q]
          change d3 qstar - 1 - 1 = 1; omega
        obtain ⟨Bq_set, hBq_eq⟩ := card_eq_one.mp her2
        have hBq_mem : Bq_set ∈ ((L3.filter fun t => qstar ∈ t).erase A5.1).erase Tstar.1 := by rw [hBq_eq]; exact mem_singleton_self _
        obtain ⟨hBq_ne_Tstar, hBq_mem1⟩ := mem_erase.mp hBq_mem
        obtain ⟨hBq_ne_A5, hBq_in_q⟩ := mem_erase.mp hBq_mem1
        obtain ⟨hBq_L3, hqstar_Bq⟩ := mem_filter.mp hBq_in_q
        let Bq : ↑L3 := ⟨Bq_set, hBq_L3⟩
        let cq : Fin 7 := c3 Bq
        have hcq_ne5 : cq ≠ c5 := fun h => hc3 Bq A5 (fun heq => hBq_ne_A5 (congrArg Subtype.val heq))
          ⟨qstar, mem_inter.mpr ⟨hqstar_Bq, hA5eq ▸ hq5⟩⟩ (h.trans hA5c.symm)
        have hcq_ne_cstar : cq ≠ cstar := fun h => hc3 Bq Tstar (fun heq => hBq_ne_Tstar (congrArg Subtype.val heq))
          ⟨qstar, mem_inter.mpr ⟨hqstar_Bq, hqT⟩⟩ h
        have hq_triples : L3.filter (fun t => qstar ∈ t) = {A5.1, Tstar.1, Bq.1} := by
          have hsub : ({A5.1, Tstar.1, Bq.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun t => qstar ∈ t :=
            insert_subset hA5_in_q (insert_subset hTstar_in_q (singleton_subset_iff.mpr hBq_in_q))
          have hcard3 : ({A5.1, Tstar.1, Bq.1} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem (by
              intro hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with h | h; exact hA5_ne_Tstar h; exact hBq_ne_A5 h.symm),
              card_pair (show Tstar.1 ≠ Bq.1 from hBq_ne_Tstar.symm)]
          exact (eq_of_subset_of_card_le hsub (by rw [hcard3]; change d3 qstar ≤ 3; omega)).symm
        -- At least one of cstar, cq has (S c).card = 6 (since c5 already uses one of {5, 6}!)
        have hex_big : ∃ (cbig : Fin 7) (T1 Tother : ↑L3),
            (cbig = cstar ∨ cbig = cq) ∧ (S cbig).card = 6 ∧ c3 T1 = cbig ∧
            ({T1.1, Tother.1} : Finset (Finset (Fin 13))) = {Tstar.1, Bq.1} ∧ T1.1 ≠ Tother.1 := by
          by_cases hcs6 : (S cstar).card = 6
          · exact ⟨cstar, Tstar, Bq, Or.inl rfl, hcs6, rfl, rfl, hBq_ne_Tstar.symm⟩
          · have hcq6 : (S cq).card = 6 := by
              have h5_ge : 5 ≤ c5.1 := by by_contra hlt; have := hScard c5; rw [if_pos (by omega)] at this; omega
              have hcs_ge : 5 ≤ cstar.1 := by by_contra hlt; have := hScard cstar; rw [if_pos (by omega)] at this; omega
              have hcq_lt : cq.1 < 5 := by
                have hne1 : cq.1 ≠ c5.1 := fun h => hcq_ne5 (Fin.ext h)
                have hne2 : cq.1 ≠ cstar.1 := fun h => hcq_ne_cstar (Fin.ext h)
                have hne3 : cstar.1 ≠ c5.1 := fun h => hcstar_ne5 (Fin.ext h)
                omega
              rw [hScard cq, if_pos hcq_lt]
            exact ⟨cq, Bq, Tstar, Or.inr rfl, hcq6, rfl, pair_comm _ _, hBq_ne_Tstar⟩
        obtain ⟨cbig, T1, Tother, hcbig_mem, hSbig6, hT1c, hT_pair, hT1_ne_To⟩ := hex_big
        obtain ⟨X1, X2, hX12, hX1c, hX2c, hXdisj, hXeq⟩ := hcol_card6 cbig hSbig6
        -- Pick T2 ∈ {X1, X2} distinct from T1!
        have hex_T2 : ∃ T2 : ↑L3, c3 T2 = cbig ∧ Disjoint T1.1 T2.1 ∧ T2.1 ⊆ S cbig := by
          by_cases h1 : X1 = T1
          · exact ⟨X2, hX2c, h1 ▸ hXdisj, hXeq ▸ subset_union_right⟩
          · exact ⟨X1, hX1c, disjoint_left.mpr fun v hv1 hvX1 =>
              hc3 T1 X1 (Ne.symm h1) ⟨v, mem_inter.mpr ⟨hv1, hvX1⟩⟩ (hT1c.trans hX1c.symm), hXeq ▸ subset_union_left⟩
        obtain ⟨T2, hT2c, hT12_disj, hT2_sub_Sbig⟩ := hex_T2
        -- T2 \ (A5.1 ∪ Tother.1) is nonempty!
        have hT2_ne_A5 : T2.1 ≠ A5.1 := fun h => by
          have : cbig = c5 := hT2c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA5c)
          rcases hcbig_mem with rfl | rfl; exact hcstar_ne5 this; exact hcq_ne5 this
        have hT2_ne_To : T2.1 ≠ Tother.1 := fun h => by
          have hTc : c3 Tother = cbig := (congrArg c3 (Subtype.ext h)).symm.trans hT2c
          have hTo_q : qstar ∈ Tother.1 := by
            have hmem : Tother.1 ∈ ({Tstar.1, Bq.1} : Finset (Finset (Fin 13))) := hT_pair ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h1 | h1; exact h1 ▸ hqT; exact h1 ▸ hqstar_Bq
          have hT1_q : qstar ∈ T1.1 := by
            have hmem : T1.1 ∈ ({Tstar.1, Bq.1} : Finset (Finset (Fin 13))) := hT_pair ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h1 | h1; exact h1 ▸ hqT; exact h1 ▸ hqstar_Bq
          exact hc3 T1 Tother (fun heq => hT1_ne_To (congrArg Subtype.val heq))
            ⟨qstar, mem_inter.mpr ⟨hT1_q, hTo_q⟩⟩ (hT1c.trans hTc.symm)
        have hT2_diff_pos : 0 < (T2.1 \ (A5.1 ∪ Tother.1)).card := by
          have h1 : (T2.1 ∩ A5.1).card ≤ 1 := hlin T2.1 (mem_filter.mp T2.2).1 A5.1 (mem_filter.mp A5.2).1 hT2_ne_A5
          have h2 : (T2.1 ∩ Tother.1).card ≤ 1 := hlin T2.1 (mem_filter.mp T2.2).1 Tother.1 (mem_filter.mp Tother.2).1 hT2_ne_To
          have hin : (T2.1 ∩ (A5.1 ∪ Tother.1)).card ≤ 2 := by
            rw [inter_union_distrib_left]; exact (card_union_le _ _).trans (by omega)
          have hsd := card_sdiff_add_card_inter T2.1 (A5.1 ∪ Tother.1)
          rw [h3_L3 T2.1 T2.2] at hsd; omega
        obtain ⟨y0, hy0⟩ := card_pos.mp hT2_diff_pos
        obtain ⟨hy0_T2, hy0_not⟩ := mem_sdiff.mp hy0
        rw [mem_union] at hy0_not; push Not at hy0_not
        have hy0_notT1 : y0 ∉ T1.1 := disjoint_right.mp hT12_disj hy0_T2
        have hy0_not_all : y0 ∉ A5.1 ∧ y0 ∉ Tstar.1 ∧ y0 ∉ Bq.1 := by
          refine ⟨hy0_not.1, ?_, ?_⟩
          · have hmem : Tstar.1 ∈ ({T1.1, Tother.1} : Finset (Finset (Fin 13))) := hT_pair.symm ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h; exact h ▸ hy0_notT1; exact h ▸ hy0_not.2
          · have hmem : Bq.1 ∈ ({T1.1, Tother.1} : Finset (Finset (Fin 13))) := hT_pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h; exact h ▸ hy0_notT1; exact h ▸ hy0_not.2
        have hy0_ne_q : qstar ≠ y0 := fun h => hy0_not_all.1 (h ▸ hA5eq ▸ hq5)
        have hqy0_G2 : {qstar, y0} ∈ G2 := by
          refine (hG2_iff qstar y0 hy0_ne_q).mpr fun t htL3 ⟨hqt, hyt⟩ => ?_
          have ht_in : t ∈ ({A5.1, Tstar.1, Bq.1} : Finset (Finset (Fin 13))) := hq_triples ▸ mem_filter.mpr ⟨htL3, hqt⟩
          simp only [mem_insert, mem_singleton] at ht_in
          rcases ht_in with rfl | rfl | rfl
          · exact hy0_not_all.1 hyt
          · exact hy0_not_all.2.1 hyt
          · exact hy0_not_all.2.2 hyt
        have hy0_in_Sbig : y0 ∈ S cbig := hT2_sub_Sbig hy0_T2
        have hy0_ne_vstar : y0 ≠ vstar := fun h => hy0_not_all.2.1 (h ▸ hvstar_Tstar)
        have hqstar_S_iff : ∀ c : Fin 7, qstar ∈ S c ↔ c = c5 ∨ c = cstar ∨ c = cq := fun c => by
          constructor
          · intro hqc
            obtain ⟨A, rfl, hqA⟩ := (hS c qstar).mp hqc
            have hAin : A.1 ∈ ({A5.1, Tstar.1, Bq.1} : Finset (Finset (Fin 13))) := hq_triples ▸ mem_filter.mpr ⟨A.2, hqA⟩
            simp only [mem_insert, mem_singleton] at hAin
            rcases hAin with h | h | h
            · exact Or.inl ((congrArg c3 (Subtype.ext h)).trans hA5c)
            · exact Or.inr (Or.inl (congrArg c3 (Subtype.ext h)))
            · exact Or.inr (Or.inr (congrArg c3 (Subtype.ext h)))
          · rintro (rfl | rfl | rfl)
            · exact hq5
            · exact (hS cstar qstar).mpr ⟨Tstar, rfl, hqT⟩
            · exact (hS cq qstar).mpr ⟨Bq, rfl, hqstar_Bq⟩
        -- Count Q4 \ (S c5 ∪ Tstar_set) for q0:
        have hTstar_Q4_le1 : (Tstar_set ∩ Q4).card ≤ 1 := by
          have hsub : Tstar_set ∩ Q4 ⊆ (Tstar_set.erase vstar).erase qstar := fun x hx => by
            obtain ⟨hxT, hxQ4⟩ := mem_inter.mp hx
            have hne1 : x ≠ vstar := fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ hQ34_union ▸ mem_union_right _ hxQ4)
            have hne2 : x ≠ qstar := fun h => disjoint_right.mp hQ34_disj hxQ4 (h ▸ hqstar_Q3)
            exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hxT⟩⟩
          have hqne : qstar ≠ vstar := fun h => disjoint_left.mp hPQ_disj hvstarP (h ▸ hqstar_Q)
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hqne, hqT⟩), card_erase_of_mem hvstar_Tstar, h3_L3 Tstar_set hTstar_L3])
        have hS5_Q4 : (S c5 ∩ Q4).card = 2 - (S c5 ∩ P2).card := by
          have hdisj1 : Disjoint (S c5 ∩ P2) (S c5 ∩ Q4) :=
            disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp h1).2) (hQ34_union ▸ mem_union_right _ (mem_inter.mp h2).2)
          have hdisj2 : Disjoint ((S c5 ∩ P2) ∪ (S c5 ∩ Q4)) {qstar} :=
            disjoint_singleton_right.mpr fun h => by
              rcases mem_union.mp h with h1 | h2
              · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp h1).2) hqstar_Q
              · exact disjoint_right.mp hQ34_disj (mem_inter.mp h2).2 hqstar_Q3
          have hun : ((S c5 ∩ P2) ∪ (S c5 ∩ Q4)) ∪ {qstar} = S c5 := by
            ext x; simp only [mem_union, mem_inter, mem_singleton]
            constructor
            · rintro ((⟨hx5, _⟩ | ⟨hx5, _⟩) | rfl) <;> assumption
            · intro hx5
              by_cases hxq : x = qstar
              · exact Or.inr hxq
              · rcases mem_union.mp (hPQ_union.symm ▸ mem_univ x) with hxP | hxQ
                · exact Or.inl (Or.inl ⟨hx5, mem_erase.mpr ⟨fun h => hvstar_not5 (h ▸ hx5), hxP⟩⟩)
                · have hxQ4 : x ∈ Q4 := (mem_union.mp (hQ34_union.symm ▸ hxQ)).resolve_left (fun h => hxq (mem_singleton.mp (hQ3_eq ▸ h)))
                  exact Or.inl (Or.inr ⟨hx5, hxQ4⟩)
          have hc := card_union_of_disjoint hdisj2
          rw [hun, card_union_of_disjoint hdisj1, card_singleton, hSc5_card] at hc; omega
        by_cases hy0Q : y0 ∈ Q
        · -- Subcase 3a: y0 ∈ Q ⇒ put {qstar, y0} in N0(cy) and avoid {y0} when picking z and q0!
          have hex_cy : ∃ cy : Fin 7, cy ≠ c5 ∧ qstar ∉ S cy ∧ y0 ∉ S cy := by
            let Cy := univ.filter fun c : Fin 7 => y0 ∈ S c
            have hbig_in : cbig ∈ Cy := mem_filter.mpr ⟨mem_univ _, hy0_in_Sbig⟩
            have hCy_le4 : Cy.card ≤ 4 := by rw [hv_colors_card y0]; exact hd4 y0
            have hsub : (univ.erase c5) \ ({cstar, cq} ∪ Cy) ⊆ univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c ∧ y0 ∉ S c := by
              intro c hc; obtain ⟨hc5, hnot⟩ := mem_sdiff.mp hc
              have hne5 : c ≠ c5 := (mem_erase.mp hc5).1
              rw [mem_union, mem_insert, mem_singleton] at hnot; push Not at hnot
              exact mem_filter.mpr ⟨mem_univ _, hne5, fun h => by
                rcases (hqstar_S_iff c).mp h with rfl | rfl | rfl
                · exact hne5 rfl
                · exact hnot.1.1 rfl
                · exact hnot.1.2 rfl, fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
            have hun_le5 : ({cstar, cq} ∪ Cy).card ≤ 5 := by
              have h1 := card_union_add_card_inter ({cstar, cq} : Finset (Fin 7)) Cy
              have hbig_inter : cbig ∈ ({cstar, cq} : Finset (Fin 7)) ∩ Cy :=
                mem_inter.mpr ⟨by rcases hcbig_mem with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _), hbig_in⟩
              have hpos : 1 ≤ (({cstar, cq} : Finset (Fin 7)) ∩ Cy).card := card_pos.mpr ⟨cbig, hbig_inter⟩
              have h2 : ({cstar, cq} : Finset (Fin 7)).card ≤ 2 := card_le_two
              omega
            have hpos : 0 < ((univ.erase c5) \ ({cstar, cq} ∪ Cy)).card := by
              have hsd := card_sdiff_add_card_inter (univ.erase c5) ({cstar, cq} ∪ Cy)
              have hin : ((univ.erase c5) ∩ ({cstar, cq} ∪ Cy)).card ≤ 5 := (card_le_card inter_subset_right).trans hun_le5
              rw [card_erase_of_mem (mem_univ c5), card_univ, Fintype.card_fin] at hsd; omega
            obtain ⟨cy, hcy⟩ := card_pos.mp hpos
            exact ⟨cy, (mem_filter.mp (hsub hcy)).2⟩
          obtain ⟨cy, hcy_ne5, hqstar_notcy, hy0_notcy⟩ := hex_cy
          obtain ⟨z, cz, hz_spec, hz_inj⟩ := hpick_partners (S c5 ∩ P2) {y0} Subset.rfl (fun u hu => by
            have := hQ_nbrs u hu; rw [card_singleton]; omega)
          -- Now pick q0 ∈ Q4 \ (S c5 ∪ Tstar_set ∪ {y0} ∪ (S c5 ∩ P2).image z)
          -- Note |Q4 \ (S c5 ∪ Tstar_set)| ≥ 5 - (2 - w5) - 1 = 2 + w5, and |{y0} ∪ image z| ≤ 1 + w5, so ≥ 1!
          let Fq0 := (S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4) ∪ {y0} ∪ (S c5 ∩ P2).image z
          have hq0_pos : 0 < (Q4 \ Fq0).card := by
            have hFq0_le : Fq0.card ≤ (2 - (S c5 ∩ P2).card) + 1 + 1 + (S c5 ∩ P2).card := by
              dsimp only [Fq0]
              have h1 := card_union_le ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4) ∪ {y0}) ((S c5 ∩ P2).image z)
              have h2 := card_union_le ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4)) {y0}
              have h3 := card_union_le (S c5 ∩ Q4) (Tstar_set ∩ Q4)
              have h4 : ((S c5 ∩ P2).image z).card ≤ (S c5 ∩ P2).card := card_image_le
              rw [card_singleton] at h2; omega
            have hsd := card_sdiff_add_card_inter Q4 Fq0
            have hin : (Q4 ∩ Fq0).card ≤ Fq0.card := card_le_card inter_subset_right
            omega
          obtain ⟨q0, hq0⟩ := card_pos.mp hq0_pos
          obtain ⟨hq0Q4, hq0notF⟩ := mem_sdiff.mp hq0
          have hq0Q : q0 ∈ Q := hQ34_union ▸ mem_union_right _ hq0Q4
          have hq0_not5 : q0 ∉ S c5 := fun h => hq0notF (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h, hq0Q4⟩))))
          have hq0_notT : q0 ∉ Tstar_set := fun h => hq0notF (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h, hq0Q4⟩))))
          have hq0_ney0 : q0 ≠ y0 := fun h => hq0notF (mem_union_left _ (mem_union_right _ (mem_singleton.mpr h)))
          have hq0_notz : ∀ u ∈ S c5 ∩ P2, z u ≠ q0 := fun u hu h => hq0notF (mem_union_right _ (mem_image.mpr ⟨u, hu, h⟩))
          have hq0_neqstar : q0 ≠ qstar := fun h => disjoint_right.mp hQ34_disj hq0Q4 (h ▸ hqstar_Q3)
          have hq0G2 : {vstar, q0} ∈ G2 := hvstar_Q_nbrs q0 hq0Q hq0_notT
          obtain ⟨c0, hc0ne, hvstar_notc0, hq0_notc0⟩ := hex_col_vstar q0 hq0Q hq0_not5
          let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
            (if c = cy then {{qstar, y0}} else ∅) ∪
            (if c = c0 then {{vstar, q0}} else ∅) ∪
            (((S c5 ∩ P2).filter fun u => cz u = c).image fun u => {u, z u})
          refine ⟨N0, q0, hq0Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            Or.inr (Or.inl ⟨cy, {qstar, y0}, mem_union_left _ (mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _)), mem_insert_self _ _⟩)⟩
          · dsimp only [N0]; rw [if_neg hcy_ne5.symm, if_neg hc0ne.symm, empty_union, empty_union, image_eq_empty, filter_eq_empty_iff]
            intro u hu; exact (hz_spec u hu).2.2.1
          · intro c e he; dsimp only [N0] at he
            rcases mem_union.mp he with h1 | h2
            · rcases mem_union.mp h1 with ha | hb
              · split_ifs at ha; rw [mem_singleton.mp ha]; exact hqy0_G2; exact absurd ha (notMem_empty _)
              · split_ifs at hb; rw [mem_singleton.mp hb]; exact hq0G2; exact absurd hb (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; exact (hz_spec u (mem_filter.mp hu).1).2.1
          · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2
            have hdisj_qv : Disjoint ({qstar, y0} : Finset (Fin 13)) {vstar, q0} := by
              refine disjoint_left.mpr fun x h1 h2 => ?_
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact disjoint_right.mp hPQ_disj hqstar_Q (h ▸ hvstarP)
              · exact hq0_neqstar.symm h
              · exact hy0_ne_vstar h
              · exact hq0_ney0.symm h
            have hdisj_qu : ∀ u ∈ S c5 ∩ P2, Disjoint ({qstar, y0} : Finset (Fin 13)) {u, z u} := fun u hu => by
              obtain ⟨hzQ, hzne_y0⟩ := mem_sdiff.mp (hz_spec u hu).1
              have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp hu).2
              have hz_ne_q : z u ≠ qstar := fun h => by
                have huq : u ≠ qstar := fun h' => disjoint_left.mp hPQ_disj huP (h' ▸ hqstar_Q)
                exact ((hG2_iff u qstar huq).mp (h ▸ (hz_spec u hu).2.1)) A5.1 A5.2 ⟨hA5eq ▸ (mem_inter.mp hu).1, hA5eq ▸ hq5⟩
              refine disjoint_left.mpr fun x h1 h2 => ?_
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact disjoint_right.mp hPQ_disj hqstar_Q (h ▸ huP)
              · exact hz_ne_q h.symm
              · exact disjoint_right.mp hPQ_disj hy0Q (h ▸ huP)
              · exact hzne_y0 (mem_singleton.mpr h.symm)
            have hdisj_vu : ∀ u ∈ S c5 ∩ P2, Disjoint ({vstar, q0} : Finset (Fin 13)) {u, z u} := fun u hu => by
              have hzQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u hu).1).1
              have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp hu).2
              have huv : vstar ≠ u := (mem_erase.mp (mem_inter.mp hu).2).1.symm
              refine disjoint_left.mpr fun x h1 h2 => ?_
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact huv h
              · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hzQ)
              · exact disjoint_right.mp hPQ_disj hq0Q (h ▸ huP)
              · exact hq0_notz u hu h.symm
            rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
            · rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
              · split_ifs at h1a h2a; rw [mem_singleton.mp h1a, mem_singleton.mp h2a] at hne; exact absurd rfl hne; exact absurd h1a (notMem_empty _)
              · split_ifs at h1a; split_ifs at h2b; rw [mem_singleton.mp h1a, mem_singleton.mp h2b]; exact hdisj_qv
                exact absurd h2b (notMem_empty _); exact absurd h1a (notMem_empty _)
              · split_ifs at h1b; split_ifs at h2a; rw [mem_singleton.mp h1b, mem_singleton.mp h2a]; exact hdisj_qv.symm
                exact absurd h2a (notMem_empty _); exact absurd h1b (notMem_empty _)
              · split_ifs at h1b h2b; rw [mem_singleton.mp h1b, mem_singleton.mp h2b] at hne; exact absurd rfl hne; exact absurd h1b (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
              rcases mem_union.mp h1 with h1a | h1b
              · split_ifs at h1a; rw [mem_singleton.mp h1a]; exact hdisj_qu u (mem_filter.mp hu).1; exact absurd h1a (notMem_empty _)
              · split_ifs at h1b; rw [mem_singleton.mp h1b]; exact hdisj_vu u (mem_filter.mp hu).1; exact absurd h1b (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
              rcases mem_union.mp h2 with h2a | h2b
              · split_ifs at h2a; rw [mem_singleton.mp h2a]; exact (hdisj_qu u (mem_filter.mp hu).1).symm; exact absurd h2a (notMem_empty _)
              · split_ifs at h2b; rw [mem_singleton.mp h2b]; exact (hdisj_vu u (mem_filter.mp hu).1).symm; exact absurd h2b (notMem_empty _)
            · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1
              obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2
              have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
              have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
              have hu1P : u1 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2
              have hu2P : u2 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu2).1).2
              have hz1Q : z u1 ∈ Q := (mem_sdiff.mp (hz_spec u1 (mem_filter.mp hu1).1).1).1
              have hz2Q : z u2 ∈ Q := (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1
              refine disjoint_left.mpr fun x hx1 hx2 => ?_
              simp only [mem_insert, mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · exact hu12 h
              · exact disjoint_left.mp hPQ_disj hu1P (h ▸ hz2Q)
              · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ hu2P)
              · exact hz12 h
          · intro c1 c2 hne
            refine disjoint_left.mpr fun e h1 h2 => ?_
            dsimp only [N0] at h1 h2
            rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
            · rcases mem_union.mp h1' with h1a | h1b <;> rcases mem_union.mp h2' with h2a | h2b
              · split_ifs at h1a with hc1
                · split_ifs at h2a with hc2; exact hne (hc1.trans hc2.symm); exact absurd h2a (notMem_empty _)
                · exact absurd h1a (notMem_empty _)
              · split_ifs at h1a
                · split_ifs at h2b
                  · have hv : vstar ∈ ({qstar, y0} : Finset (Fin 13)) := (mem_singleton.mp h1a).symm ▸ (mem_singleton.mp h2b) ▸ mem_insert_self _ _
                    simp only [mem_insert, mem_singleton] at hv
                    rcases hv with h | h
                    · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hqstar_Q)
                    · exact hy0_ne_vstar h.symm
                  · exact absurd h2b (notMem_empty _)
                · exact absurd h1a (notMem_empty _)
              · split_ifs at h1b
                · split_ifs at h2a
                  · have hv : vstar ∈ ({qstar, y0} : Finset (Fin 13)) := (mem_singleton.mp h2a).symm ▸ (mem_singleton.mp h1b) ▸ mem_insert_self _ _
                    simp only [mem_insert, mem_singleton] at hv
                    rcases hv with h | h
                    · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hqstar_Q)
                    · exact hy0_ne_vstar h.symm
                  · exact absurd h2a (notMem_empty _)
                · exact absurd h1b (notMem_empty _)
              · split_ifs at h1b with hc1
                · split_ifs at h2b with hc2; exact hne (hc1.trans hc2.symm); exact absurd h2b (notMem_empty _)
                · exact absurd h1b (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2'
              have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu).1).2
              rcases mem_union.mp h1' with h1a | h1b
              · split_ifs at h1a
                · have huin : u ∈ ({qstar, y0} : Finset (Fin 13)) := mem_singleton.mp h1a ▸ mem_insert_self _ _
                  simp only [mem_insert, mem_singleton] at huin
                  rcases huin with h | h
                  · exact disjoint_left.mp hPQ_disj huP (h ▸ hqstar_Q)
                  · exact disjoint_left.mp hPQ_disj huP (h ▸ hy0Q)
                · exact absurd h1a (notMem_empty _)
              · split_ifs at h1b
                · have hv : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp h1b ▸ mem_insert_self _ _
                  simp only [mem_insert, mem_singleton] at hv
                  rcases hv with h | h
                  · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
                  · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
                · exact absurd h1b (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1'
              have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu).1).2
              rcases mem_union.mp h2' with h2a | h2b
              · split_ifs at h2a
                · have huin : u ∈ ({qstar, y0} : Finset (Fin 13)) := mem_singleton.mp h2a ▸ mem_insert_self _ _
                  simp only [mem_insert, mem_singleton] at huin
                  rcases huin with h | h
                  · exact disjoint_left.mp hPQ_disj huP (h ▸ hqstar_Q)
                  · exact disjoint_left.mp hPQ_disj huP (h ▸ hy0Q)
                · exact absurd h2a (notMem_empty _)
              · split_ifs at h2b
                · have hv : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp h2b ▸ mem_insert_self _ _
                  simp only [mem_insert, mem_singleton] at hv
                  rcases hv with h | h
                  · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
                  · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
                · exact absurd h2b (notMem_empty _)
            · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1'
              obtain ⟨u2, hu2, heq⟩ := mem_image.mp h2'
              have hu1_in : u1 ∈ ({u2, z u2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hu1_in
              rcases hu1_in with rfl | h
              · exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
              · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2)
                  (h ▸ (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1)
          · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
            · rcases mem_union.mp h1 with ha | hb
              · split_ifs at ha with hcc
                · rw [mem_singleton.mp ha, hcc]
                  refine disjoint_left.mpr fun x hx hS' => ?_
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl; exact hqstar_notcy hS'; exact hy0_notcy hS'
                · exact absurd ha (notMem_empty _)
              · split_ifs at hb with hcc
                · rw [mem_singleton.mp hb, hcc]
                  refine disjoint_left.mpr fun x hx hS' => ?_
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl; exact hvstar_notc0 hS'; exact hq0_notc0 hS'
                · exact absurd hb (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
              obtain ⟨hu5, hcz⟩ := mem_filter.mp hu
              rw [← hcz]
              refine disjoint_left.mpr fun x hx hS' => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with hxu | hxz; exact (hz_spec u hu5).2.2.2.1 (hxu ▸ hS'); exact (hz_spec u hu5).2.2.2.2 (hxz ▸ hS')
          · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
            · rcases mem_union.mp h1 with ha | hb
              · split_ifs at ha
                · rw [mem_singleton.mp ha]
                  exact ⟨insert_subset (mem_union_right _ hqstar_Q) (singleton_subset_iff.mpr (mem_union_right _ hy0Q)),
                    ⟨qstar, mem_inter.mpr ⟨mem_insert_self _ _, hqstar_Q⟩⟩⟩
                · exact absurd ha (notMem_empty _)
              · split_ifs at hb
                · rw [mem_singleton.mp hb]
                  exact ⟨insert_subset (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
                      (singleton_subset_iff.mpr (mem_union_right _ hq0Q)),
                    ⟨q0, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hq0Q⟩⟩⟩
                · exact absurd hb (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
              have hzQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
              exact ⟨insert_subset (mem_union_left _ (mem_union_left _ (mem_filter.mp hu).1))
                  (singleton_subset_iff.mpr (mem_union_right _ hzQ)),
                ⟨z u, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hzQ⟩⟩⟩
          · intro c e he hve; dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
            · rcases mem_union.mp h1 with ha | hb
              · split_ifs at ha
                · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                  rcases hve with h | h
                  · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ hqstar_Q))
                  · exact absurd h.symm hy0_ne_vstar
                · exact absurd ha (notMem_empty _)
              · split_ifs at hb; exact mem_singleton.mp hb; exact absurd hb (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | h
              · exact absurd h.symm (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
              · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
          · exact ⟨c0, mem_union_left _ (mem_union_right _ (by rw [if_pos rfl]; exact mem_singleton_self _))⟩
          · intro u hu; exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩), mem_insert_self _ _⟩
          · intro v hvP
            by_cases hvv : v = vstar
            · rw [if_pos (mem_union_right _ (mem_singleton.mpr hvv))]
              have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c0} := by
                intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
                · rcases mem_union.mp h1 with ha | hb
                  · split_ifs at ha
                    · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                      rcases hve with rfl | rfl
                      · exact absurd hvP (disjoint_right.mp hPQ_disj hqstar_Q)
                      · exact absurd hvP (disjoint_right.mp hPQ_disj hy0Q)
                    · exact absurd ha (notMem_empty _)
                  · split_ifs at hb with hcc; exact mem_singleton.mpr hcc; exact absurd hb (notMem_empty _)
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
                  simp only [mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact absurd hvv (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
                  · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
              exact (card_le_card hsub).trans (by rw [card_singleton])
            · by_cases hvu : v ∈ S c5 ∩ P2
              · rw [if_pos (mem_union_left _ hvu)]
                have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
                  intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                  dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
                  · rcases mem_union.mp h1 with ha | hb
                    · split_ifs at ha
                      · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                        rcases hve with rfl | rfl
                        · exact absurd hvP (disjoint_right.mp hPQ_disj hqstar_Q)
                        · exact absurd hvP (disjoint_right.mp hPQ_disj hy0Q)
                      · exact absurd ha (notMem_empty _)
                    · split_ifs at hb
                      · rw [mem_singleton.mp hb, mem_insert, mem_singleton] at hve
                        rcases hve with rfl | rfl; exact absurd rfl hvv; exact absurd hvP (disjoint_right.mp hPQ_disj hq0Q)
                      · exact absurd hb (notMem_empty _)
                  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
                    simp only [mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl
                    · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
                    · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
                exact (card_le_card hsub).trans (by rw [card_singleton])
              · rw [if_neg (by simp [hvu, hvv])]
                have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro c hc
                  obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                  dsimp only [N0] at he; rcases mem_union.mp he with h1 | h2
                  · rcases mem_union.mp h1 with ha | hb
                    · split_ifs at ha
                      · rw [mem_singleton.mp ha, mem_insert, mem_singleton] at hve
                        rcases hve with rfl | rfl; exact disjoint_left.mp hPQ_disj hvP hqstar_Q; exact disjoint_left.mp hPQ_disj hvP hy0Q
                      · exact absurd ha (notMem_empty _)
                    · split_ifs at hb
                      · rw [mem_singleton.mp hb, mem_insert, mem_singleton] at hve
                        rcases hve with rfl | rfl; exact hvv rfl; exact disjoint_left.mp hPQ_disj hvP hq0Q
                      · exact absurd hb (notMem_empty _)
                  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2
                    simp only [mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl
                    · exact hvu (mem_filter.mp hu).1
                    · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
                rw [hemp, card_empty]
        · -- Subcase 3b: y0 ∉ Q ⇒ y0 ∈ P2 \ S c5, and y0 ∈ S cbig (cbig ∈ {cstar, cq}) so ≤ 1 triple-color in Free(qstar)!
          have hy0P : y0 ∈ P := (mem_union.mp (hPQ_union.symm ▸ mem_univ y0)).resolve_right hy0Q
          have hy0P2 : y0 ∈ P2 := mem_erase.mpr ⟨hy0_ne_vstar, hy0P⟩
          have hy0_not5 : y0 ∉ S c5 := fun h => hy0_not_all.1 (hA5eq ▸ h)
          have hy0_free_le1 : (univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c ∧ y0 ∈ S c).card ≤ 1 := by
            have hsub : (univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c ∧ y0 ∈ S c) ⊆
                (univ.filter fun c : Fin 7 => y0 ∈ S c).erase cbig := by
              intro c hc
              obtain ⟨_, _, hqnot, hyS⟩ := mem_filter.mp hc
              have hne : c ≠ cbig := fun h => by
                rw [h] at hqnot
                exact hqnot ((hqstar_S_iff cbig).mpr (by rcases hcbig_mem with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)))
              exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hyS⟩⟩
            have hbig_in : cbig ∈ univ.filter fun c : Fin 7 => y0 ∈ S c := mem_filter.mpr ⟨mem_univ _, hy0_in_Sbig⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbig_in, hv_colors_card y0, hdP2 y0 hy0P2])
          -- Pick q0 ∈ Q4 \ (S c5 ∪ Tstar_set), then pick z for S c5 ∩ P2 avoiding {q0}
          have hq0_pos : 0 < (Q4 \ ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4))).card := by
            have hle : ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4)).card ≤ 3 :=
              (card_union_le _ _).trans (by omega)
            have hsd := card_sdiff_add_card_inter Q4 ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4))
            have hin : (Q4 ∩ ((S c5 ∩ Q4) ∪ (Tstar_set ∩ Q4))).card ≤ 3 := (card_le_card inter_subset_right).trans hle
            omega
          obtain ⟨q0, hq0⟩ := card_pos.mp hq0_pos
          obtain ⟨hq0Q4, hq0not⟩ := mem_sdiff.mp hq0
          have hq0Q : q0 ∈ Q := hQ34_union ▸ mem_union_right _ hq0Q4
          have hq0_not5 : q0 ∉ S c5 := fun h => hq0not (mem_union_left _ (mem_inter.mpr ⟨h, hq0Q4⟩))
          have hq0_notT : q0 ∉ Tstar_set := fun h => hq0not (mem_union_right _ (mem_inter.mpr ⟨h, hq0Q4⟩))
          have hq0G2 : {vstar, q0} ∈ G2 := hvstar_Q_nbrs q0 hq0Q hq0_notT
          obtain ⟨c0, hc0ne, hvstar_notc0, hq0_notc0⟩ := hex_col_vstar q0 hq0Q hq0_not5
          obtain ⟨z, cz, hz_spec, hz_inj⟩ := hpick_partners (S c5 ∩ P2) {q0} Subset.rfl (fun u hu => by
            have := hQ_nbrs u hu; rw [card_singleton]; omega)
          let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
            (if c = c0 then {{vstar, q0}} else ∅) ∪
            (((S c5 ∩ P2).filter fun u => cz u = c).image fun u => {u, z u})
          refine ⟨N0, q0, hq0Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            Or.inr (Or.inr ⟨hq5, ?_, y0, mem_sdiff.mpr ⟨hy0P2, hy0_not5⟩, hqy0_G2, hy0_free_le1⟩)⟩
          · dsimp only [N0]; rw [if_neg hc0ne.symm, empty_union, image_eq_empty, filter_eq_empty_iff]
            intro u hu; exact (hz_spec u hu).2.2.1
          · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h; rw [mem_singleton.mp h]; exact hq0G2; exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h; exact (hz_spec u (mem_filter.mp hu).1).2.1
          · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2
            have hdisj_v : ∀ u ∈ S c5 ∩ P2, Disjoint ({vstar, q0} : Finset (Fin 13)) {u, z u} := fun u hu => by
              obtain ⟨hzQ, hzne⟩ := mem_sdiff.mp (hz_spec u hu).1
              have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp hu).2
              have huv : vstar ≠ u := (mem_erase.mp (mem_inter.mp hu).2).1.symm
              refine disjoint_left.mpr fun x h1 h2 => ?_
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact huv h
              · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ hzQ)
              · exact disjoint_right.mp hPQ_disj hq0Q (h ▸ huP)
              · exact hzne (mem_singleton.mpr h.symm)
            rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
            · split_ifs at h1 h2; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne; exact absurd h1 (notMem_empty _)
            · split_ifs at h1
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp h2; rw [mem_singleton.mp h1]; exact hdisj_v u (mem_filter.mp hu).1
              · exact absurd h1 (notMem_empty _)
            · split_ifs at h2
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; rw [mem_singleton.mp h2]; exact (hdisj_v u (mem_filter.mp hu).1).symm
              · exact absurd h2 (notMem_empty _)
            · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp h1
              obtain ⟨u2, hu2, rfl⟩ := mem_image.mp h2
              have hu12 : u1 ≠ u2 := fun h => hne (by rw [h])
              have hz12 := hz_inj u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 hu12
              have hu1P : u1 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2
              have hu2P : u2 ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu2).1).2
              have hz1Q : z u1 ∈ Q := (mem_sdiff.mp (hz_spec u1 (mem_filter.mp hu1).1).1).1
              have hz2Q : z u2 ∈ Q := (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1
              refine disjoint_left.mpr fun x hx1 hx2 => ?_
              simp only [mem_insert, mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · exact hu12 h
              · exact disjoint_left.mp hPQ_disj hu1P (h ▸ hz2Q)
              · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ hu2P)
              · exact hz12 h
          · intro c1 c2 hne
            refine disjoint_left.mpr fun e h1 h2 => ?_
            dsimp only [N0] at h1 h2
            rcases mem_union.mp h1 with ha | ha <;> rcases mem_union.mp h2 with hb | hb
            · split_ifs at ha with h1c
              · split_ifs at hb with h2c; exact hne (h1c.trans h2c.symm); exact absurd hb (notMem_empty _)
              · exact absurd ha (notMem_empty _)
            · split_ifs at ha
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
                have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp ha ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at hv_in
                rcases hv_in with h | h
                · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
                · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
              · exact absurd ha (notMem_empty _)
            · split_ifs at hb
              · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
                have hv_in : vstar ∈ ({u, z u} : Finset (Fin 13)) := mem_singleton.mp hb ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at hv_in
                rcases hv_in with h | h
                · exact (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1 h.symm
                · exact disjoint_left.mp hPQ_disj hvstarP (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
              · exact absurd hb (notMem_empty _)
            · obtain ⟨u1, hu1, rfl⟩ := mem_image.mp ha
              obtain ⟨u2, hu2, heq⟩ := mem_image.mp hb
              have hu1_in : u1 ∈ ({u2, z u2} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              simp only [mem_insert, mem_singleton] at hu1_in
              rcases hu1_in with rfl | h
              · exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
              · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu1).1).2)
                  (h ▸ (mem_sdiff.mp (hz_spec u2 (mem_filter.mp hu2).1).1).1)
          · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h with hcc
              · rw [mem_singleton.mp h, hcc]
                refine disjoint_left.mpr fun x hx hS' => ?_
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl; exact hvstar_notc0 hS'; exact hq0_notc0 hS'
              · exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
              obtain ⟨hu5, hcz⟩ := mem_filter.mp hu
              rw [← hcz]
              refine disjoint_left.mpr fun x hx hS' => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with hxu | hxz; exact (hz_spec u hu5).2.2.2.1 (hxu ▸ hS'); exact (hz_spec u hu5).2.2.2.2 (hxz ▸ hS')
          · intro c e he; dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h
              · rw [mem_singleton.mp h]
                exact ⟨insert_subset (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
                    (singleton_subset_iff.mpr (mem_union_right _ hq0Q)),
                  ⟨q0, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hq0Q⟩⟩⟩
              · exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
              have hzQ : z u ∈ Q := (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
              exact ⟨insert_subset (mem_union_left _ (mem_union_left _ (mem_filter.mp hu).1))
                  (singleton_subset_iff.mpr (mem_union_right _ hzQ)),
                ⟨z u, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hzQ⟩⟩⟩
          · intro c e he hve; dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h; exact mem_singleton.mp h; exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
              simp only [mem_insert, mem_singleton] at hve
              rcases hve with h | h
              · exact absurd h.symm (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
              · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1))
          · exact ⟨c0, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton_self _)⟩
          · intro u hu; exact ⟨cz u, {u, z u}, mem_union_right _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩, rfl⟩), mem_insert_self _ _⟩
          · intro v hvP
            by_cases hvv : v = vstar
            · rw [if_pos (mem_union_right _ (mem_singleton.mpr hvv))]
              have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {c0} := by
                intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                dsimp only [N0] at he; rcases mem_union.mp he with h | h
                · split_ifs at h with hcc; exact mem_singleton.mpr hcc; exact absurd h (notMem_empty _)
                · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                  simp only [mem_insert, mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · exact absurd hvv (mem_erase.mp (mem_inter.mp (mem_filter.mp hu).1).2).1
                  · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
              exact (card_le_card hsub).trans (by rw [card_singleton])
            · by_cases hvu : v ∈ S c5 ∩ P2
              · rw [if_pos (mem_union_left _ hvu)]
                have hsub : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) ⊆ {cz v} := by
                  intro c hc; obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                  dsimp only [N0] at he; rcases mem_union.mp he with h | h
                  · split_ifs at h
                    · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                      rcases hve with rfl | rfl; exact absurd rfl hvv; exact absurd hvP (disjoint_right.mp hPQ_disj hq0Q)
                    · exact absurd h (notMem_empty _)
                  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                    simp only [mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl
                    · exact mem_singleton.mpr (mem_filter.mp hu).2.symm
                    · exact absurd hvP (disjoint_right.mp hPQ_disj (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1)
                exact (card_le_card hsub).trans (by rw [card_singleton])
              · rw [if_neg (by simp [hvu, hvv])]
                have hemp : (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, v ∈ e) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro c hc
                  obtain ⟨e, he, hve⟩ := (mem_filter.mp hc).2
                  dsimp only [N0] at he; rcases mem_union.mp he with h | h
                  · split_ifs at h
                    · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hve
                      rcases hve with rfl | rfl; exact hvv rfl; exact disjoint_left.mp hPQ_disj hvP hq0Q
                    · exact absurd h (notMem_empty _)
                  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
                    simp only [mem_insert, mem_singleton] at hve
                    rcases hve with rfl | rfl
                    · exact hvu (mem_filter.mp hu).1
                    · exact disjoint_left.mp hPQ_disj hvP (mem_sdiff.mp (hz_spec u (mem_filter.mp hu).1).1).1
                rw [hemp, card_empty]
          · intro c e he hqe; dsimp only [N0] at he; rcases mem_union.mp he with h | h
            · split_ifs at h
              · rw [mem_singleton.mp h, mem_insert, mem_singleton] at hqe
                rcases hqe with h' | h'
                · exact disjoint_left.mp hPQ_disj hvstarP (h' ▸ hqstar_Q)
                · exact disjoint_right.mp hQ34_disj hq0Q4 (h' ▸ hqstar_Q3)
              · exact absurd h (notMem_empty _)
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
              simp only [mem_insert, mem_singleton] at hqe
              rcases hqe with h' | h'
              · exact disjoint_left.mp hPQ_disj (mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu).1).2) (h' ▸ hqstar_Q)
              · have huP : u ∈ P := mem_of_mem_erase (mem_inter.mp (mem_filter.mp hu).1).2
                have huq : u ≠ qstar := fun heq => disjoint_left.mp hPQ_disj huP (heq ▸ hqstar_Q)
                exact ((hG2_iff u qstar huq).mp (h'.symm ▸ (hz_spec u (mem_filter.mp hu).1).2.1)) A5.1 A5.2
                  ⟨hA5eq ▸ (mem_inter.mp (mem_filter.mp hu).1).1, hA5eq ▸ hq5⟩
  obtain ⟨N0, q0, hq0Q, hN0_c5, hN0_G2, hN0_disj, hN0_disjC, hN0_S, hN0_end, hN0_vstar, hvstar_N0, hS5P2_N0, hN0_Pdeg, hqstar_stat⟩ := hex_pre
  -- Step 4: Color C_7 in Fin 7 \ {c5} avoiding N0 via list_color_odd_cycle7!
  let forb (i : Fin 7) : Finset (Fin 7) :=
    ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5) ∪
    (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, cycV i ∈ e)
  have hforb_le2 : ∀ i : Fin 7, (forb i).card ≤ 2 := fun i => by
    have hvP : cycV i ∈ P := (eP (cyc i)).2
    have h1 : (forb i).card ≤ ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card +
        (univ.filter fun c : Fin 7 => ∃ e ∈ N0 c, cycV i ∈ e).card := card_union_le _ _
    have h2 := hN0_Pdeg (cycV i) hvP
    by_cases hvv : cycV i = vstar
    · rw [if_pos (mem_union_right _ (mem_singleton.mpr hvv))] at h2
      have hle1 : ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card ≤ 1 :=
        card_erase_le.trans (by rw [hv_colors_card (cycV i), hvv, hvstar_d3])
      omega
    · by_cases hu : cycV i ∈ S c5 ∩ P2
      · rw [if_pos (mem_union_left _ hu)] at h2
        have h5in : c5 ∈ univ.filter fun c : Fin 7 => cycV i ∈ S c :=
          mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hu).1⟩
        have her : ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card = 1 := by
          rw [card_erase_of_mem h5in, hv_colors_card (cycV i), hdP2 (cycV i) (mem_inter.mp hu).2]
        omega
      · rw [if_neg (by simp [hu, hvv])] at h2
        have hle2 : ((univ.filter fun c : Fin 7 => cycV i ∈ S c).erase c5).card ≤ 2 :=
          card_erase_le.trans (by rw [hv_colors_card (cycV i)]; exact (mem_filter.mp hvP).2)
        omega
  have hforb_not5 : ∀ i : Fin 7, c5 ∉ forb i := fun i hc => by
    rcases mem_union.mp hc with h1 | h2
    · exact (mem_erase.mp h1).1 rfl
    · obtain ⟨e, he, _⟩ := (mem_filter.mp h2).2
      rw [hN0_c5] at he; exact notMem_empty _ he
  obtain ⟨col, hcol_mem, hcol_adj⟩ := list_color_odd_cycle7 c5 forb hforb_le2 hforb_not5
  let cycEdges (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (univ.filter fun i : Fin 7 => col i = c).image cycE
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
  -- Step 4b: Upgrade N0 to N1 (adding {qstar, y0} in a free color cy when in Subcase 3b!)
  have hex_N1 : ∃ N1 : Fin 7 → Finset (Finset (Fin 13)),
      N1 c5 = ∅ ∧
      (∀ c, N1 c ⊆ G2) ∧
      (∀ c, ∀ e1 ∈ N1 c, ∀ e2 ∈ N1 c, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ c1 c2, c1 ≠ c2 → Disjoint (N1 c1) (N1 c2)) ∧
      (∀ c, ∀ e ∈ N1 c, Disjoint e (S c)) ∧
      (∀ c, ∀ e ∈ N1 c, ∀ f ∈ cycEdges c, Disjoint e f) ∧
      (∀ c, ∀ e ∈ N1 c, (e ∩ Q).Nonempty) ∧
      (∀ c, ∀ e ∈ N1 c, vstar ∈ e → e = {vstar, q0}) ∧
      (∃ c : Fin 7, {vstar, q0} ∈ N1 c) ∧
      (∀ u ∈ S c5 ∩ P2, ∃ c : Fin 7, ∃ e ∈ N1 c, u ∈ e) ∧
      (qstar ∈ S c5 → ∃ c : Fin 7, ∃ e ∈ N1 c, qstar ∈ e) := by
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
    rcases hqstar_stat with hqnot5 | hqcov | ⟨hq5', hN0_notq, y0, hy0_mem, hqy0G2, hy0_le1⟩
    · exact ⟨N0, hN0_c5, hN0_G2, hN0_disj, hN0_disjC, hN0_S, hN0_disj_cyc, fun c e he => (hN0_end c e he).2,
        hN0_vstar, hvstar_N0, hS5P2_N0, fun h => absurd h hqnot5⟩
    · exact ⟨N0, hN0_c5, hN0_G2, hN0_disj, hN0_disjC, hN0_S, hN0_disj_cyc, fun c e he => (hN0_end c e he).2,
        hN0_vstar, hvstar_N0, hS5P2_N0, fun _ => hqcov⟩
    · -- Subcase 3b: pick cy ∈ Free(qstar) avoiding y0's ≤ 1 triple-color and 2 C_7-colors!
      obtain ⟨hy0P2, hy0_not5⟩ := mem_sdiff.mp hy0_mem
      have hy0P : y0 ∈ P := mem_of_mem_erase hy0P2
      have hy0_ne_vstar : y0 ≠ vstar := (mem_erase.mp hy0P2).1
      let jy := cyc.symm (eP.symm ⟨y0, hy0P⟩)
      have hjyv : cycV jy = y0 := by dsimp [cycV, jy]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let jyprev : Fin 7 := ⟨(jy.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
      have hjyprev_nxt : cycNxt jyprev = jy := Fin.ext (by dsimp [cycNxt, jyprev]; omega)
      let FreeQ := univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c
      have hFreeQ_ge4 : 4 ≤ FreeQ.card := by
        have hsd := card_sdiff_add_card_inter (univ : Finset (Fin 7)) (univ.filter fun c : Fin 7 => qstar ∈ S c)
        have hsub : univ \ (univ.filter fun c : Fin 7 => qstar ∈ S c) ⊆ FreeQ := by
          intro c hc; have hnot := (mem_sdiff.mp hc).2
          rw [mem_filter] at hnot; push Not at hnot
          have hqnot : qstar ∉ S c := hnot (mem_univ _)
          exact mem_filter.mpr ⟨mem_univ _, fun h => hqnot (h ▸ hq5'), hqnot⟩
        rw [univ_inter, card_univ, Fintype.card_fin, hv_colors_card qstar, hqstar_d3] at hsd
        have := card_le_card hsub; omega
      let Bad := (univ.filter fun c : Fin 7 => c ≠ c5 ∧ qstar ∉ S c ∧ y0 ∈ S c) ∪ {col jy, col jyprev}
      have hBad_le3 : Bad.card ≤ 3 :=
        (card_union_le _ _).trans (Nat.add_le_add hy0_le1 card_le_two)
      have hpos : 0 < (FreeQ \ Bad).card := by
        have hsd := card_sdiff_add_card_inter FreeQ Bad
        have hin : (FreeQ ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
        omega
      obtain ⟨cy, hcy⟩ := card_pos.mp hpos
      obtain ⟨hcyF, hcyNotB⟩ := mem_sdiff.mp hcy
      obtain ⟨_, hcy_ne5, hqstar_notcy⟩ := mem_filter.mp hcyF
      rw [mem_union, mem_insert, mem_singleton] at hcyNotB; push Not at hcyNotB
      have hy0_notcy : y0 ∉ S cy := fun h => hcyNotB.1 (mem_filter.mpr ⟨mem_univ _, hcy_ne5, hqstar_notcy, h⟩)
      have hcy_ne_jy : cy ≠ col jy := hcyNotB.2.1
      have hcy_ne_jyp : cy ≠ col jyprev := hcyNotB.2.2
      have hN0_noty0 : ∀ c, ∀ e ∈ N0 c, y0 ∉ e := fun c e he hy => by
        have hsub := (hN0_end c e he).1 hy
        simp only [mem_union, mem_inter, mem_singleton] at hsub
        rcases hsub with (⟨h5, _⟩ | hvs) | hQ
        · exact hy0_not5 h5
        · exact hy0_ne_vstar hvs
        · exact disjoint_left.mp hPQ_disj hy0P hQ
      let N1 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
        if c = cy then insert {qstar, y0} (N0 c) else N0 c
      have hN0_sub_N1 : ∀ c, N0 c ⊆ N1 c := fun c => by
        dsimp only [N1]; split_ifs; exact subset_insert _ _; exact Subset.rfl
      refine ⟨N1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [N1]; rw [if_neg hcy_ne5.symm, hN0_c5]
      · intro c e he; dsimp only [N1] at he; split_ifs at he
        · rcases mem_insert.mp he with rfl | h'; exact hqy0G2; exact hN0_G2 c h'
        · exact hN0_G2 c he
      · intro c e1 he1 e2 he2 hne; dsimp only [N1] at he1 he2; split_ifs at he1 he2
        · have hdisj_qy : ∀ e ∈ N0 c, Disjoint ({qstar, y0} : Finset (Fin 13)) e := fun e he => by
            refine disjoint_left.mpr fun x hx1 hx2 => ?_
            simp only [mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl; exact hN0_notq c e he hx2; exact hN0_noty0 c e he hx2
          rcases mem_insert.mp he1 with rfl | h1 <;> rcases mem_insert.mp he2 with rfl | h2
          · exact absurd rfl hne
          · exact hdisj_qy e2 h2
          · exact (hdisj_qy e1 h1).symm
          · exact hN0_disj c e1 h1 e2 h2 hne
        · exact hN0_disj c e1 he1 e2 he2 hne
      · intro c1 c2 hne
        refine disjoint_left.mpr fun e h1 h2 => ?_
        dsimp only [N1] at h1 h2
        split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
        · exact hne (hc1.trans hc2.symm)
        · rcases mem_insert.mp h1 with rfl | h1'
          · exact hN0_notq c2 _ h2 (mem_insert_self _ _)
          · exact disjoint_left.mp (hN0_disjC c1 c2 hne) h1' h2
        · rcases mem_insert.mp h2 with rfl | h2'
          · exact hN0_notq c1 _ h1 (mem_insert_self _ _)
          · exact disjoint_left.mp (hN0_disjC c1 c2 hne) h1 h2'
        · exact disjoint_left.mp (hN0_disjC c1 c2 hne) h1 h2
      · intro c e he; dsimp only [N1] at he; split_ifs at he with hcc
        · rcases mem_insert.mp he with rfl | h'
          · rw [hcc]; refine disjoint_left.mpr fun x hx hS' => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hqstar_notcy hS'; exact hy0_notcy hS'
          · exact hN0_S c e h'
        · exact hN0_S c e he
      · intro c e he f hf; dsimp only [N1] at he; split_ifs at he with hcc
        · rcases mem_insert.mp he with rfl | h'
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
            have hcol_eq : col i = cy := (mem_filter.mp hi).2.trans hcc
            have hinj : ∀ a b : Fin 7, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
            refine disjoint_left.mpr fun x hx1 hx2 => ?_
            simp only [mem_insert, mem_singleton, cycE] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · exact disjoint_right.mp hPQ_disj hqstar_Q (h ▸ (eP (cyc i)).2)
            · exact disjoint_right.mp hPQ_disj hqstar_Q (h ▸ (eP (cyc (cycNxt i))).2)
            · have hi_eq : i = jy := hinj i jy (h.symm.trans hjyv.symm)
              exact hcy_ne_jy (hcol_eq.symm.trans (congrArg col hi_eq))
            · have hn_eq : cycNxt i = cycNxt jyprev := hinj _ _ (h.symm.trans (hjyprev_nxt ▸ hjyv).symm)
              have hi_eq : i = jyprev := Fin.ext (by have := congrArg Fin.val hn_eq; dsimp [cycNxt] at this; omega)
              exact hcy_ne_jyp (hcol_eq.symm.trans (congrArg col hi_eq))
          · exact hN0_disj_cyc c e h' f hf
        · exact hN0_disj_cyc c e he f hf
      · intro c e he; dsimp only [N1] at he; split_ifs at he
        · rcases mem_insert.mp he with rfl | h'
          · exact ⟨qstar, mem_inter.mpr ⟨mem_insert_self _ _, hqstar_Q⟩⟩
          · exact (hN0_end c e h').2
        · exact (hN0_end c e he).2
      · intro c e he hve; dsimp only [N1] at he; split_ifs at he
        · rcases mem_insert.mp he with rfl | h'
          · simp only [mem_insert, mem_singleton] at hve
            rcases hve with h | h
            · exact absurd hvstarP (disjoint_right.mp hPQ_disj (h ▸ hqstar_Q))
            · exact absurd h.symm hy0_ne_vstar
          · exact hN0_vstar c e h' hve
        · exact hN0_vstar c e he hve
      · obtain ⟨c, hc⟩ := hvstar_N0; exact ⟨c, hN0_sub_N1 c hc⟩
      · intro u hu; obtain ⟨c, e, he, hue⟩ := hS5P2_N0 u hu; exact ⟨c, e, hN0_sub_N1 c he, hue⟩
      · intro _; exact ⟨cy, {qstar, y0}, by dsimp only [N1]; rw [if_pos rfl]; exact mem_insert_self _ _, mem_insert_self _ _⟩
  obtain ⟨N1, hN1_c5, hN1_G2, hN1_disj, hN1_disjC, hN1_S, hN1_disj_cyc, hN1_Q, hN1_vstar, hvstar_N1, hS5P2_N1, hqstar_N1⟩ := hex_N1
  -- Step 5: Pick w5 ∈ (univ \ Tstar_set) \ (S c5 ∪ {cycV (cycNxt jv), cycV jvprev, q0}) for {vstar, w5} ∈ M5!
  let jv := cyc.symm (eP.symm ⟨vstar, hvstarP⟩)
  have hjvv : cycV jv = vstar := by dsimp [cycV, jv]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let jvprev : Fin 7 := ⟨(jv.1 + 6) % 7, Nat.mod_lt _ (by decide)⟩
  have hjvprev_nxt : cycNxt jvprev = jv := Fin.ext (by dsimp [cycNxt, jvprev]; omega)
  let Fw5 : Finset (Fin 13) := S c5 ∪ {cycV (cycNxt jv), cycV jvprev, q0}
  have hw5_pos : 0 < ((univ \ Tstar_set) \ Fw5).card := by
    have h1 := card_sdiff_add_card_inter (univ : Finset (Fin 13)) Tstar_set
    rw [univ_inter, card_univ, Fintype.card_fin, h3_L3 Tstar_set hTstar_L3] at h1
    have hF_le6 : Fw5.card ≤ 6 := by
      dsimp only [Fw5]
      have hu := card_union_le (S c5) {cycV (cycNxt jv), cycV jvprev, q0}
      have h3 : ({cycV (cycNxt jv), cycV jvprev, q0} : Finset (Fin 13)).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
      omega
    have h2 := card_sdiff_add_card_inter (univ \ Tstar_set) Fw5
    have hin : ((univ \ Tstar_set) ∩ Fw5).card ≤ Fw5.card := card_le_card inter_subset_right
    omega
  obtain ⟨w5, hw5⟩ := card_pos.mp hw5_pos
  obtain ⟨hw5_notT', hw5_notF⟩ := mem_sdiff.mp hw5
  have hw5_notT : w5 ∉ Tstar_set := (mem_sdiff.mp hw5_notT').2
  have hw5_ne_vstar : w5 ≠ vstar := fun h => hw5_notT (h ▸ hvstar_Tstar)
  have hvw5_G2 : {vstar, w5} ∈ G2 := by
    refine (hG2_iff vstar w5 hw5_ne_vstar.symm).mpr fun t htL3 ⟨hvt, hwt⟩ => ?_
    have htin : t ∈ ({Tstar_set} : Finset (Finset (Fin 13))) := hTstar_eq ▸ mem_filter.mpr ⟨htL3, hvt⟩
    exact hw5_notT (mem_singleton.mp htin ▸ hwt)
  have hw5_not5 : w5 ∉ S c5 := fun h => hw5_notF (mem_union_left _ h)
  have hw5_ne_nxt : w5 ≠ cycV (cycNxt jv) := fun h => hw5_notF (mem_union_right _ (mem_insert.mpr (Or.inl h)))
  have hw5_ne_prev : w5 ≠ cycV jvprev := fun h => hw5_notF (mem_union_right _ (mem_insert_of_mem (mem_insert.mpr (Or.inl h))))
  have hw5_ne_q0 : w5 ≠ q0 := fun h => hw5_notF (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr h))))
  have hvw5_notC7 : ∀ i : Fin 7, ({vstar, w5} : Finset (Fin 13)) ≠ cycE i := fun i heq => by
    have hinj : ∀ a b : Fin 7, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
    have hv_in : vstar ∈ cycE i := heq ▸ mem_insert_self _ _
    have hw_in : w5 ∈ cycE i := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cycE, mem_insert, mem_singleton] at hv_in hw_in
    rcases hv_in with h1 | h1
    · have hi : i = jv := hinj i jv (h1.symm.trans hjvv.symm)
      rw [hi] at hw_in
      rcases hw_in with h2 | h2
      · exact hw5_ne_vstar (h2.trans hjvv)
      · exact hw5_ne_nxt h2
    · have hn : cycNxt i = cycNxt jvprev := hinj _ _ (h1.symm.trans (hjvprev_nxt ▸ hjvv).symm)
      have hi : i = jvprev := Fin.ext (by have := congrArg Fin.val hn; dsimp [cycNxt] at this; omega)
      rw [hi, hjvprev_nxt, hjvv] at hw_in
      rcases hw_in with h2 | h2
      · exact hw5_ne_prev h2
      · exact hw5_ne_vstar h2
  have hvw5_notN1 : ∀ c : Fin 7, ({vstar, w5} : Finset (Fin 13)) ∉ N1 c := fun c hc => by
    have heq := hN1_vstar c _ hc (mem_insert_self _ _)
    have hwin : w5 ∈ ({vstar, q0} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hwin
    rcases hwin with h | h; exact hw5_ne_vstar h; exact hw5_ne_q0 h
  -- Step 6: Maximal matching M5_rest in color c5 on V5 = (P2 ∪ Q3) \ (S c5 ∪ {w5}), plus {vstar, w5}!
  let V5 : Finset (Fin 13) := (P2 ∪ Q3) \ (S c5 ∪ {w5})
  let G5 : Finset (Finset (Fin 13)) :=
    (G2 \ (univ.image cycE ∪ univ.biUnion N1)).filter fun e => e ⊆ V5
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
        · have h2e' : ∀ e ∈ K, (id e).card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hK.1 he)).1).1).2
          rw [sum_congr rfl h2e', sum_const, smul_eq_mul, mul_comm]
        · exact hK.2
      have h13 : (K.biUnion id).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega
    rw [hM5r_card]
    exact Nat.le_findGreatest (P := fun k => ∃ K : Finset (Finset (Fin 13)), isMatch K ∧ K.card = k) hle10 ⟨K, hK, rfl⟩
  have hM5r_disj_vw : ∀ e ∈ M5_rest, Disjoint ({vstar, w5} : Finset (Fin 13)) e := fun e he => by
    have heV5 : e ⊆ V5 := (mem_filter.mp (hM5r_sub he)).2
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨hxU, hxnot⟩ := mem_sdiff.mp (heV5 hx2)
    simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · rcases mem_union.mp hxU with hP2 | hQ3
      · exact (mem_erase.mp hP2).1 rfl
      · exact disjoint_left.mp hPQ_disj hvstarP (hQ34_union ▸ mem_union_left _ hQ3)
    · exact hxnot (mem_union_right _ (mem_singleton_self _))
  let M5 : Finset (Finset (Fin 13)) := insert {vstar, w5} M5_rest
  have hM5_sub_G2 : M5 ⊆ G2 := insert_subset hvw5_G2 fun e he => (mem_sdiff.mp (mem_filter.mp (hM5r_sub he)).1).1
  have hM5_disj : ∀ e1 ∈ M5, ∀ e2 ∈ M5, e1 ≠ e2 → Disjoint e1 e2 := by
    intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hM5r_disj_vw e2 h2'
    · exact (hM5r_disj_vw e1 h1').symm
    · exact hM5r_disj e1 h1' e2 h2' hne
  have hM5_S : ∀ e ∈ M5, Disjoint e (S c5) := fun e he => by
    rcases mem_insert.mp he with rfl | he'
    · refine disjoint_left.mpr fun x hx hS' => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl; exact hvstar_not5 hS'; exact hw5_not5 hS'
    · refine disjoint_left.mpr fun x hxe hx5 =>
        (mem_sdiff.mp ((mem_filter.mp (hM5r_sub he')).2 hxe)).2 (mem_union_left _ hx5)
  have hM5_notC7 : ∀ e ∈ M5, ∀ i : Fin 7, e ≠ cycE i := fun e he i heq => by
    rcases mem_insert.mp he with rfl | he'
    · exact hvw5_notC7 i heq
    · exact (mem_sdiff.mp (mem_filter.mp (hM5r_sub he')).1).2
        (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, heq.symm⟩))
  have hM5_notN1 : ∀ e ∈ M5, ∀ c : Fin 7, e ∉ N1 c := fun e he c hc => by
    rcases mem_insert.mp he with rfl | he'
    · exact hvw5_notN1 c hc
    · exact (mem_sdiff.mp (mem_filter.mp (hM5r_sub he')).1).2
        (mem_union_right _ (mem_biUnion.mpr ⟨c, mem_univ _, hc⟩))
  -- Step 7: Assemble N and close hno!
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if c = c5 then M5 else N1 c ∪ cycEdges c
  refine hno ⟨7, c3, N, hc3, ?_, ?_, ?_, ?_⟩
  · -- Pairwise disjoint within N c
    intro c e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
    · exact hM5_disj e1 h1 e2 h2 hne
    · rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
      · exact hN1_disj c e1 h1' e2 h2' hne
      · exact hN1_disj_cyc c e1 h1' e2 h2'
      · exact (hN1_disj_cyc c e2 h2' e1 h1').symm
      · exact hcycEdges_disj c e1 h1' e2 h2' hne
  · -- Disjoint A.1 e for e ∈ N (c3 A)
    intro A e he
    have hdisjS : Disjoint e (S (c3 A)) := by
      dsimp only [N] at he; split_ifs at he with hc5
      · rw [hc5]; exact hM5_S e he
      · rcases mem_union.mp he with h1 | h2
        · exact hN1_S (c3 A) e h1
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
          have hc : col i = c3 A := (mem_filter.mp hi).2
          have hnotf := (mem_sdiff.mp (hcol_mem i)).2
          rw [hc] at hnotf
          refine disjoint_left.mpr fun x hxe hxS => ?_
          simp only [cycE, mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact hnotf (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
          · exact hnotf (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩)))
    exact (hdisjS.symm).mono_left fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
  · -- Degree ≤ 13 for every v : Fin 13
    intro v
    have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
      fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
    by_cases hvP : v ∈ P
    · by_cases hvv : v = vstar
      · -- vstar gets 4 edges in univ.biUnion N: {vstar, q0}, {vstar, w5}, cycE jv, cycE jvprev!
        subst v
        obtain ⟨c0, hc0⟩ := hvstar_N1
        have hc0_ne5 : c0 ≠ c5 := fun h => by rw [h, hN1_c5] at hc0; exact notMem_empty _ hc0
        have he1_in : cycE jv ∈ univ.biUnion N := mem_biUnion.mpr ⟨col jv, mem_univ _, by
          dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem jv)).1).1]
          exact mem_union_right _ (mem_image.mpr ⟨jv, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
        have he2_in : cycE jvprev ∈ univ.biUnion N := mem_biUnion.mpr ⟨col jvprev, mem_univ _, by
          dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem jvprev)).1).1]
          exact mem_union_right _ (mem_image.mpr ⟨jvprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩
        have he3_in : ({vstar, q0} : Finset (Fin 13)) ∈ univ.biUnion N := mem_biUnion.mpr ⟨c0, mem_univ _, by
          dsimp only [N]; rw [if_neg hc0_ne5]; exact mem_union_left _ hc0⟩
        have he4_in : ({vstar, w5} : Finset (Fin 13)) ∈ univ.biUnion N := mem_biUnion.mpr ⟨c5, mem_univ _, by
          dsimp only [N]; rw [if_pos rfl]; exact mem_insert_self _ _⟩
        have h12 : cycE jv ≠ cycE jvprev := fun h => by
          have := congrArg Fin.val (hcycE_inj h); dsimp [jvprev] at this; omega
        have h3_ne_cyc : ∀ i : Fin 7, ({vstar, q0} : Finset (Fin 13)) ≠ cycE i := fun i heq => by
          have hsub : cycE i ⊆ P := insert_subset (eP (cyc i)).2 (singleton_subset_iff.mpr (eP (cyc (cycNxt i))).2)
          exact disjoint_left.mp hPQ_disj (hsub (heq ▸ mem_insert_of_mem (mem_singleton_self _))) hq0Q
        have h4_ne_3 : ({vstar, w5} : Finset (Fin 13)) ≠ {vstar, q0} := fun heq => by
          have hw : w5 ∈ ({vstar, q0} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h; exact hw5_ne_vstar h; exact hw5_ne_q0 h
        have h4sub : ({({vstar, w5} : Finset (Fin 13)), {vstar, q0}, cycE jv, cycE jvprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => vstar ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hvw5_G2, mem_insert_self _ _⟩, he4_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN1_G2 c0 hc0, mem_insert_self _ _⟩, he3_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jv, hjvv ▸ mem_insert_self _ _⟩, he1_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jvprev, by dsimp only [cycE]; rw [hjvprev_nxt, hjvv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
        have h4card : ({({vstar, w5} : Finset (Fin 13)), {vstar, q0}, cycE jv, cycE jvprev} : Finset (Finset (Fin 13))).card = 4 := by
          rw [card_insert_of_notMem (by simp [h4_ne_3, hvw5_notC7 jv, hvw5_notC7 jvprev]),
              card_insert_of_notMem (by simp [h3_ne_cyc jv, h3_ne_cyc jvprev]),
              card_pair h12]
        have h4le : 4 ≤ ((G2.filter fun e => vstar ∈ e) ∩ univ.biUnion N).card := h4card ▸ card_le_card h4sub
        have hsdiff : ((G2.filter fun e => vstar ∈ e) \ univ.biUnion N).card ≤ 6 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => vstar ∈ e) (univ.biUnion N)
          rw [hG2_deg vstar, hvstar_d3] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      · -- v ∈ P2 gets ≥ 2 edges from C_7!
        have hvP2 : v ∈ P2 := mem_erase.mpr ⟨hvv, hvP⟩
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
          rw [hG2_deg v, hdP2 v hvP2] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
    · have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hvP
      have hd3ge : 3 ≤ d3 v := (mem_filter.mp hvQ).2
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 6 :=
        (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v]; omega)
      omega
  · -- No 2-core in B: B \ {vstar} ⊆ V5 and is independent in G2 \ univ.biUnion N!
    intro B hB_sub hB_ne
    have hB_out_loc : ∀ v ∈ B, v ≠ vstar → v ∈ V5 ∧ ¬ ∃ e ∈ M5_rest, v ∈ e := by
      intro v hvB hvv
      have hv_eq13 : 7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13 :=
        (mem_filter.mp (hB_sub hvB)).2
      have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
        fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
      have hvU0 : v ∈ P2 ∪ Q3 := by
        by_contra hnotU
        have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left
          (fun h => hnotU (mem_union_left _ (mem_erase.mpr ⟨hvv, h⟩)))
        have hvQ4 : v ∈ Q4 := (mem_union.mp (hQ34_union.symm ▸ hvQ)).resolve_left
          (fun h => hnotU (mem_union_right _ h))
        have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
          (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, (mem_filter.mp hvQ4).2])
        omega
      have hv_not_N1 : ¬ ∃ c : Fin 7, ∃ e ∈ N1 c, v ∈ e := by
        rintro ⟨c0, e3, he3N1, hve3⟩
        have hc0_ne5 : c0 ≠ c5 := fun h => by rw [h, hN1_c5] at he3N1; exact notMem_empty _ he3N1
        have he3_in : e3 ∈ univ.biUnion N := mem_biUnion.mpr ⟨c0, mem_univ _, by
          dsimp only [N]; rw [if_neg hc0_ne5]; exact mem_union_left _ he3N1⟩
        rcases mem_union.mp hvU0 with hvP2 | hvQ3
        · have hvP : v ∈ P := mem_of_mem_erase hvP2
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
          have he12_ne : cycE j ≠ cycE jprev := fun h => by
            have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
          have hne_cyc : ∀ i : Fin 7, e3 ≠ cycE i := fun i heq => by
            obtain ⟨z, hz⟩ := hN1_Q c0 e3 he3N1
            have hsub_P : cycE i ⊆ P := insert_subset (eP (cyc i)).2 (singleton_subset_iff.mpr (eP (cyc (cycNxt i))).2)
            exact disjoint_left.mp hPQ_disj (hsub_P (heq ▸ (mem_inter.mp hz).1)) (mem_inter.mp hz).2
          have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
              (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
            intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hN1_G2 c0 he3N1, hve3⟩, he3_in⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, he1_in⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
          have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem (by simp [hne_cyc j, hne_cyc jprev]), card_pair he12_ne]
          have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, hdP2 v hvP2] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
        · have h1le : 1 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card :=
            card_pos.mpr ⟨e3, mem_inter.mpr ⟨mem_filter.mpr ⟨hN1_G2 c0 he3N1, hve3⟩, he3_in⟩⟩
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, (mem_filter.mp hvQ3).2] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      have hv_not_M5 : ¬ ∃ e ∈ M5, v ∈ e := by
        rintro ⟨e3, he3M5, hve3⟩
        have he3_in : e3 ∈ univ.biUnion N := mem_biUnion.mpr ⟨c5, mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact he3M5⟩
        rcases mem_union.mp hvU0 with hvP2 | hvQ3
        · have hvP : v ∈ P := mem_of_mem_erase hvP2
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
            rw [hG2_deg v, hdP2 v hvP2] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
        · have h1le : 1 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card :=
            card_pos.mpr ⟨e3, mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩, he3_in⟩⟩
          have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
            have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
            rw [hG2_deg v, (mem_filter.mp hvQ3).2] at h; omega
          have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff; omega
      have hv_not5 : v ∉ S c5 := fun hv5 => by
        rcases mem_union.mp hvU0 with hvP2 | hvQ3
        · exact hv_not_N1 (hS5P2_N1 v (mem_inter.mpr ⟨hv5, hvP2⟩))
        · have hveq : v = qstar := mem_singleton.mp (hQ3_eq ▸ hvQ3)
          exact hv_not_N1 (hveq ▸ hqstar_N1 (hveq ▸ hv5))
      have hv_new5 : v ≠ w5 := fun h => hv_not_M5 ⟨{vstar, w5}, mem_insert_self _ _, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      refine ⟨mem_sdiff.mpr ⟨hvU0, fun h => ?_⟩, fun ⟨e, he, hve⟩ => hv_not_M5 ⟨e, mem_insert_of_mem he, hve⟩⟩
      rcases mem_union.mp h with h5 | hw
      · exact hv_not5 h5
      · exact hv_new5 (mem_singleton.mp hw)
    by_cases hB_out : (B.erase vstar).Nonempty
    · obtain ⟨x, hx⟩ := hB_out
      obtain ⟨hxv, hxB⟩ := mem_erase.mp hx
      refine ⟨x, hxB, ?_⟩
      have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B ∩ {vstar}).card := by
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
          have he_notC7 : e ∉ univ.image cycE := fun him => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp him
            exact he_notN (mem_biUnion.mpr ⟨col i, mem_univ _, by
              dsimp only [N]; rw [if_neg (mem_erase.mp (mem_sdiff.mp (hcol_mem i)).1).1]
              exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)⟩)
          have he_notN1 : e ∉ univ.biUnion N1 := fun him => by
            obtain ⟨c, _, hc⟩ := mem_biUnion.mp him
            have hc_ne5 : c ≠ c5 := fun h => by rw [h, hN1_c5] at hc; exact notMem_empty _ hc
            exact he_notN (mem_biUnion.mpr ⟨c, mem_univ _, by
              dsimp only [N]; rw [if_neg hc_ne5]; exact mem_union_left _ hc⟩)
          have he_eq : e = {x, hne.choose} := (eq_of_subset_of_card_le
            (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [card_pair hyx.symm, he2])).symm
          have heV5 : e ⊆ V5 := by
            rw [he_eq]
            exact insert_subset (hB_out_loc x hxB hxv).1 (singleton_subset_iff.mpr (hB_out_loc hne.choose hyB hyv).1)
          have heG5 : e ∈ G5 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨heG2, fun h => by
            rcases mem_union.mp h with h1 | h2; exact he_notC7 h1; exact he_notN1 h2⟩, heV5⟩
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
      exact hsub.trans ((card_le_card inter_subset_right).trans (by rw [card_singleton]))
    · have hB_sub_v : B ⊆ {vstar} := fun x hx =>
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

end E19H1R1H3H3

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  exact E19H1R1H3H3.h3_solution
