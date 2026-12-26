import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1`

Pure graph-theoretic closure of `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 8` (`(0,0,8)`, `|Q| = 5`, `n_3 = 0`):
1. Orient the two size-3 colors so `w_5 ≤ w_6`, where `w_c = |S_c ∩ P|`.
2. Take a maximum `P`-covering matching `M_5` in `G_2[V \ S_5]`: by Ore augmentation (`deg ≥ 5` on 10 vertices),
   `M_5` misses at most one vertex of `P \ S_5`.
3. Add `0`, `1`, or `2` `P-Q` edges `N_0(6)` in Color `6` touching `S_5 \ S_6`, so `M_5 ∪ N_0(6)` covers `≥ 6` vertices of `P`.
4. By Bondy-Chvátal on `Fin 8`, `G_2[P] \ M_5` has a Hamiltonian cycle `C_8`.
5. Since `C_8` is an even cycle and every edge has `≥ 2` available colors in `{0..4, 6}` avoiding `N_0(6)`,
   `C_8` is 2-list-edge-colored into `{0..4, 6}` disjoint from `M_5` and `N_0(6)`.
6. In the combined matching family `N`, every `v ∈ P` has `deg_N(v) ≥ 2`, at least `6` have `deg_N(v) ≥ 3`,
   and every `q ∈ Q` has `d_3(q) = 4`, so `|B| ≤ 2` has no 2-core, contradicting `hMcore`.
-/

namespace E19H1R1H3H1

open Finset
open scoped Classical

private lemma chvatal_ham_cycle_fin8 (adj : Fin 8 → Fin 8 → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (hmin2 : ∀ v : Fin 8, 2 ≤ (univ.filter fun u => adj v u).card)
    (hcnt2 : (univ.filter fun v : Fin 8 => (univ.filter fun u => adj v u).card ≤ 2).card ≤ 1)
    (hcnt3 : 3 ≤ (univ.filter fun v : Fin 8 => (univ.filter fun u => adj v u).card ≤ 3).card →
      (univ.filter fun v : Fin 8 => (univ.filter fun u => adj v u).card ≤ 4).card ≤ 4) :
    ∃ cyc : Fin 8 ≃ Fin 8, ∀ i : Fin 8, adj (cyc i) (cyc ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by
  -- Strong induction on the number of missing undirected pairs (or equivalently non-edges).
  let nonEdges (g : Fin 8 → Fin 8 → Prop) : ℕ :=
    (univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2).card
  suffices h : ∀ m : ℕ, ∀ (g : Fin 8 → Fin 8 → Prop),
      nonEdges g = m →
      (∀ u v, g u v → g v u) → (∀ v, ¬ g v v) →
      (∀ v : Fin 8, 2 ≤ (univ.filter fun u => g v u).card) →
      (univ.filter fun v : Fin 8 => (univ.filter fun u => g v u).card ≤ 2).card ≤ 1 →
      (3 ≤ (univ.filter fun v : Fin 8 => (univ.filter fun u => g v u).card ≤ 3).card →
        (univ.filter fun v : Fin 8 => (univ.filter fun u => g v u).card ≤ 4).card ≤ 4) →
      ∃ cyc : Fin 8 ≃ Fin 8, ∀ i : Fin 8, g (cyc i) (cyc ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩) by
    exact h (nonEdges adj) adj rfl hsym hirr hmin2 hcnt2 hcnt3
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g hm hgsym hgirr hgmin2 hgcnt2 hgcnt3
    let NE := univ.filter fun p : Fin 8 × Fin 8 => p.1 ≠ p.2 ∧ ¬ g p.1 p.2
    by_cases hNE : NE.Nonempty
    · -- Pick a non-edge (u, v) maximizing deg(u) + deg(v)
      let deg := fun v : Fin 8 => (univ.filter fun u => g v u).card
      obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := exists_max_image NE (fun p => deg p.1 + deg p.2) hNE
      have huv_ne : u ≠ v := (mem_filter.mp huv_mem).2.1
      have huv_notg : ¬ g u v := (mem_filter.mp huv_mem).2.2
      -- Add edge {u, v} to g
      let g' : Fin 8 → Fin 8 → Prop := fun a b => g a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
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
      have hg'_cnt2 : (univ.filter fun a : Fin 8 => (univ.filter fun b => g' a b).card ≤ 2).card ≤ 1 :=
        (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (hg'_deg_ge a).trans (mem_filter.mp ha).2⟩).trans hgcnt2
      have hg'_cnt3 : 3 ≤ (univ.filter fun a : Fin 8 => (univ.filter fun b => g' a b).card ≤ 3).card →
          (univ.filter fun a : Fin 8 => (univ.filter fun b => g' a b).card ≤ 4).card ≤ 4 := by
        intro h3
        have h3g : 3 ≤ (univ.filter fun a : Fin 8 => deg a ≤ 3).card :=
          h3.trans (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (hg'_deg_ge a).trans (mem_filter.mp ha).2⟩)
        exact (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, (hg'_deg_ge a).trans (mem_filter.mp ha).2⟩).trans (hgcnt3 h3g)
      obtain ⟨cyc', hcyc'⟩ := ih (nonEdges g') hg'_lt g' rfl hg'_sym hg'_irr
        (by convert hg'_min2) (by convert hg'_cnt2) (by convert hg'_cnt3)
      by_cases hall : ∀ i : Fin 8, g (cyc' i) (cyc' ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩)
      · exact ⟨cyc', hall⟩
      · -- Some edge of cyc' is {u, v}; rotate cyc' to get a Hamiltonian path p from u to v in g
        push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hstep := hcyc' i0
        have hi0_uv : (cyc' i0 = u ∧ cyc' ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ = v) ∨
            (cyc' i0 = v ∧ cyc' ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ = u) :=
          hstep.resolve_left hi0
        -- Build Hamiltonian path p : Fin 8 ≃ Fin 8 with g (p j) (p (j+1)) for j < 7 and {p 0, p 7} = {u, v}
        let rot : Fin 8 ≃ Fin 8 :=
          { toFun := fun j => cyc' ⟨(i0.1 + 1 + j.1) % 8, Nat.mod_lt _ (by decide)⟩
            invFun := fun x => ⟨((cyc'.symm x).1 + 7 - i0.1) % 8, Nat.mod_lt _ (by decide)⟩
            left_inv := fun j => by ext; dsimp; rw [Equiv.symm_apply_apply]; dsimp; omega
            right_inv := fun x => by
              dsimp; have h := Equiv.apply_symm_apply cyc' x
              have hidx : (i0.1 + 1 + ((cyc'.symm x).1 + 7 - i0.1) % 8) % 8 = (cyc'.symm x).1 := by omega
              rw [show (⟨(i0.1 + 1 + ((cyc'.symm x).1 + 7 - i0.1) % 8) % 8, _⟩ : Fin 8) = cyc'.symm x from Fin.ext hidx, h] }
        have hrot_edge : ∀ j : Fin 7, g (rot ⟨j.1, by omega⟩) (rot ⟨j.1 + 1, by omega⟩) := by
          intro j
          let idx : Fin 8 := ⟨(i0.1 + 1 + j.1) % 8, Nat.mod_lt _ (by decide)⟩
          have hnxt : (⟨(idx.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
              ⟨(i0.1 + 1 + (j.1 + 1)) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp [idx]; omega)
          have hedge := hcyc' idx
          rw [hnxt] at hedge
          have hj7 := j.2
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
        have hrot_ends : (rot 0 = v ∧ rot 7 = u) ∨ (rot 0 = u ∧ rot 7 = v) := by
          have h0 : rot 0 = cyc' ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ := rfl
          have h7 : rot 7 = cyc' i0 := by
            dsimp [rot]; congr 1; ext; dsimp; omega
          rw [h0, h7]; rcases hi0_uv with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨hb, ha⟩
          · exact Or.inr ⟨hb, ha⟩
        -- Check if Ore crossover exists on rot: ∃ j : Fin 7, g (rot 0) (rot (j+1)) ∧ g (rot j) (rot 7)
        by_cases hcross : ∃ j : Fin 7, g (rot 0) (rot ⟨j.1 + 1, by omega⟩) ∧ g (rot ⟨j.1, by omega⟩) (rot 7)
        · obtain ⟨j, hj1, hj2⟩ := hcross
          -- Reverse segment (j+1)..7 to form a cycle in g!
          let sw : Fin 8 → Fin 8 := fun k =>
            if hk : k.1 ≤ j.1 then k else ⟨7 + j.1 + 1 - k.1, by omega⟩
          have hsw_inv : ∀ k : Fin 8, sw (sw k) = k := by
            intro k; dsimp only [sw]
            by_cases hk : k.1 ≤ j.1
            · rw [dif_pos hk, dif_pos hk]
            · rw [dif_neg hk, dif_neg (by dsimp; omega)]; ext; dsimp; omega
          let swE : Fin 8 ≃ Fin 8 := ⟨sw, sw, hsw_inv, hsw_inv⟩
          refine ⟨swE.trans rot, ?_⟩
          intro k
          dsimp only [Equiv.trans_apply, swE, Equiv.coe_fn_mk, sw]
          by_cases hk1 : k.1 < j.1
          · have h1 : k.1 ≤ j.1 := by omega
            have h2 : (k.1 + 1) % 8 ≤ j.1 := by omega
            rw [dif_pos h1, dif_pos h2]
            have heq : (⟨(k.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]; exact hrot_edge ⟨k.1, by omega⟩
          · by_cases hk2 : k.1 = j.1
            · have h1 : k.1 ≤ j.1 := by omega
              have h2 : ¬ ((k.1 + 1) % 8 ≤ j.1) := by omega
              rw [dif_pos h1, dif_neg h2]
              have heq1 : k = ⟨j.1, by omega⟩ := Fin.ext hk2
              have heq2 : (⟨7 + j.1 + 1 - (k.1 + 1) % 8, by omega⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
              rw [heq2, heq1]; exact hj2
            · by_cases hk3 : k.1 < 7
              · have h1 : ¬ (k.1 ≤ j.1) := by omega
                have h2 : ¬ ((k.1 + 1) % 8 ≤ j.1) := by omega
                rw [dif_neg h1, dif_neg h2]
                have hstep' := hrot_edge ⟨7 + j.1 - k.1, by omega⟩
                have heq1 : (⟨7 + j.1 + 1 - (k.1 + 1) % 8, by omega⟩ : Fin 8) = ⟨7 + j.1 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
                have heq2 : (⟨7 + j.1 + 1 - k.1, by omega⟩ : Fin 8) = ⟨7 + j.1 - k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]; exact hgsym _ _ hstep'
              · have hk7 : k.1 = 7 := by omega
                have h1 : ¬ (k.1 ≤ j.1) := by omega
                have h2 : (k.1 + 1) % 8 ≤ j.1 := by omega
                rw [dif_neg h1, dif_pos h2]
                have heq1 : (⟨7 + j.1 + 1 - k.1, by omega⟩ : Fin 8) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have heq2 : (⟨(k.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext (by dsimp; omega)
                rw [heq1, heq2]; exact hgsym _ _ hj1
        · -- No crossover -> deg(rot 0) + deg(rot 7) <= 7 -> Chvatal contradiction!
          exfalso
          let S0 : Finset (Fin 7) := univ.filter fun j : Fin 7 => g (rot 0) (rot ⟨j.1 + 1, by omega⟩)
          let S7 : Finset (Fin 7) := univ.filter fun j : Fin 7 => g (rot ⟨j.1, by omega⟩) (rot 7)
          have hS07_disj : Disjoint S0 S7 := disjoint_left.mpr fun j h0 h7 =>
            hcross ⟨j, (mem_filter.mp h0).2, (mem_filter.mp h7).2⟩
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
              · have : (⟨idx.1 - 1 + 1, by omega⟩ : Fin 8) = idx := Fin.ext (by dsimp; omega)
                rw [this, Equiv.apply_symm_apply]; exact hgw
              · have : (⟨idx.1 - 1 + 1, by omega⟩ : Fin 8) = idx := Fin.ext (by dsimp; omega)
                rw [this, Equiv.apply_symm_apply]
          have hS7_eq : S7.card = deg (rot 7) := by
            refine card_bij (fun j _ => rot ⟨j.1, by omega⟩) ?_ ?_ ?_
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, hgsym _ _ (mem_filter.mp hj).2⟩
            · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val (rot.injective h); dsimp at this; omega)
            · intro w hw
              have hgw : g (rot 7) w := (mem_filter.mp hw).2
              let idx := rot.symm w
              have hlt7 : idx.1 < 7 := by
                by_contra h7
                have : idx = 7 := Fin.ext (by omega)
                have : w = rot 7 := by rw [← Equiv.apply_symm_apply rot w]; exact congrArg rot this
                exact hgirr (rot 7) (this ▸ hgw)
              refine ⟨⟨idx.1, hlt7⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
              · have : (⟨idx.1, by omega⟩ : Fin 8) = idx := Fin.ext rfl
                rw [this, Equiv.apply_symm_apply]; exact hgsym _ _ hgw
              · have : (⟨idx.1, by omega⟩ : Fin 8) = idx := Fin.ext rfl
                rw [this, Equiv.apply_symm_apply]
          have hsum_le7 : deg u + deg v ≤ 7 := by
            have hle : S0.card + S7.card ≤ 7 := by
              rw [← card_union_of_disjoint hS07_disj]
              exact (card_le_univ _).trans (by rw [Fintype.card_fin])
            rw [hS0_eq, hS7_eq] at hle
            rcases hrot_ends with ⟨h0, h7⟩ | ⟨h0, h7⟩ <;> rw [h0, h7] at hle <;> omega
          -- WLOG deg a <= deg b with {a, b} = {u, v}
          have hab : ∃ a b : Fin 8, a ≠ b ∧ ¬ g a b ∧ deg a ≤ deg b ∧ deg a + deg b ≤ 7 ∧
              ∀ p ∈ NE, deg p.1 + deg p.2 ≤ deg a + deg b := by
            by_cases hle : deg u ≤ deg v
            · exact ⟨u, v, huv_ne, huv_notg, hle, hsum_le7, huv_max⟩
            · exact ⟨v, u, huv_ne.symm, fun h => huv_notg (hgsym _ _ h), by omega, by omega,
                fun p hp => by have := huv_max p hp; dsimp only at this ⊢; omega⟩
          obtain ⟨a, b, hab_ne, hab_ng, hda_le_db, hsum7, hmax⟩ := hab
          have hda_ge2 : 2 ≤ deg a := hgmin2 a
          have hda_le3 : deg a ≤ 3 := by omega
          -- Every non-neighbor of b (excluding b) has deg <= deg a
          have hnb_sub : (univ.filter fun w : Fin 8 => w ≠ b ∧ ¬ g b w) ⊆
              univ.filter fun w : Fin 8 => deg w ≤ deg a := by
            intro w hw
            obtain ⟨_, hwb, hngbw⟩ := mem_filter.mp hw
            have hmem : (w, b) ∈ NE := mem_filter.mpr ⟨mem_univ _, hwb, fun h => hngbw (hgsym _ _ h)⟩
            have := hmax (w, b) hmem
            dsimp only at this
            exact mem_filter.mpr ⟨mem_univ _, by omega⟩
          have hnb_card : (univ.filter fun w : Fin 8 => w ≠ b ∧ ¬ g b w).card = 7 - deg b := by
            have hdisj : Disjoint (univ.filter fun w : Fin 8 => g b w)
                (univ.filter fun w : Fin 8 => w ≠ b ∧ ¬ g b w) :=
              disjoint_filter.mpr fun w _ h1 h2 => h2.2 h1
            have hun : (univ.filter fun w : Fin 8 => g b w) ∪
                (univ.filter fun w : Fin 8 => w ≠ b ∧ ¬ g b w) = univ.erase b := by
              ext w; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
              constructor
              · rintro (h | ⟨hne, _⟩)
                · exact fun hwb => hgirr b (hwb ▸ h)
                · exact hne
              · intro hne; by_cases h : g b w; exact Or.inl h; exact Or.inr ⟨hne, h⟩
            have hcu := card_union_of_disjoint hdisj
            rw [hun, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin] at hcu
            dsimp only [deg]; omega
          have hcnt_da : deg a ≤ (univ.filter fun w : Fin 8 => deg w ≤ deg a).card := by
            have := card_le_card hnb_sub; rw [hnb_card] at this; omega
          by_cases hda2 : deg a = 2
          · rw [hda2] at hcnt_da; change 2 ≤ (univ.filter fun w : Fin 8 => (univ.filter fun x => g w x).card ≤ 2).card at hcnt_da; omega
          · have hda3 : deg a = 3 := by omega
            have hcnt3_ge3 : 3 ≤ (univ.filter fun w : Fin 8 => deg w ≤ 3).card := by
              rw [hda3] at hcnt_da; exact hcnt_da
            have hcnt4_le4 : (univ.filter fun w : Fin 8 => deg w ≤ 4).card ≤ 4 := hgcnt3 hcnt3_ge3
            -- Every non-neighbor of a (including a itself!) has deg <= 7 - deg a = 4
            have hna_sub : (univ.filter fun w : Fin 8 => ¬ g a w) ⊆
                univ.filter fun w : Fin 8 => deg w ≤ 4 := by
              intro w hw
              have hngaw : ¬ g a w := (mem_filter.mp hw).2
              by_cases hwa : w = a
              · subst hwa; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
              · have hmem : (a, w) ∈ NE := mem_filter.mpr ⟨mem_univ _, Ne.symm hwa, hngaw⟩
                have := hmax (a, w) hmem
                dsimp only at this
                exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            have hna_card : (univ.filter fun w : Fin 8 => ¬ g a w).card = 8 - deg a := by
              have hdisj : Disjoint (univ.filter fun w : Fin 8 => g a w)
                  (univ.filter fun w : Fin 8 => ¬ g a w) :=
                disjoint_filter.mpr fun w _ h1 h2 => h2 h1
              have hun : (univ.filter fun w : Fin 8 => g a w) ∪
                  (univ.filter fun w : Fin 8 => ¬ g a w) = univ := by
                ext w; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
              have hcu := card_union_of_disjoint hdisj
              rw [hun, card_univ, Fintype.card_fin] at hcu; dsimp only [deg]; omega
            have h5le := card_le_card hna_sub; rw [hna_card, hda3] at h5le; omega
    · -- Complete graph K_8: identity equivalence is a cycle!
      refine ⟨Equiv.refl (Fin 8), ?_⟩
      intro i
      by_contra hng
      have hne : i ≠ ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact hNE ⟨(i, ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩), mem_filter.mpr ⟨mem_univ _, hne, hng⟩⟩

private lemma list_color_even_cycle8 (L : Fin 8 → Finset (Fin 7))
    (hL : ∀ i : Fin 8, 2 ≤ (L i).card) :
    ∃ col : Fin 8 → Fin 7,
      (∀ i : Fin 8, col i ∈ L i) ∧
      (∀ i : Fin 8, col i ≠ col ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by
  by_cases hall_eq : ∀ i : Fin 8, L i = L 0
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by have := hL 0; omega : 1 < (L 0).card)
    refine ⟨fun i => if i.1 % 2 = 0 then a else b, ?_, ?_⟩
    · intro i; dsimp only; rw [hall_eq i]; split_ifs <;> assumption
    · intro i; dsimp only
      have hmod : i.1 % 2 ≠ (i.1 + 1) % 8 % 2 := by omega
      by_cases h : i.1 % 2 = 0
      · rw [if_pos h, if_neg (by omega)]; exact hab
      · rw [if_neg h, if_pos (by omega)]; exact hab.symm
  · -- Some two adjacent edges i0 and i0+1 have L i0 \ L (i0+1) nonempty (or symmetric)
    have hex_diff : ∃ i0 : Fin 8, ∃ c ∈ L i0,
        c ∉ L ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ ∨
        c ∉ L ⟨(i0.1 + 7) % 8, Nat.mod_lt _ (by decide)⟩ := by
      push Not at hall_eq
      obtain ⟨j, hj⟩ := hall_eq
      have hex_adj : ∃ i : Fin 8, L i ≠ L ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
        by_contra hno; push Not at hno
        have hstep : ∀ k : ℕ, (hk : k < 8) → L ⟨k, hk⟩ = L 0 := by
          intro k hk; induction k with
          | zero => rfl
          | succ k' ih =>
            have hprev := ih (by omega)
            have hcur := hno ⟨k', by omega⟩
            have heq : (⟨(k' + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k' + 1, hk⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hcur; exact hcur.symm.trans hprev
        exact hj (hstep j.1 j.2)
      obtain ⟨i, hne⟩ := hex_adj
      by_cases hsub : L i ⊆ L ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩
      · have hnot : ¬ (L ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ ⊆ L i) :=
          fun h2 => hne (Subset.antisymm hsub h2)
        rw [Finset.not_subset] at hnot
        obtain ⟨c, hc1, hc2⟩ := hnot
        refine ⟨⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩, c, hc1, Or.inr ?_⟩
        have heq : (⟨((i.1 + 1) % 8 + 7) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        rw [heq]; exact hc2
      · rw [Finset.not_subset] at hsub
        obtain ⟨c, hc1, hc2⟩ := hsub
        exact ⟨i, c, hc1, Or.inl hc2⟩
    -- Helper: greedily color a directed path of length 8 starting from idx0 with fixed color c0,
    -- stepping by +1 (dir=1) or +7 (dir=7), when c0 ∉ L (end_edge)!
    have hgreed : ∀ (start : Fin 8) (step : ℕ) (hstep : step = 1 ∨ step = 7)
        (c0 : Fin 7), c0 ∈ L start → c0 ∉ L ⟨(start.1 + 7 * step) % 8, Nat.mod_lt _ (by decide)⟩ →
        ∃ col : Fin 8 → Fin 7,
          (∀ i : Fin 8, col i ∈ L i) ∧
          (∀ i : Fin 8, col i ≠ col ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by
      intro start step hstep c0 hc0 hc0_not
      let pos (k : ℕ) : Fin 8 := ⟨(start.1 + k * step) % 8, Nat.mod_lt _ (by decide)⟩
      -- Build coloring along k = 0, 1, ..., 7 inductively
      have hbuild : ∀ k : ℕ, k ≤ 7 →
          ∃ f : Fin 8 → Fin 7,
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
            have hge := hL (pos (k' + 1))
            by_cases hmem : f (pos k') ∈ L (pos (k' + 1))
            · rw [card_erase_of_mem hmem]; omega
            · rw [erase_eq_of_notMem hmem]; omega
          obtain ⟨cnew, hcnew⟩ := card_pos.mp (by omega : 0 < ((L (pos (k' + 1))).erase (f (pos k'))).card)
          obtain ⟨hcnew_ne, hcnew_mem⟩ := mem_erase.mp hcnew
          let f' : Fin 8 → Fin 7 := fun x => if x = pos (k' + 1) then cnew else f x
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
      obtain ⟨f, hf0, hfm, hfn⟩ := hbuild 7 le_rfl
      have hpos_surj : ∀ i : Fin 8, ∃ t ≤ 7, pos t = i := by
        intro i
        rcases hstep with rfl | rfl
        · refine ⟨(i.1 + 8 - start.1) % 8, by omega, Fin.ext ?_⟩; dsimp [pos]; omega
        · refine ⟨(start.1 + 8 - i.1) % 8, by omega, Fin.ext ?_⟩; dsimp [pos]; omega
      have hwrap : f (pos 7) ≠ f (pos 0) := by
        rw [hf0]; intro heq; exact hc0_not (heq ▸ hfm 7 le_rfl)
      refine ⟨f, ?_, ?_⟩
      · intro i; obtain ⟨t, ht, rfl⟩ := hpos_surj i; exact hfm t ht
      · intro i
        obtain ⟨t, ht, rfl⟩ := hpos_surj i
        rcases hstep with rfl | rfl
        · by_cases ht7 : t = 7
          · subst ht7
            have heq : (⟨((pos 7).1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = pos 0 := Fin.ext (by dsimp [pos]; omega)
            rw [heq]; exact hwrap
          · have heq : (⟨((pos t).1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = pos (t + 1) := Fin.ext (by dsimp [pos]; omega)
            rw [heq]; exact hfn t (by omega)
        · by_cases ht0 : t = 0
          · subst ht0
            have heq : (⟨((pos 0).1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = pos 7 := Fin.ext (by dsimp [pos]; omega)
            rw [heq]; exact hwrap.symm
          · have heq : (⟨((pos t).1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = pos (t - 1) := Fin.ext (by dsimp [pos]; omega)
            rw [heq]
            have h1 := hfn (t - 1) (by omega)
            have h2 : t - 1 + 1 = t := by omega
            rw [h2] at h1; exact h1.symm
    obtain ⟨i0, c, hcL, hc_not⟩ := hex_diff
    rcases hc_not with hnot_next | hnot_prev
    · exact hgreed i0 7 (Or.inr rfl) c hcL (by
        have heq : (⟨(i0.1 + 7 * 7) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
            ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hnot_next)
    · exact hgreed i0 1 (Or.inl rfl) c hcL hnot_prev

/-- Ore augmentation on a 10-vertex graph: a maximum `U`-covering matching misses at most 1 vertex of `U`
    when every `u ∈ U` has degree `≥ 5`. -/
private lemma ore_matching_10 (V10 U : Finset (Fin 13)) (hV10 : V10.card = 10) (hUV : U ⊆ V10)
    (G : Finset (Finset (Fin 13))) (hG2 : ∀ e ∈ G, e.card = 2 ∧ e ⊆ V10)
    (hdeg : ∀ u ∈ U, 5 ≤ (G.filter fun e => u ∈ e).card) :
    ∃ M ⊆ G, (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      U.card - 1 ≤ (U.filter fun u => ∃ e ∈ M, u ∈ e).card := by
  let isMatch (M : Finset (Finset (Fin 13))) : Prop :=
    M ⊆ G ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2
  let score (M : Finset (Finset (Fin 13))) : ℕ :=
    (U.filter fun u => ∃ e ∈ M, u ∈ e).card
  let AllM := G.powerset.filter fun M => ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2
  have hAllM_ne : AllM.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image AllM score hAllM_ne
  have hM_sub : M ⊆ G := mem_powerset.mp (mem_filter.mp hM_mem).1
  have hM_disj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2 := (mem_filter.mp hM_mem).2
  refine ⟨M, hM_sub, hM_disj, ?_⟩
  by_contra hlt
  let Cov := U.filter fun u => ∃ e ∈ M, u ∈ e
  let Unc := U.filter fun u => ¬ ∃ e ∈ M, u ∈ e
  have hUnc_ge2 : 2 ≤ Unc.card := by
    have hdisj : Disjoint Cov Unc := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hun : Cov ∪ Unc = U := by
      ext u; simp only [Cov, Unc, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hm : ∃ e ∈ M, u ∈ e; exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, hm⟩
    have hcu := card_union_of_disjoint hdisj; rw [hun] at hcu; dsimp only [Cov] at hcu; omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < Unc.card)
  obtain ⟨hu1U, hu1_unm⟩ := mem_filter.mp hu1
  obtain ⟨hu2U, hu2_unm⟩ := mem_filter.mp hu2
  -- Helper: any neighbor of u1 (or u2) in G must be matched in M!
  have hnbr_matched : ∀ u ∈ U, (¬ ∃ e ∈ M, u ∈ e) → ∀ e ∈ G, u ∈ e → ∃ v ∈ e, v ≠ u ∧ ∃ f ∈ M, v ∈ f := by
    intro u huU hu_unm e heG hue
    obtain ⟨he2, _⟩ := hG2 e heG
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hue, he2]; omega : 0 < (e.erase u).card)
    obtain ⟨hvu, hve⟩ := mem_erase.mp hv
    refine ⟨v, hve, hvu, ?_⟩
    by_contra hv_unm
    have he_eq : e = {u, v} := (eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hve))
      (by rw [card_pair hvu.symm, he2])).symm
    have hM'_mem : insert e M ∈ AllM := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heG hM_sub), ?_⟩
      intro a ha b hb hab
      have hdisj_e : ∀ f ∈ M, Disjoint e f := fun f hf => disjoint_left.mpr fun x hxe hxf => by
        rw [he_eq, mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact hu_unm ⟨f, hf, hxf⟩
        · exact hv_unm ⟨f, hf, hxf⟩
      rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
      · exact absurd rfl hab
      · exact hdisj_e b hbM
      · exact (hdisj_e a haM).symm
      · exact hM_disj a haM b hbM hab
    have hsc_gt : score M < score (insert e M) := by
      refine card_lt_card ⟨?_, ?_⟩
      · intro x hx; obtain ⟨hxU, f, hfM, hxf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxU, f, mem_insert_of_mem hfM, hxf⟩
      · intro hsub
        have hu_in : u ∈ U.filter fun x => ∃ f ∈ insert e M, x ∈ f :=
          mem_filter.mpr ⟨huU, e, mem_insert_self _ _, hue⟩
        exact hu_unm (mem_filter.mp (hsub hu_in)).2
    have := hM_max (insert e M) hM'_mem; omega
  -- Count incidences from u1 and u2 to edges of M
  let N1 := G.filter fun e => u1 ∈ e
  let N2 := G.filter fun e => u2 ∈ e
  have hN1_ge5 : 5 ≤ N1.card := hdeg u1 hu1U
  have hN2_ge5 : 5 ≤ N2.card := hdeg u2 hu2U
  -- Since u1, u2 are both unmatched, {u1, u2} ∉ G, and M has <= 4 edges (<= 8 vertices in V10 \ {u1, u2})
  have hM_le4 : M.card ≤ 4 := by
    have hsub : M.biUnion id ⊆ (V10.erase u1).erase u2 := by
      intro x hx
      obtain ⟨f, hfM, hxf⟩ := mem_biUnion.mp hx
      have hxV : x ∈ V10 := (hG2 f (hM_sub hfM)).2 hxf
      have hne1 : x ≠ u1 := fun h => hu1_unm ⟨f, hfM, h ▸ hxf⟩
      have hne2 : x ≠ u2 := fun h => hu2_unm ⟨f, hfM, h ▸ hxf⟩
      exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, hxV⟩⟩
    have hcard_un : (M.biUnion id).card = 2 * M.card := by
      have hbi : M.biUnion id = M.biUnion (fun e => e) := rfl
      rw [hbi, card_biUnion (fun e1 he1 e2 he2 hne => hM_disj e1 he1 e2 he2 hne)]
      rw [sum_congr rfl fun e he => (hG2 e (hM_sub he)).1, sum_const, smul_eq_mul, mul_comm]
    have hle := card_le_card hsub
    rw [hcard_un, card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hUV hu2U⟩),
        card_erase_of_mem (hUV hu1U), hV10] at hle
    omega
  -- Map each e in N1 to the unique edge f in M hitting e \ {u1}; same for N2!
  have hsum_inc : ∑ f ∈ M, ((N1.filter fun e => (e ∩ f).Nonempty).card +
      (N2.filter fun e => (e ∩ f).Nonempty).card) ≥ 10 := by
    have h1 : N1.card ≤ ∑ f ∈ M, (N1.filter fun e => (e ∩ f).Nonempty).card := by
      have hsub : N1 ⊆ M.biUnion (fun f => N1.filter fun e => (e ∩ f).Nonempty) := by
        intro e he
        obtain ⟨heG, hu1e⟩ := mem_filter.mp he
        obtain ⟨v, hve, _, f, hfM, hvf⟩ := hnbr_matched u1 hu1U hu1_unm e heG hu1e
        exact mem_biUnion.mpr ⟨f, hfM, mem_filter.mpr ⟨he, v, mem_inter.mpr ⟨hve, hvf⟩⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have h2 : N2.card ≤ ∑ f ∈ M, (N2.filter fun e => (e ∩ f).Nonempty).card := by
      have hsub : N2 ⊆ M.biUnion (fun f => N2.filter fun e => (e ∩ f).Nonempty) := by
        intro e he
        obtain ⟨heG, hu2e⟩ := mem_filter.mp he
        obtain ⟨v, hve, _, f, hfM, hvf⟩ := hnbr_matched u2 hu2U hu2_unm e heG hu2e
        exact mem_biUnion.mpr ⟨f, hfM, mem_filter.mpr ⟨he, v, mem_inter.mpr ⟨hve, hvf⟩⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    rw [sum_add_distrib]; omega
  -- By Pigeonhole, some f ∈ M has sum >= 3 (since 2 * M.card <= 8 < 10)!
  have hex_f : ∃ f ∈ M, 3 ≤ (N1.filter fun e => (e ∩ f).Nonempty).card +
      (N2.filter fun e => (e ∩ f).Nonempty).card := by
    by_contra hall; push Not at hall
    have hle : ∑ f ∈ M, ((N1.filter fun e => (e ∩ f).Nonempty).card +
        (N2.filter fun e => (e ∩ f).Nonempty).card) ≤ 2 * M.card := by
      calc _ ≤ ∑ _f ∈ M, 2 := sum_le_sum fun f hf => by have := hall f hf; omega
        _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨f, hfM, hf3⟩ := hex_f
  obtain ⟨x, y, hxy, hf_eq⟩ := card_eq_two.mp (hG2 f (hM_sub hfM)).1
  have hpair_card : ∀ (u : Fin 13) (hu_unm : ¬ ∃ g ∈ M, u ∈ g),
      ((G.filter fun e => u ∈ e).filter fun e => (e ∩ f).Nonempty).card ≤ 2 ∧
      (∀ e ∈ (G.filter fun e => u ∈ e).filter fun e => (e ∩ f).Nonempty, e = {u, x} ∨ e = {u, y}) := by
    intro u hu_unm
    have hsub : ((G.filter fun e => u ∈ e).filter fun e => (e ∩ f).Nonempty) ⊆ {{u, x}, {u, y}} := by
      intro e he
      obtain ⟨he1, v, hv⟩ := mem_filter.mp he
      obtain ⟨heG, hue⟩ := mem_filter.mp he1
      obtain ⟨hve, hvf⟩ := mem_inter.mp hv
      have hvu : v ≠ u := fun h => hu_unm ⟨f, hfM, h ▸ hvf⟩
      have he_eq : e = {u, v} := (eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hve))
        (by rw [card_pair hvu.symm, (hG2 e heG).1])).symm
      rw [hf_eq, mem_insert, mem_singleton] at hvf
      rcases hvf with rfl | rfl
      · rw [he_eq]; exact mem_insert_self _ _
      · rw [he_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    refine ⟨(card_le_card hsub).trans (by exact card_le_two), fun e he => ?_⟩
    have := hsub he; simpa [mem_insert, mem_singleton] using this
  have hp1 := hpair_card u1 hu1_unm
  have hp2 := hpair_card u2 hu2_unm
  -- Since sum >= 3 and each <= 2, either ({u1,x} ∈ G ∧ {u2,y} ∈ G) or ({u1,y} ∈ G ∧ {u2,x} ∈ G)!
  have haug : ({u1, x} ∈ G ∧ {u2, y} ∈ G) ∨ ({u1, y} ∈ G ∧ {u2, x} ∈ G) := by
    have hp1c : (N1.filter fun e => (e ∩ f).Nonempty).card ≤ 2 := hp1.1
    have hp2c : (N2.filter fun e => (e ∩ f).Nonempty).card ≤ 2 := hp2.1
    have h1 : (N1.filter fun e => (e ∩ f).Nonempty).card ≥ 1 := by omega
    have h2 : (N2.filter fun e => (e ∩ f).Nonempty).card ≥ 1 := by omega
    by_cases h12 : (N1.filter fun e => (e ∩ f).Nonempty).card = 2
    · -- Both {u1, x} and {u1, y} are in N1!
      have hsub1 : (N1.filter fun e => (e ∩ f).Nonempty) ⊆ {{u1, x}, {u1, y}} := fun e he => by
        rcases hp1.2 e he with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
      have hne_pair : ({u1, x} : Finset (Fin 13)) ≠ {u1, y} := by
        intro heq
        have hx_in : x ∈ ({u1, y} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
        simp only [mem_insert, mem_singleton] at hx_in
        rcases hx_in with rfl | h
        · exact hu1_unm ⟨f, hfM, hf_eq ▸ mem_insert_self _ _⟩
        · exact hxy h
      have heq1 := eq_of_subset_of_card_le hsub1 (by rw [card_pair hne_pair, h12])
      have h1x : {u1, x} ∈ G := (mem_filter.mp (mem_filter.mp (heq1 ▸ mem_insert_self _ _)).1).1
      have h1y : {u1, y} ∈ G := (mem_filter.mp (mem_filter.mp (heq1 ▸ mem_insert_of_mem (mem_singleton_self _))).1).1
      obtain ⟨e2, he2⟩ := card_pos.mp (by omega : 0 < (N2.filter fun e => (e ∩ f).Nonempty).card)
      have he2G : e2 ∈ G := (mem_filter.mp (mem_filter.mp he2).1).1
      rcases hp2.2 e2 he2 with rfl | rfl
      · exact Or.inr ⟨h1y, he2G⟩
      · exact Or.inl ⟨h1x, he2G⟩
    · have h22 : (N2.filter fun e => (e ∩ f).Nonempty).card = 2 := by omega
      have hsub2 : (N2.filter fun e => (e ∩ f).Nonempty) ⊆ {{u2, x}, {u2, y}} := fun e he => by
        rcases hp2.2 e he with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
      have hne_pair : ({u2, x} : Finset (Fin 13)) ≠ {u2, y} := by
        intro heq
        have hx_in : x ∈ ({u2, y} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
        simp only [mem_insert, mem_singleton] at hx_in
        rcases hx_in with rfl | h
        · exact hu2_unm ⟨f, hfM, hf_eq ▸ mem_insert_self _ _⟩
        · exact hxy h
      have heq2 := eq_of_subset_of_card_le hsub2 (by rw [card_pair hne_pair, h22])
      have h2x : {u2, x} ∈ G := (mem_filter.mp (mem_filter.mp (heq2 ▸ mem_insert_self _ _)).1).1
      have h2y : {u2, y} ∈ G := (mem_filter.mp (mem_filter.mp (heq2 ▸ mem_insert_of_mem (mem_singleton_self _))).1).1
      obtain ⟨e1, he1⟩ := card_pos.mp (by omega : 0 < (N1.filter fun e => (e ∩ f).Nonempty).card)
      have he1G : e1 ∈ G := (mem_filter.mp (mem_filter.mp he1).1).1
      rcases hp1.2 e1 he1 with rfl | rfl
      · exact Or.inl ⟨he1G, h2y⟩
      · exact Or.inr ⟨he1G, h2x⟩
  -- Augment M by replacing f with {u1, a} and {u2, b}!
  have hdo_aug : ∀ a b : Fin 13, a ≠ b → f = {a, b} → {u1, a} ∈ G → {u2, b} ∈ G → False := by
    intro a b hab hfeq h1G h2G
    let M' := insert {u1, a} (insert {u2, b} (M.erase f))
    have ha_ne1 : a ≠ u1 := fun h => hu1_unm ⟨f, hfM, hfeq ▸ h ▸ mem_insert_self _ _⟩
    have ha_ne2 : a ≠ u2 := fun h => hu2_unm ⟨f, hfM, hfeq ▸ h ▸ mem_insert_self _ _⟩
    have hb_ne1 : b ≠ u1 := fun h => hu1_unm ⟨f, hfM, hfeq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hb_ne2 : b ≠ u2 := fun h => hu2_unm ⟨f, hfM, hfeq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hdisj_pair : Disjoint ({u1, a} : Finset (Fin 13)) {u2, b} := by
      refine disjoint_left.mpr fun z h1 h2 => ?_
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hu12 h
      · exact hb_ne1 h.symm
      · exact ha_ne2 h
      · exact hab h
    have hdisj_er : ∀ g ∈ M.erase f, Disjoint ({u1, a} : Finset (Fin 13)) g ∧ Disjoint ({u2, b} : Finset (Fin 13)) g := by
      intro g hg
      obtain ⟨hgf, hgM⟩ := mem_erase.mp hg
      have hdgf := hM_disj f hfM g hgM hgf.symm
      constructor
      · refine disjoint_left.mpr fun z hz1 hzg => ?_
        simp only [mem_insert, mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hu1_unm ⟨g, hgM, hzg⟩
        · exact disjoint_left.mp hdgf (hfeq ▸ mem_insert_self _ _) hzg
      · refine disjoint_left.mpr fun z hz2 hzg => ?_
        simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact hu2_unm ⟨g, hgM, hzg⟩
        · exact disjoint_left.mp hdgf (hfeq ▸ mem_insert_of_mem (mem_singleton_self _)) hzg
    have hM'_mem : M' ∈ AllM := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset h1G (insert_subset h2G ((erase_subset _ _).trans hM_sub))), ?_⟩
      intro e1 he1 e2 he2 hne
      rcases mem_insert.mp he1 with rfl | he1' <;> rcases mem_insert.mp he2 with rfl | he2'
      · exact absurd rfl hne
      · rcases mem_insert.mp he2' with rfl | he2''
        · exact hdisj_pair
        · exact (hdisj_er e2 he2'').1
      · rcases mem_insert.mp he1' with rfl | he1''
        · exact hdisj_pair.symm
        · exact (hdisj_er e1 he1'').1.symm
      · rcases mem_insert.mp he1' with rfl | he1'' <;> rcases mem_insert.mp he2' with rfl | he2''
        · exact absurd rfl hne
        · exact (hdisj_er e2 he2'').2
        · exact (hdisj_er e1 he1'').2.symm
        · exact hM_disj e1 (mem_of_mem_erase he1'') e2 (mem_of_mem_erase he2'') hne
    have hsc_gt : score M < score M' := by
      refine card_lt_card ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzU, g, hgM, hzg⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hzU, ?_⟩
        by_cases hgf : g = f
        · subst hgf; rw [hfeq, mem_insert, mem_singleton] at hzg
          rcases hzg with hza | hzb
          · rw [hza]; exact ⟨{u1, a}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
          · rw [hzb]; exact ⟨{u2, b}, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem (mem_singleton_self _)⟩
        · exact ⟨g, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hgf, hgM⟩)), hzg⟩
      · intro hsub
        have hu1_in : u1 ∈ U.filter fun z => ∃ g ∈ M', z ∈ g :=
          mem_filter.mpr ⟨hu1U, {u1, a}, mem_insert_self _ _, mem_insert_self _ _⟩
        exact hu1_unm (mem_filter.mp (hsub hu1_in)).2
    have := hM_max M' hM'_mem; omega
  rcases haug with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hdo_aug x y hxy hf_eq h1 h2
  · exact hdo_aug y x hxy.symm (by rw [hf_eq, pair_comm]) h1 h2

set_option maxHeartbeats 1600000 in
theorem h1_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro L L3 d3 P hsize hlin hcov hb3 hMcore h12 _hmax4 hd4 hP8 hcol
  obtain ⟨M, hML, hL3M, _hMdeg, hno⟩ := hMcore
  obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol
  have h3_L3 : ∀ b ∈ L3, b.card = 3 := fun b hb => le_antisymm (hb3 b (mem_filter.mp hb).1) (mem_filter.mp hb).2
  have hsum36 : ∑ v : Fin 13, d3 v = 36 := by
    have hsum_dc : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      dsimp only [d3]
      simp_rw [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card_eq_sum_ones]
      have hfeq : univ.filter (fun v : Fin 13 => v ∈ b) = b := by ext v; simp
      rw [hfeq]
    rw [hsum_dc, sum_congr rfl h3_L3, sum_const, smul_eq_mul, h12]
  let Q := univ.filter fun v : Fin 13 => 3 ≤ d3 v
  have hPQ_disj : Disjoint P Q := disjoint_filter.mpr fun v _ h1 h2 => by omega
  have hPQ_union : P ∪ Q = univ := by
    ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hQ5 : Q.card = 5 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ_union, card_univ, Fintype.card_fin, hP8] at h; omega
  have hdP2 : ∀ v ∈ P, d3 v = 2 := by
    intro v hv
    have hle := (mem_filter.mp hv).2
    by_contra hlt
    have hsumP : ∑ x ∈ P, d3 x < 16 := by
      have hlt' : ∑ x ∈ P, d3 x < ∑ _x ∈ P, 2 := sum_lt_sum (fun x hx => (mem_filter.mp hx).2) ⟨v, hv, by omega⟩
      rwa [sum_const, smul_eq_mul, hP8] at hlt'
    have hsumQ : ∑ x ∈ Q, d3 x ≤ 20 := by
      calc ∑ x ∈ Q, d3 x ≤ ∑ _x ∈ Q, 4 := sum_le_sum fun x _ => hd4 x
        _ = 20 := by rw [sum_const, smul_eq_mul, hQ5]
    have hsp : ∑ x ∈ P, d3 x + ∑ x ∈ Q, d3 x = 36 := by
      rw [← sum_union hPQ_disj, hPQ_union, hsum36]
    omega
  have hdQ4 : ∀ q ∈ Q, d3 q = 4 := by
    intro q hq
    have hle := hd4 q
    by_contra hlt
    have hsumP : ∑ x ∈ P, d3 x = 16 := by
      rw [sum_congr rfl hdP2, sum_const, smul_eq_mul, hP8]
    have hsumQ : ∑ x ∈ Q, d3 x < 20 := by
      have hlt' : ∑ x ∈ Q, d3 x < ∑ _x ∈ Q, 4 := sum_lt_sum (fun x _ => hd4 x) ⟨q, hq, by omega⟩
      rwa [sum_const, smul_eq_mul, hQ5] at hlt'
    have hsp : ∑ x ∈ P, d3 x + ∑ x ∈ Q, d3 x = 36 := by
      rw [← sum_union hPQ_disj, hPQ_union, hsum36]
    omega
  -- Basic edge/pair lemmas in L
  have hG2_iff : ∀ u v : Fin 13, u ≠ v →
      ({u, v} ∈ L.filter (fun e => e.card = 2) ↔ ∀ t ∈ L3, ¬ (u ∈ t ∧ v ∈ t)) := by
    intro u v huv; constructor
    · intro he t ht ⟨hut, hvt⟩
      have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2
      have htL := (mem_filter.mp ht).1; have ht3 := h3_L3 t ht
      have hne : ({u, v} : Finset (Fin 13)) ≠ t := fun h => by rw [h] at he2; omega
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ {u, v} ∩ t :=
        subset_inter Subset.rfl (insert_subset hut (singleton_subset_iff.mpr hvt))
      have h2 := card_le_card hsub; rw [card_pair huv] at h2
      have h1 := hlin _ heL _ htL hne; omega
    · intro hno3
      obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
      have he_le3 : e.card ≤ 3 := hb3 e heL
      have he_ge2 : 2 ≤ e.card := hsize e heL
      have he2 : e.card = 2 := by
        by_contra hne2
        exact hno3 e (mem_filter.mpr ⟨heL, by omega⟩) ⟨hue, hve⟩
      have heq : {u, v} = e := eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hve))
        (by rw [card_pair huv, he2])
      exact heq ▸ mem_filter.mpr ⟨heL, he2⟩
  let G2 := L.filter fun e => e.card = 2
  have hG2_deg : ∀ v : Fin 13, (G2.filter fun e => v ∈ e).card = 12 - 2 * d3 v := by
    intro v
    have htri_nbrs : (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t).card = 2 * d3 v := by
      let Ts := L3.filter fun t => v ∈ t
      have heq : (univ.filter fun u : Fin 13 => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t) =
          Ts.biUnion (fun t => t.erase v) := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Ts, mem_erase]
        constructor
        · rintro ⟨huv, t, ht, hvt, hut⟩; exact ⟨t, ⟨ht, hvt⟩, huv, hut⟩
        · rintro ⟨t, ⟨ht, hvt⟩, huv, hut⟩; exact ⟨huv, t, ht, hvt, hut⟩
      rw [heq, card_biUnion]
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
    have hbij : (G2.filter fun e => v ∈ e).card =
        (univ.filter fun u : Fin 13 => u ≠ v ∧ ∀ t ∈ L3, ¬ (v ∈ t ∧ u ∈ t)).card := by
      symm
      refine card_bij (fun u _ => ({v, u} : Finset (Fin 13))) ?_ ?_ ?_
      · intro u hu
        obtain ⟨_, huv, hno3⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨(hG2_iff v u huv.symm).mpr hno3, mem_insert_self _ _⟩
      · intro u1 hu1 u2 hu2 heq
        have hu1v : u1 ≠ v := (mem_filter.mp hu1).2.1
        have hu1_in : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hu1_in
        exact hu1_in.resolve_left hu1v
      · intro e he
        obtain ⟨heG2, hve⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp heG2).2
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega : 0 < (e.erase v).card)
        obtain ⟨huv, hue⟩ := mem_erase.mp hu
        have he_eq : ({v, u} : Finset (Fin 13)) = e :=
          eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair huv.symm, he2])
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, huv, (hG2_iff v u huv.symm).mp (he_eq.symm ▸ heG2)⟩, he_eq⟩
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
  -- Orient colors 5 and 6 so |S (σ 5) ∩ P| ≤ |S (σ 6) ∩ P|
  let sw56 : Fin 7 → Fin 7 := fun c => if c = 5 then 6 else if c = 6 then 5 else c
  let σ : Fin 7 → Fin 7 := if (S 5 ∩ P).card ≤ (S 6 ∩ P).card then id else sw56
  have hσ_inv : ∀ c : Fin 7, σ (σ c) = c := by
    intro c; dsimp only [σ]; split_ifs with h
    · rfl
    · fin_cases c <;> decide
  have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hσ_inv
  have hσ_lt5 : ∀ c : Fin 7, (σ c).1 < 5 ↔ c.1 < 5 := by
    intro c; dsimp only [σ]; split_ifs with h
    · rfl
    · fin_cases c <;> decide
  have hw5_le_w6 : (S (σ 5) ∩ P).card ≤ (S (σ 6) ∩ P).card := by
    dsimp only [σ]; split_ifs with h
    · exact h
    · dsimp only [sw56]; simp only [Fin.reduceEq, ↓reduceIte]; omega
  have hS5_card : (S (σ 5)).card = 3 := by rw [hScard]; simp [(hσ_lt5 5).not.mpr (by decide)]
  have hS6_card : (S (σ 6)).card = 3 := by rw [hScard]; simp [(hσ_lt5 6).not.mpr (by decide)]
  -- Single-triple characterization for S (σ 5) and S (σ 6)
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
    have hAc : c3 A = c := (mem_filter.mp hAmem).2
    refine ⟨A, hAc, ?_⟩
    rw [hEq, hAeq, singleton_biUnion]
  obtain ⟨A5, hA5c, hA5eq⟩ := hcol_card3 (σ 5) hS5_card
  obtain ⟨A6, hA6c, hA6eq⟩ := hcol_card3 (σ 6) hS6_card
  have hS56_le1 : (S (σ 5) ∩ S (σ 6)).card ≤ 1 := by
    have hne : A5.1 ≠ A6.1 := fun h => by
      have : A5 = A6 := Subtype.ext h
      exact absurd (hσ_inj (hA5c.symm.trans ((congrArg c3 this).trans hA6c))) (by decide)
    rw [hA5eq, hA6eq]; exact hlin A5.1 (mem_filter.mp A5.2).1 A6.1 (mem_filter.mp A6.2).1 hne
  -- Step 1: Ore matching M5 in G2[V \ S(σ 5)] covering ≥ |P \ S(σ 5)| - 1 vertices of P
  let V5 := univ \ S (σ 5)
  let U5 := P \ S (σ 5)
  let G5 := G2.filter fun e => e ⊆ V5
  have hV5_card : V5.card = 10 := by
    have h := card_sdiff_add_card_inter (univ : Finset (Fin 13)) (S (σ 5))
    rw [univ_inter, card_univ, Fintype.card_fin, hS5_card] at h
    change V5.card + 3 = 13 at h; omega
  have hU5_card : U5.card = 8 - (S (σ 5) ∩ P).card := by
    have h := card_sdiff_add_card_inter P (S (σ 5))
    rw [inter_comm, hP8] at h
    change U5.card + (S (σ 5) ∩ P).card = 8 at h; omega
  have hG5_deg : ∀ u ∈ U5, 5 ≤ (G5.filter fun e => u ∈ e).card := by
    intro u hu
    obtain ⟨huP, huNot5⟩ := mem_sdiff.mp hu
    have hdeg8 : (G2.filter fun e => u ∈ e).card = 8 := by rw [hG2_deg u, hdP2 u huP]
    have hbad : ((G2.filter fun e => u ∈ e).filter fun e => ¬ (e ⊆ V5)).card ≤ (S (σ 5)).card := by
      refine card_le_card_of_injOn (fun e => if h : (e ∩ S (σ 5)).Nonempty then h.choose else 0) ?_ ?_
      · intro e he
        obtain ⟨he1, hnotV⟩ := mem_filter.mp he
        have hne : (e ∩ S (σ 5)).Nonempty := by
          rw [Finset.not_subset] at hnotV
          obtain ⟨x, hxe, hxNot⟩ := hnotV
          have hx5 : x ∈ S (σ 5) := by
            by_contra h; exact hxNot (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          exact ⟨x, mem_inter.mpr ⟨hxe, hx5⟩⟩
        simp only [hne, ↓reduceDIte]; exact (mem_inter.mp hne.choose_spec).2
      · intro e1 he1 e2 he2 hEq
        obtain ⟨he1', hnot1⟩ := mem_filter.mp he1
        obtain ⟨he2', hnot2⟩ := mem_filter.mp he2
        have hne1 : (e1 ∩ S (σ 5)).Nonempty := by
          rw [Finset.not_subset] at hnot1; obtain ⟨x, hx1, hxN⟩ := hnot1
          exact ⟨x, mem_inter.mpr ⟨hx1, by by_contra h; exact hxN (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩⟩
        have hne2 : (e2 ∩ S (σ 5)).Nonempty := by
          rw [Finset.not_subset] at hnot2; obtain ⟨x, hx2, hxN⟩ := hnot2
          exact ⟨x, mem_inter.mpr ⟨hx2, by by_contra h; exact hxN (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩⟩
        simp only [hne1, hne2, ↓reduceDIte] at hEq
        let w := hne1.choose
        have hw1 : w ∈ e1 := (mem_inter.mp hne1.choose_spec).1
        have hw5 : w ∈ S (σ 5) := (mem_inter.mp hne1.choose_spec).2
        have hw2 : w ∈ e2 := by rw [show w = hne2.choose from hEq]; exact (mem_inter.mp hne2.choose_spec).1
        have hwu : w ≠ u := fun h => huNot5 (h ▸ hw5)
        have h1eq : e1 = {u, w} := (eq_of_subset_of_card_le
          (insert_subset (mem_filter.mp he1').2 (singleton_subset_iff.mpr hw1))
          (by rw [card_pair hwu.symm, (mem_filter.mp (mem_filter.mp he1').1).2])).symm
        have h2eq : e2 = {u, w} := (eq_of_subset_of_card_le
          (insert_subset (mem_filter.mp he2').2 (singleton_subset_iff.mpr hw2))
          (by rw [card_pair hwu.symm, (mem_filter.mp (mem_filter.mp he2').1).2])).symm
        exact h1eq.trans h2eq.symm
    have hsplit : ((G2.filter fun e => u ∈ e).filter fun e => e ⊆ V5).card +
        ((G2.filter fun e => u ∈ e).filter fun e => ¬ (e ⊆ V5)).card = 8 := by
      rw [card_filter_add_card_filter_not, hdeg8]
    have hEqG5 : (G5.filter fun e => u ∈ e) = ((G2.filter fun e => u ∈ e).filter fun e => e ⊆ V5) := by
      ext e; simp only [G5, mem_filter]; tauto
    rw [hEqG5]; omega
  obtain ⟨M5, hM5_sub, hM5_disj, hM5_cov⟩ := ore_matching_10 V5 U5 hV5_card
    (sdiff_subset_sdiff (subset_univ _) Subset.rfl) G5
    (fun e he => ⟨(mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩) hG5_deg
  have hM5_sub_G2 : M5 ⊆ G2 := fun e he => (mem_filter.mp (hM5_sub he)).1
  have hM5_disj_S5 : ∀ e ∈ M5, Disjoint e (S (σ 5)) := fun e he =>
    disjoint_left.mpr fun x hxe hx5 => (mem_sdiff.mp ((mem_filter.mp (hM5_sub he)).2 hxe)).2 hx5
  -- Step 2: Build N0_6 (0, 1, or 2 P-Q edges in Color σ 6 touching u6_set ⊆ (S (σ 5) ∩ P) \ S (σ 6))
  have hex_N06 : ∃ (N0_6 : Finset (Finset (Fin 13))) (u6_set : Finset (Fin 13)),
      N0_6 ⊆ G2 ∧
      (∀ e1 ∈ N0_6, ∀ e2 ∈ N0_6, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ e ∈ N0_6, Disjoint e (S (σ 6))) ∧
      u6_set ⊆ (S (σ 5) ∩ P) \ S (σ 6) ∧
      (∀ e ∈ N0_6, e ⊆ u6_set ∪ Q) ∧
      (∀ e ∈ N0_6, (e ∩ Q).Nonempty) ∧
      (∀ u ∈ u6_set, ∃ e ∈ N0_6, u ∈ e) ∧
      6 ≤ (U5.filter fun u => ∃ e ∈ M5, u ∈ e).card + u6_set.card := by
    by_cases hw5_1 : (S (σ 5) ∩ P).card ≤ 1
    · refine ⟨∅, ∅, empty_subset _, by simp, by simp, empty_subset _, by simp, by simp, by simp, ?_⟩
      omega
    · have hw5_le3 : (S (σ 5) ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hS5_card)
      -- Helper: for u ∈ S(σ 5) ∩ P, how many Q-neighbors in G2 does u have?
      have hQ_nbrs : ∀ u ∈ S (σ 5) ∩ P,
          (Q.filter fun q => {u, q} ∈ G2).card ≥ 5 - (3 - (S (σ 5) ∩ P).card) - 2 := by
        intro u hu
        obtain ⟨hu5, huP⟩ := mem_inter.mp hu
        have huA5 : u ∈ A5.1 := hA5eq ▸ hu5
        have hdu : d3 u = 2 := hdP2 u huP
        -- The 2 triples through u are A5 and one other triple B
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
        have hA5Q : (A5.1 ∩ Q).card = 3 - (S (σ 5) ∩ P).card := by
          have h := card_union_of_disjoint (s := A5.1 ∩ P) (t := A5.1 ∩ Q)
            (hPQ_disj.mono inter_subset_right inter_subset_right)
          rw [← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 A5.1 A5.2] at h
          rw [hA5eq]; omega
        have hBQ : (B ∩ Q).card ≤ 2 := by
          have hsub : B ∩ Q ⊆ B.erase u := fun x hx =>
            mem_erase.mpr ⟨fun h => disjoint_left.mp hPQ_disj huP (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem huB, h3_L3 B hBL3])
        have hbad_le : (Q.filter fun q => {u, q} ∉ G2).card ≤ (3 - (S (σ 5) ∩ P).card) + 2 :=
          (card_le_card hbad_sub).trans ((card_union_le _ _).trans (by omega))
        have hsp := card_filter_add_card_filter_not (s := Q) (p := fun q => {u, q} ∈ G2)
        rw [hQ5] at hsp; omega
      by_cases hw5_2 : (S (σ 5) ∩ P).card = 2
      · have hdiff_pos : 0 < ((S (σ 5) ∩ P) \ S (σ 6)).card := by
          have h := card_sdiff_add_card_inter (S (σ 5) ∩ P) (S (σ 6))
          have hle : ((S (σ 5) ∩ P) ∩ S (σ 6)).card ≤ 1 :=
            (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩).trans hS56_le1
          omega
        obtain ⟨u1, hu1⟩ := card_pos.mp hdiff_pos
        obtain ⟨hu1_5P, hu1_not6⟩ := mem_sdiff.mp hu1
        have hQ_not6 : (Q \ S (σ 6)).card ≥ 4 := by
          have hS6Q : (S (σ 6) ∩ Q).card ≤ 1 := by
            have h := card_union_of_disjoint (s := S (σ 6) ∩ P) (t := S (σ 6) ∩ Q)
              (hPQ_disj.mono inter_subset_right inter_subset_right)
            rw [← inter_union_distrib_left, hPQ_union, inter_univ, hS6_card] at h; omega
          have h := card_sdiff_add_card_inter Q (S (σ 6))
          rw [inter_comm, hQ5] at h; omega
        have hgood_pos : 0 < ((Q \ S (σ 6)).filter fun q => {u1, q} ∈ G2).card := by
          have h1 := hQ_nbrs u1 hu1_5P
          have hsub : (Q.filter fun q => {u1, q} ∈ G2) ⊆
              ((Q \ S (σ 6)).filter fun q => {u1, q} ∈ G2) ∪ (S (σ 6) ∩ Q) := by
            intro q hq; obtain ⟨hqQ, hg⟩ := mem_filter.mp hq
            by_cases h6 : q ∈ S (σ 6)
            · exact mem_union_right _ (mem_inter.mpr ⟨h6, hqQ⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqQ, h6⟩, hg⟩)
          have hS6Q : (S (σ 6) ∩ Q).card ≤ 1 := by
            have h := card_union_of_disjoint (s := S (σ 6) ∩ P) (t := S (σ 6) ∩ Q)
              (hPQ_disj.mono inter_subset_right inter_subset_right)
            rw [← inter_union_distrib_left, hPQ_union, inter_univ, hS6_card] at h; omega
          have hle := (card_le_card hsub).trans (card_union_le _ _); omega
        obtain ⟨z1, hz1⟩ := card_pos.mp hgood_pos
        obtain ⟨hz1_Q6, hz1_G2⟩ := mem_filter.mp hz1
        obtain ⟨hz1Q, hz1_not6⟩ := mem_sdiff.mp hz1_Q6
        refine ⟨{{u1, z1}}, {u1}, singleton_subset_iff.mpr hz1_G2, by simp, ?_,
          singleton_subset_iff.mpr hu1, ?_, ?_, ?_, ?_⟩
        · intro e he; rw [mem_singleton.mp he]
          refine disjoint_left.mpr fun x hx h6 => ?_
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact hu1_not6 h6; exact hz1_not6 h6
        · intro e he; rw [mem_singleton.mp he]
          exact insert_subset (mem_union_left _ (mem_singleton_self _)) (singleton_subset_iff.mpr (mem_union_right _ hz1Q))
        · intro e he; rw [mem_singleton.mp he]
          exact ⟨z1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz1Q⟩⟩
        · intro u hu; rw [mem_singleton.mp hu]; exact ⟨{u1, z1}, mem_singleton_self _, mem_insert_self _ _⟩
        · rw [card_singleton]; omega
      · have hw5_3 : (S (σ 5) ∩ P).card = 3 := by omega
        have hw6_3 : (S (σ 6) ∩ P).card = 3 := by
          have hle : (S (σ 6) ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq hS6_card)
          omega
        have hS6Q0 : Disjoint (S (σ 6)) Q := by
          have h := card_union_of_disjoint (s := S (σ 6) ∩ P) (t := S (σ 6) ∩ Q)
            (hPQ_disj.mono inter_subset_right inter_subset_right)
          rw [← inter_union_distrib_left, hPQ_union, inter_univ, hS6_card, hw6_3] at h
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
        have hdiff_ge2 : 2 ≤ ((S (σ 5) ∩ P) \ S (σ 6)).card := by
          have h := card_sdiff_add_card_inter (S (σ 5) ∩ P) (S (σ 6))
          have hle : ((S (σ 5) ∩ P) ∩ S (σ 6)).card ≤ 1 :=
            (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩).trans hS56_le1
          omega
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < ((S (σ 5) ∩ P) \ S (σ 6)).card)
        obtain ⟨hu1_5P, hu1_not6⟩ := mem_sdiff.mp hu1
        obtain ⟨hu2_5P, hu2_not6⟩ := mem_sdiff.mp hu2
        have hq1_ge3 := hQ_nbrs u1 hu1_5P
        have hq2_ge3 := hQ_nbrs u2 hu2_5P
        obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (Q.filter fun q => {u1, q} ∈ G2).card)
        obtain ⟨hz1Q, hz1_G2⟩ := mem_filter.mp hz1
        obtain ⟨z2, hz2⟩ := card_pos.mp (by
          by_cases hmem : z1 ∈ Q.filter fun q => {u2, q} ∈ G2
          · rw [card_erase_of_mem hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega :
          0 < ((Q.filter fun q => {u2, q} ∈ G2).erase z1).card)
        obtain ⟨hz21, hz2'⟩ := mem_erase.mp hz2
        obtain ⟨hz2Q, hz2_G2⟩ := mem_filter.mp hz2'
        have hdisj12 : Disjoint ({u1, z1} : Finset (Fin 13)) {u2, z2} := by
          refine disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact hu12 h
          · exact disjoint_left.mp hPQ_disj (mem_inter.mp hu1_5P).2 (h ▸ hz2Q)
          · exact disjoint_right.mp hPQ_disj hz1Q (h ▸ (mem_inter.mp hu2_5P).2)
          · exact hz21.symm h
        refine ⟨{{u1, z1}, {u2, z2}}, {u1, u2}, insert_subset hz1_G2 (singleton_subset_iff.mpr hz2_G2),
          ?_, ?_, insert_subset hu1 (singleton_subset_iff.mpr hu2), ?_, ?_, ?_, ?_⟩
        · intro e1 he1 e2 he2 hne
          simp only [mem_insert, mem_singleton] at he1 he2
          rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj12
          · exact hdisj12.symm
          · exact absurd rfl hne
        · intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · refine disjoint_left.mpr fun x hx h6 => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hu1_not6 h6; exact disjoint_left.mp hS6Q0 h6 hz1Q
          · refine disjoint_left.mpr fun x hx h6 => ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hu2_not6 h6; exact disjoint_left.mp hS6Q0 h6 hz2Q
        · intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact insert_subset (mem_union_left _ (mem_insert_self _ _)) (singleton_subset_iff.mpr (mem_union_right _ hz1Q))
          · exact insert_subset (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) (singleton_subset_iff.mpr (mem_union_right _ hz2Q))
        · intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact ⟨z1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz1Q⟩⟩
          · exact ⟨z2, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hz2Q⟩⟩
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with hu1' | hu2'
          · rw [hu1']; exact ⟨{u1, z1}, mem_insert_self _ _, mem_insert_self _ _⟩
          · rw [hu2']; exact ⟨{u2, z2}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
        · rw [card_pair hu12]; omega
  obtain ⟨N0_6, u6_set, hN06_G2, hN06_disj, hN06_S6, hu6_sub, hN06_end, hN06_Q, hu6_cov, hcov6⟩ := hex_N06
  -- Step 3: Prove Chvatal's conditions on H = G2[P] \ M5 (on Fin 8)
  let eP : Fin 8 ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP8])).symm
  let adjH : Fin 8 → Fin 8 → Prop := fun i j => i ≠ j ∧ {(eP i).1, (eP j).1} ∈ G2 ∧ {(eP i).1, (eP j).1} ∉ M5
  have hH_sym : ∀ i j, adjH i j → adjH j i := fun i j ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, by rwa [pair_comm], by rwa [pair_comm]⟩
  have hH_irr : ∀ i, ¬ adjH i i := fun i ⟨h, _, _⟩ => h rfl
  -- Bound missing P-pairs: ∑_{t ∈ L3} C(|t ∩ P|, 2) ≤ 6!
  have hqpb_le10 : ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ 10 := by
    let f : Finset (Fin 13) → Finset (Finset (Fin 13)) := fun t => (t ∩ Q).powersetCard 2
    have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint f := by
      intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨hsub1, hc1⟩ := mem_powersetCard.mp he1
      obtain ⟨hsub2, _⟩ := mem_powersetCard.mp he2
      have hle := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne
      have h2 := card_le_card (subset_inter (hsub1.trans inter_subset_left) (hsub2.trans inter_subset_left))
      omega
    have hsub : L3.biUnion f ⊆ Q.powersetCard 2 := by
      intro e he; obtain ⟨t, _, het⟩ := mem_biUnion.mp he
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp het
      exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right, hc⟩
    have hcard := card_le_card hsub
    rw [card_biUnion hdisj, card_powersetCard, hQ5] at hcard
    have hch : ∀ t ∈ L3, (f t).card = (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := fun t _ => by
      dsimp only [f]; rw [card_powersetCard, Nat.choose_two_right]
    rw [sum_congr rfl hch] at hcard
    have h5c2 : Nat.choose 5 2 = 10 := by decide
    omega
  have hsum_tQ : ∑ t ∈ L3, (t ∩ Q).card = 20 := by
    have h1 : ∑ t ∈ L3, (t ∩ Q).card = ∑ q ∈ Q, d3 q := by
      dsimp only [d3]; simp_rw [card_eq_sum_ones, sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; congr 1; ext q; simp [and_comm]
    rw [h1, sum_congr rfl hdQ4, sum_const, smul_eq_mul, hQ5]
  have hsum_pPairs_le6 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 ≤ 6 := by
    have hpt : ∀ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 + 2 * (t ∩ Q).card =
        (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 + 3 := by
      intro t ht
      have hsp : (t ∩ P).card + (t ∩ Q).card = 3 := by
        rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hPQ_union, inter_univ, h3_L3 t ht]
      have h3 : (t ∩ P).card ≤ 3 := by omega
      have hq : (t ∩ Q).card = 3 - (t ∩ P).card := by omega
      rw [hq]
      have hfin : ∀ p : Fin 4, p.1 * (p.1 - 1) / 2 + 2 * (3 - p.1) = (3 - p.1) * (3 - p.1 - 1) / 2 + 3 := by decide
      exact hfin ⟨(t ∩ P).card, by omega⟩
    have hsum := sum_congr rfl hpt
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, h12, hsum_tQ] at hsum
    omega
  -- Define non_P(v) = #{u ∈ P \ {v} : ∃ t ∈ L3, v ∈ t ∧ u ∈ t}
  let nonP (v : Fin 13) : ℕ := (P.filter fun u => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t).card
  have hnonP_eq : ∀ v ∈ P, nonP v = ∑ t ∈ L3.filter (fun t => v ∈ t), ((t ∩ P).card - 1) := by
    intro v hvP
    let Ts := L3.filter fun t => v ∈ t
    have hEq : (P.filter fun u => u ≠ v ∧ ∃ t ∈ L3, v ∈ t ∧ u ∈ t) =
        Ts.biUnion (fun t => (t ∩ P).erase v) := by
      ext u; simp only [mem_filter, mem_biUnion, Ts, mem_erase, mem_inter]
      constructor
      · rintro ⟨huP, huv, t, htL3, hvt, hut⟩; exact ⟨t, ⟨htL3, hvt⟩, huv, hut, huP⟩
      · rintro ⟨t, ⟨htL3, hvt⟩, huv, hut, huP⟩; exact ⟨huP, huv, t, htL3, hvt, hut⟩
    dsimp only [nonP]; rw [hEq, card_biUnion]
    · refine sum_congr rfl fun t ht => ?_
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp ht).2, hvP⟩)]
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
  have hsum_nonP : ∑ v ∈ P, nonP v ≤ 12 := by
    have h1 : ∑ v ∈ P, nonP v = ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) := by
      rw [sum_congr rfl hnonP_eq]
      simp_rw [sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 1; congr 1; ext v; simp [mem_inter, and_comm]
    have h2 : ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) =
        2 * ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      rw [mul_sum]; refine sum_congr rfl fun t ht => ?_
      have hle : (t ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (h3_L3 t ht))
      have hfin : ∀ p : Fin 4, p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by decide
      exact hfin ⟨(t ∩ P).card, by omega⟩
    rw [h1, h2]; omega
  -- Lower bound deg_H(i) ≥ 6 - nonP(eP i)
  have hdegH_lb : ∀ i : Fin 8, 6 - nonP (eP i).1 ≤ (univ.filter fun j : Fin 8 => adjH i j).card := by
    intro i
    let v := (eP i).1
    have hG2P : (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ G2).card = 7 - nonP v := by
      have hdisj : Disjoint (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ G2)
          (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∉ G2) :=
        disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
      have hun : (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ G2) ∪
          (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∉ G2) = univ.erase i := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hne; by_cases h : {v, (eP j).1} ∈ G2; exact Or.inl ⟨hne, h⟩; exact Or.inr ⟨hne, h⟩
      have hcu := card_union_of_disjoint hdisj
      rw [hun, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcu
      have hnon_eq : (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∉ G2).card = nonP v := by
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
      omega
    have hM5_le1 : (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ M5).card ≤ 1 := by
      refine card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
      obtain ⟨_, hj1i, h1M⟩ := mem_filter.mp hj1
      obtain ⟨_, hj2i, h2M⟩ := mem_filter.mp hj2
      by_contra hne
      have he_ne : ({v, (eP j1).1} : Finset (Fin 13)) ≠ {v, (eP j2).1} := by
        intro heq
        have h1in : (eP j1).1 ∈ ({v, (eP j2).1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at h1in
        rcases h1in with h | h
        · exact hj1i (eP.injective (Subtype.ext h))
        · exact hne (eP.injective (Subtype.ext h))
      exact disjoint_left.mp (hM5_disj _ h1M _ h2M he_ne) (mem_insert_self _ _) (mem_insert_self _ _)
    have hsub : (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ G2) ⊆
        (univ.filter fun j : Fin 8 => adjH i j) ∪ (univ.filter fun j : Fin 8 => j ≠ i ∧ {v, (eP j).1} ∈ M5) := by
      intro j hj
      obtain ⟨_, hji, hG⟩ := mem_filter.mp hj
      by_cases hM : {v, (eP j).1} ∈ M5
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hji, hM⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hji.symm, hG, hM⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    change 6 - nonP v ≤ (univ.filter fun j : Fin 8 => adjH i j).card; omega
  -- Chvatal conditions 1, 2, 3!
  have hH_min2 : ∀ i : Fin 8, 2 ≤ (univ.filter fun j : Fin 8 => adjH i j).card := fun i => by
    have := hdegH_lb i; have := hnonP_le4 (eP i).1 (eP i).2; omega
  let Ptri := L3.filter fun t => t ⊆ P
  have hPtri_le2 : Ptri.card ≤ 2 := by
    have hsub : Ptri ⊆ L3 := filter_subset _ _
    have h3le : 3 * Ptri.card ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := by
      calc 3 * Ptri.card = ∑ _t ∈ Ptri, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ t ∈ Ptri, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_congr rfl fun t ht => by
            rw [inter_eq_left.mpr (mem_filter.mp ht).2, h3_L3 t (mem_filter.mp ht).1]
        _ ≤ ∑ t ∈ L3, (t ∩ P).card * ((t ∩ P).card - 1) / 2 := sum_le_sum_of_subset hsub
    omega
  have hH_cnt2 : (univ.filter fun i : Fin 8 => (univ.filter fun j : Fin 8 => adjH i j).card ≤ 2).card ≤ 1 := by
    refine card_le_one.mpr fun i1 hi1 i2 hi2 => ?_
    have hn4 : ∀ i : Fin 8, (univ.filter fun j : Fin 8 => adjH i j).card ≤ 2 → nonP (eP i).1 = 4 := by
      intro i hi; have := hdegH_lb i; have := hnonP_le4 (eP i).1 (eP i).2; omega
    have hboth_Ptri : ∀ i : Fin 8, nonP (eP i).1 = 4 → ∀ t ∈ L3.filter (fun t => (eP i).1 ∈ t), t ∈ Ptri := by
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
  have hH_cnt3 : 3 ≤ (univ.filter fun i : Fin 8 => (univ.filter fun j : Fin 8 => adjH i j).card ≤ 3).card →
      (univ.filter fun i : Fin 8 => (univ.filter fun j : Fin 8 => adjH i j).card ≤ 4).card ≤ 4 := by
    intro h3
    -- Every i with deg_H i ≤ 3 has nonP ≥ 3, and there are ≥ 3 such i -> their sum of nonP is ≥ 9!
    -- Every other i with deg_H i ≤ 4 has nonP ≥ 2 -> at most (12 - 9) / 2 = 1 such i!
    let S3 := univ.filter fun i : Fin 8 => 3 ≤ nonP (eP i).1
    let S2 := univ.filter fun i : Fin 8 => nonP (eP i).1 = 2
    have hS3_ge3 : 3 ≤ S3.card := by
      refine h3.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have := hdegH_lb i; have := (mem_filter.mp hi).2; omega
    have hS32_disj : Disjoint S3 S2 := disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hsum_P_fin8 : ∑ i : Fin 8, nonP (eP i).1 ≤ 12 := by
      have hbij : ∑ i : Fin 8, nonP (eP i).1 = ∑ v ∈ P, nonP v := by
        refine sum_bij (fun i _ => (eP i).1) (fun i _ => (eP i).2) (fun _ _ _ _ h => eP.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
        intro v hv; exact ⟨eP.symm ⟨v, hv⟩, mem_univ _, by simp⟩
      rw [hbij]; exact hsum_nonP
    have hcard_bound : 3 * S3.card + 2 * S2.card ≤ 12 := by
      have h1 : 3 * S3.card ≤ ∑ i ∈ S3, nonP (eP i).1 := by
        calc 3 * S3.card = ∑ _i ∈ S3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ S3, nonP (eP i).1 := sum_le_sum fun i hi => (mem_filter.mp hi).2
      have h2 : 2 * S2.card = ∑ i ∈ S2, nonP (eP i).1 := by
        rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, smul_eq_mul, mul_comm]
      have h3' : ∑ i ∈ S3 ∪ S2, nonP (eP i).1 ≤ ∑ i : Fin 8, nonP (eP i).1 :=
        sum_le_sum_of_subset (subset_univ _)
      rw [sum_union hS32_disj] at h3'; omega
    have hsub4 : (univ.filter fun i : Fin 8 => (univ.filter fun j : Fin 8 => adjH i j).card ≤ 4) ⊆ S3 ∪ S2 := by
      intro i hi
      have hge2 : 2 ≤ nonP (eP i).1 := by have := hdegH_lb i; have := (mem_filter.mp hi).2; omega
      by_cases h : 3 ≤ nonP (eP i).1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hle := card_le_card hsub4
    rw [card_union_of_disjoint hS32_disj] at hle
    -- Notice 3*S3 + 2*S2 ≤ 12 and S3 ≥ 3 => (S3 = 3 ∧ S2 ≤ 1) ∨ (S3 = 4 ∧ S2 = 0) => S3 + S2 ≤ 4!!
    omega
  -- Wait: notice we didn't even need hPtri_ne2 or hPtri_ne0 at all!!
  -- Look at the last 18 lines above: 3 * S3.card + 2 * S2.card ≤ 12 with S3.card ≥ 3 ALREADY IMPLIES S3.card + S2.card ≤ 4!!
  -- Step 4: Obtain Hamiltonian cycle C_8 in G2[P] \ M5!
  obtain ⟨cyc, hcyc⟩ := chvatal_ham_cycle_fin8 adjH hH_sym hH_irr
    (by convert hH_min2) (by convert hH_cnt2) (by convert hH_cnt3)
  -- Step 5: 2-list-edge-color C_8 into Fin 7 \ {σ 5}, avoiding σ 6 on u6_set!
  let cycV (i : Fin 8) : Fin 13 := (eP (cyc i)).1
  let cycNxt (i : Fin 8) : Fin 8 := ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩
  let cycE (i : Fin 8) : Finset (Fin 13) := {cycV i, cycV (cycNxt i)}
  let colList (i : Fin 8) : Finset (Fin 7) :=
    univ.filter fun c : Fin 7 =>
      c ≠ σ 5 ∧ cycV i ∉ S c ∧ cycV (cycNxt i) ∉ S c ∧ (c = σ 6 → cycV i ∉ u6_set ∧ cycV (cycNxt i) ∉ u6_set)
  have hv_colors_card : ∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ S c).card = 2 := by
    intro v hvP
    have hbij : (univ.filter fun c : Fin 7 => v ∈ S c).card = d3 v := by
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
    rw [hbij, hdP2 v hvP]
  have hL_ge2 : ∀ i : Fin 8, 2 ≤ (colList i).card := by
    intro i
    let forb (v : Fin 13) : Finset (Fin 7) :=
      if v ∈ u6_set then insert (σ 6) ((univ.filter fun c : Fin 7 => v ∈ S c).erase (σ 5))
      else univ.filter fun c : Fin 7 => v ∈ S c
    have hforb_le2 : ∀ v ∈ P, (forb v).card ≤ 2 := by
      intro v hvP; dsimp only [forb]
      by_cases hu6 : v ∈ u6_set
      · rw [if_pos hu6]
        have hv5 : σ 5 ∈ univ.filter fun c : Fin 7 => v ∈ S c :=
          mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_sdiff.mp (hu6_sub hu6)).1).1⟩
        have her : ((univ.filter fun c : Fin 7 => v ∈ S c).erase (σ 5)).card = 1 := by
          rw [card_erase_of_mem hv5, hv_colors_card v hvP]
        exact (card_insert_le _ _).trans (by omega)
      · rw [if_neg hu6, hv_colors_card v hvP]
    have hsub : univ \ (insert (σ 5) (forb (cycV i) ∪ forb (cycV (cycNxt i)))) ⊆ colList i := by
      intro c hc
      have hnot := (mem_sdiff.mp hc).2
      rw [mem_insert, mem_union] at hnot; push Not at hnot
      obtain ⟨hc5, hni, hnn⟩ := hnot
      refine mem_filter.mpr ⟨mem_univ _, hc5, ?_, ?_, ?_⟩
      · intro hSi
        apply hni; dsimp only [forb]; split_ifs with hu6
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hSi⟩⟩)
        · exact mem_filter.mpr ⟨mem_univ _, hSi⟩
      · intro hSn
        apply hnn; dsimp only [forb]; split_ifs with hu6
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hc5, mem_filter.mpr ⟨mem_univ _, hSn⟩⟩)
        · exact mem_filter.mpr ⟨mem_univ _, hSn⟩
      · rintro rfl; constructor
        · intro hu6; apply hni; dsimp only [forb]; rw [if_pos hu6]; exact mem_insert_self _ _
        · intro hu6; apply hnn; dsimp only [forb]; rw [if_pos hu6]; exact mem_insert_self _ _
    have hforb_card : (insert (σ 5) (forb (cycV i) ∪ forb (cycV (cycNxt i)))).card ≤ 5 := by
      have h1 := card_insert_le (σ 5) (forb (cycV i) ∪ forb (cycV (cycNxt i)))
      have h2 := card_union_le (forb (cycV i)) (forb (cycV (cycNxt i)))
      have h3 := hforb_le2 (cycV i) (eP (cyc i)).2
      have h4 := hforb_le2 (cycV (cycNxt i)) (eP (cyc (cycNxt i))).2
      omega
    have hle := card_le_card hsub
    have hsd := card_sdiff_add_card_inter (univ : Finset (Fin 7)) (insert (σ 5) (forb (cycV i) ∪ forb (cycV (cycNxt i))))
    rw [univ_inter, card_univ, Fintype.card_fin] at hsd; omega
  obtain ⟨col, hcol_mem, hcol_adj⟩ := list_color_even_cycle8 colList hL_ge2
  -- Step 6: Assemble the matching family N : Fin 7 → Finset (Finset (Fin 13))
  let cycEdges (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (univ.filter fun i : Fin 8 => col i = c).image cycE
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if c = σ 5 then M5
    else if c = σ 6 then N0_6 ∪ cycEdges c
    else cycEdges c
  -- Cycle edges are distinct and pairwise disjoint when same color!
  have hcycE_ne_v : ∀ i : Fin 8, cycV i ≠ cycV (cycNxt i) := fun i h => by
    have := cyc.injective (eP.injective (Subtype.ext h))
    have hv := congrArg Fin.val this; dsimp [cycNxt] at hv; omega
  have hcycE_G2 : ∀ i : Fin 8, cycE i ∈ G2 := fun i => (hcyc i).2.1
  have hcycE_notM5 : ∀ i : Fin 8, cycE i ∉ M5 := fun i => (hcyc i).2.2
  have hcycE_inj : Function.Injective cycE := by
    intro i j heq
    have hi_in : cycV i ∈ cycE j := heq ▸ mem_insert_self _ _
    have hn_in : cycV (cycNxt i) ∈ cycE j := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cycE, mem_insert, mem_singleton] at hi_in hn_in
    have hinj : ∀ a b : Fin 8, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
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
    have hinj : ∀ a b : Fin 8, cycV a = cycV b → a = b := fun a b h => cyc.injective (eP.injective (Subtype.ext h))
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hi12 (hinj i1 i2 h)
    · exact hnot_nxt2 (hinj (cycNxt i2) i1 h.symm)
    · exact hnot_nxt1 (hinj (cycNxt i1) i2 h)
    · have ha := congrArg Fin.val (hinj (cycNxt i1) (cycNxt i2) h); dsimp [cycNxt] at ha
      exact hi12 (Fin.ext (by omega))
  -- Apply hno to (7, c3, N)!
  refine hno ⟨7, c3, N, hc3, ?_, ?_, ?_, ?_⟩
  · -- Matching in each color c
    intro c e1 he1 e2 he2 hne
    dsimp only [N] at he1 he2
    split_ifs at he1 he2 with h5 h6
    · exact hM5_disj e1 he1 e2 he2 hne
    · rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
      · exact hN06_disj e1 h1 e2 h2 hne
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
        have hc : col i = σ 6 := h6 ▸ (mem_filter.mp hi).2
        have hnotu6 := (mem_filter.mp (hcol_mem i)).2.2.2.2 hc
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have hx_u6Q := hN06_end e1 h1 hx1
        simp only [cycE, mem_insert, mem_singleton] at hx2
        rcases mem_union.mp hx_u6Q with hxu6 | hxQ
        · rcases hx2 with rfl | rfl; exact hnotu6.1 hxu6; exact hnotu6.2 hxu6
        · rcases hx2 with rfl | rfl
          · exact disjoint_left.mp hPQ_disj (eP (cyc i)).2 hxQ
          · exact disjoint_left.mp hPQ_disj (eP (cyc (cycNxt i))).2 hxQ
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        have hc : col i = σ 6 := h6 ▸ (mem_filter.mp hi).2
        have hnotu6 := (mem_filter.mp (hcol_mem i)).2.2.2.2 hc
        refine disjoint_left.mpr fun x hx1 hx2 => ?_
        have hx_u6Q := hN06_end e2 h2 hx2
        simp only [cycE, mem_insert, mem_singleton] at hx1
        rcases mem_union.mp hx_u6Q with hxu6 | hxQ
        · rcases hx1 with rfl | rfl; exact hnotu6.1 hxu6; exact hnotu6.2 hxu6
        · rcases hx1 with rfl | rfl
          · exact disjoint_left.mp hPQ_disj (eP (cyc i)).2 hxQ
          · exact disjoint_left.mp hPQ_disj (eP (cyc (cycNxt i))).2 hxQ
      · exact hcycEdges_disj c e1 h1 e2 h2 hne
    · exact hcycEdges_disj c e1 he1 e2 he2 hne
  · -- Disjointness from triples A ∈ L3 of color c3 A
    intro A e he
    have hAS : A.1 ⊆ S (c3 A) := fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
    refine Disjoint.mono_left hAS ?_
    have he_disj : Disjoint (S (c3 A)) e := by
      dsimp only [N] at he
      split_ifs at he with h5 h6
      · rw [h5]; exact (hM5_disj_S5 e he).symm
      · rcases mem_union.mp he with h | h
        · rw [h6]; exact (hN06_S6 e h).symm
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
          have hcm := (mem_filter.mp (hcol_mem i)).2
          rw [(mem_filter.mp hi).2] at hcm
          refine disjoint_right.mpr fun x hx hS' => ?_
          simp only [cycE, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl; exact hcm.2.1 hS'; exact hcm.2.2.1 hS'
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
        have hcm := (mem_filter.mp (hcol_mem i)).2
        rw [(mem_filter.mp hi).2] at hcm
        refine disjoint_right.mpr fun x hx hS' => ?_
        simp only [cycE, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hcm.2.1 hS'; exact hcm.2.2.1 hS'
    exact he_disj
  · -- Degree ≤ 13 at every v ∈ Fin 13!
    intro v
    have hM2_sub : (M.filter fun e => e.card = 2 ∧ v ∈ e) ⊆ G2.filter fun e => v ∈ e :=
      fun e he => mem_filter.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2.1⟩, (mem_filter.mp he).2.2⟩
    by_cases hvP : v ∈ P
    · -- v ∈ P: v has 2 cycle edges in univ.biUnion N!
      let j := cyc.symm (eP.symm ⟨v, hvP⟩)
      have hjv : cycV j = v := by dsimp [cycV, j]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let jprev : Fin 8 := ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by decide)⟩
      have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
      have he1_in : cycE j ∈ univ.biUnion N := by
        refine mem_biUnion.mpr ⟨col j, mem_univ _, ?_⟩
        dsimp only [N]; have hne5 := (mem_filter.mp (hcol_mem j)).2.1
        rw [if_neg hne5]; split_ifs
        · exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        · exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have he2_in : cycE jprev ∈ univ.biUnion N := by
        refine mem_biUnion.mpr ⟨col jprev, mem_univ _, ?_⟩
        dsimp only [N]; have hne5 := (mem_filter.mp (hcol_mem jprev)).2.1
        rw [if_neg hne5]; split_ifs
        · exact mem_union_right _ (mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        · exact mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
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
    · -- v ∈ Q: d3 v = 4, so deg_{G2}(v) = 4, 7 + 4 = 11 ≤ 13!
      have hvQ : v ∈ Q := (mem_union.mp (hPQ_union.symm ▸ mem_univ v)).resolve_left hvP
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 :=
        (card_le_card (sdiff_subset.trans hM2_sub)).trans (by rw [hG2_deg v, hdQ4 v hvQ])
      omega
  · -- Tight set B has size ≤ 2, so every nonempty B' ⊆ B has a vertex of degree ≤ 1 in B'!
    intro B hB_sub hB_ne
    have hB_card_le2 : B.card ≤ 2 := by
      let CovP := (U5.filter fun u => ∃ e ∈ M5, u ∈ e) ∪ u6_set
      have hCovP_disj : Disjoint (U5.filter fun u => ∃ e ∈ M5, u ∈ e) u6_set :=
        disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_inter.mp (mem_sdiff.mp (hu6_sub h2)).1).1
      have hCovP_card : 6 ≤ CovP.card := by rw [card_union_of_disjoint hCovP_disj]; exact hcov6
      have hCovP_subP : CovP ⊆ P := union_subset ((filter_subset _ _).trans sdiff_subset)
        (fun x hx => (mem_inter.mp (mem_sdiff.mp (hu6_sub hx)).1).2)
      have hB_sub_rem : B ⊆ P \ CovP := by
        intro v hvB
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
        refine mem_sdiff.mpr ⟨hvP, ?_⟩
        intro hvCov
        -- v ∈ CovP has a 3rd edge in univ.biUnion N (either in M5 or in N0_6, distinct from its 2 cycle edges!)
        let j := cyc.symm (eP.symm ⟨v, hvP⟩)
        have hjv : cycV j = v := by dsimp [cycV, j]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        let jprev : Fin 8 := ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by decide)⟩
        have hjprev_nxt : cycNxt jprev = j := Fin.ext (by dsimp [cycNxt, jprev]; omega)
        have he1_in : cycE j ∈ univ.biUnion N := by
          refine mem_biUnion.mpr ⟨col j, mem_univ _, ?_⟩
          dsimp only [N]; rw [if_neg (mem_filter.mp (hcol_mem j)).2.1]; split_ifs
          · exact mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          · exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have he2_in : cycE jprev ∈ univ.biUnion N := by
          refine mem_biUnion.mpr ⟨col jprev, mem_univ _, ?_⟩
          dsimp only [N]; rw [if_neg (mem_filter.mp (hcol_mem jprev)).2.1]; split_ifs
          · exact mem_union_right _ (mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          · exact mem_image.mpr ⟨jprev, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        have he12_ne : cycE j ≠ cycE jprev := fun h => by
          have := congrArg Fin.val (hcycE_inj h); dsimp [jprev] at this; omega
        have hex3 : ∃ e3 ∈ (G2.filter fun e => v ∈ e) ∩ univ.biUnion N, e3 ≠ cycE j ∧ e3 ≠ cycE jprev := by
          rcases mem_union.mp hvCov with hM5v | hu6v
          · obtain ⟨e3, he3M5, hve3⟩ := (mem_filter.mp hM5v).2
            refine ⟨e3, mem_inter.mpr ⟨mem_filter.mpr ⟨hM5_sub_G2 he3M5, hve3⟩,
              mem_biUnion.mpr ⟨σ 5, mem_univ _, by dsimp only [N]; rw [if_pos rfl]; exact he3M5⟩⟩,
              fun h => hcycE_notM5 j (h ▸ he3M5), fun h => hcycE_notM5 jprev (h ▸ he3M5)⟩
          · obtain ⟨e3, he3N6, hve3⟩ := hu6_cov v hu6v
            have hne_cyc : ∀ i : Fin 8, e3 ≠ cycE i := fun i heq => by
              obtain ⟨z, hz⟩ := hN06_Q e3 he3N6
              obtain ⟨hze3, hzQ⟩ := mem_inter.mp hz
              have hsub_P : cycE i ⊆ P := insert_subset (eP (cyc i)).2 (singleton_subset_iff.mpr (eP (cyc (cycNxt i))).2)
              exact disjoint_left.mp hPQ_disj (hsub_P (heq ▸ hze3)) hzQ
            have h5ne6 : σ 6 ≠ σ 5 := fun h => absurd (hσ_inj h) (by decide)
            refine ⟨e3, mem_inter.mpr ⟨mem_filter.mpr ⟨hN06_G2 he3N6, hve3⟩,
              mem_biUnion.mpr ⟨σ 6, mem_univ _, by dsimp only [N]; rw [if_neg h5ne6, if_pos rfl]; exact mem_union_left _ he3N6⟩⟩,
              hne_cyc j, hne_cyc jprev⟩
        obtain ⟨e3, he3, h31, h32⟩ := hex3
        have h3sub : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))) ⊆
            (G2.filter fun e => v ∈ e) ∩ univ.biUnion N := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact he3
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 j, hjv ▸ mem_insert_self _ _⟩, he1_in⟩
          · exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcycE_G2 jprev, by dsimp only [cycE]; rw [hjprev_nxt, hjv]; exact mem_insert_of_mem (mem_singleton_self _)⟩, he2_in⟩
        have h3card : ({e3, cycE j, cycE jprev} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [h31, h32]), card_pair he12_ne]
        have h3le : 3 ≤ ((G2.filter fun e => v ∈ e) ∩ univ.biUnion N).card := h3card ▸ card_le_card h3sub
        have hsdiff : ((G2.filter fun e => v ∈ e) \ univ.biUnion N).card ≤ 5 := by
          have h := card_sdiff_add_card_inter (G2.filter fun e => v ∈ e) (univ.biUnion N)
          rw [hG2_deg v, hdP2 v hvP] at h; omega
        have hle := (card_le_card (sdiff_subset_sdiff hM2_sub Subset.rfl)).trans hsdiff
        omega
      have hle := card_le_card hB_sub_rem
      have hsd := card_sdiff_add_card_inter P CovP
      rw [inter_eq_right.mpr hCovP_subP, hP8] at hsd; omega
    obtain ⟨x, hxB⟩ := hB_ne
    refine ⟨x, hxB, ?_⟩
    have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ (B.erase x).card := by
      refine card_le_card_of_injOn (fun e => if h : (e.erase x).Nonempty then h.choose else 0) ?_ ?_
      · intro e he
        obtain ⟨he1, hxe, heB⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he1).1).2
        have hne : (e.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega)
        simp only [hne, ↓reduceDIte]
        obtain ⟨hnev, hmem⟩ := mem_erase.mp hne.choose_spec
        exact mem_erase.mpr ⟨hnev, heB hmem⟩
      · intro e1 he1 e2 he2 hEq
        obtain ⟨he1', hx1, _⟩ := mem_filter.mp he1
        obtain ⟨he2', hx2, _⟩ := mem_filter.mp he2
        have h21 : e1.card = 2 := (mem_filter.mp (mem_sdiff.mp he1').1).2
        have h22 : e2.card = 2 := (mem_filter.mp (mem_sdiff.mp he2').1).2
        have hne1 : (e1.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx1, h21]; omega)
        have hne2 : (e2.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx2, h22]; omega)
        simp only [hne1, hne2, ↓reduceDIte] at hEq
        let y := hne1.choose
        obtain ⟨hyx, hy1⟩ := mem_erase.mp hne1.choose_spec
        have hy2 : y ∈ e2 := (mem_erase.mp (hEq ▸ hne2.choose_spec)).2
        have heq1 : e1 = {x, y} := (eq_of_subset_of_card_le (insert_subset hx1 (singleton_subset_iff.mpr hy1))
          (by rw [card_pair hyx.symm, h21])).symm
        have heq2 : e2 = {x, y} := (eq_of_subset_of_card_le (insert_subset hx2 (singleton_subset_iff.mpr hy2))
          (by rw [card_pair hyx.symm, h22])).symm
        exact heq1.trans heq2.symm
    rw [card_erase_of_mem hxB] at hsub; omega

end E19H1R1H3H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  exact E19H1R1H3H1.h1_solution
