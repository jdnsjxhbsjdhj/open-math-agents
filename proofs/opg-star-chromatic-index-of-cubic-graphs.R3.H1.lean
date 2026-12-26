import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R3
import Mathlib

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H1 := by
  intro X _ A hsym hirrefl hdeg good hind s
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    refine (em _).elim ?_ (hind s)
    rintro ⟨l, r, q, hls, hrs, hlur, hlir, hedge⟩
    obtain ⟨cl, hcl, scl⟩ := ih l hls
    obtain ⟨cr, hcr, scr⟩ := ih r hrs
    have key : ∀ x ∈ l, x ∈ r → x = q := fun x h k =>
      Finset.mem_singleton.1 (hlir ▸ Finset.mem_inter.2 ⟨h, k⟩)
    obtain ⟨hql, hqr⟩ := Finset.mem_inter.1 (hlir ▸ Finset.mem_singleton_self q)
    obtain ⟨t, htc, ht⟩ := hdeg q
    have hcard : ((t.filter (· ∉ l)).image cr).card ≤
        (insert (cl q) ((t.filter (· ∈ l)).image cl))ᶜ.card := by
      have := Finset.card_filter_add_card_filter_not (s := t) (· ∈ l)
      have := Finset.card_insert_le (cl q) ((t.filter (· ∈ l)).image cl)
      have := Finset.card_image_le (s := t.filter (· ∈ l)) (f := cl)
      have := Finset.card_image_le (s := t.filter (· ∉ l)) (f := cr)
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨σ, hσq, hσ⟩ : ∃ σ : Equiv.Perm (Fin 6), σ (cr q) = cl q ∧
        ∀ y ∈ r, A q y → ∀ x ∈ l, A q x → σ (cr y) ≠ cl x := by
      let e := Finset.equivOfCardEq hPc.symm
      refine ⟨e.extendSubtype.trans (Equiv.swap (e.extendSubtype (cr q)) (cl q)),
        Equiv.swap_apply_left _ _, fun y hy hqy x hx hqx => ?_⟩
      have := hP (e.extendSubtype_mem _ (Finset.mem_image_of_mem cr
        (Finset.mem_filter.2 ⟨ht y hqy, fun h => hirrefl q (key y h hy ▸ hqy)⟩)))
      rw [Finset.mem_compl, Finset.mem_insert, not_or] at this
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (e.extendSubtype.injective.ne (hcr q hqr y hy hqy).symm) this.1]
      exact fun h => this.2 (h ▸ Finset.mem_image_of_mem cl (Finset.mem_filter.2 ⟨ht x hqx, hx⟩))
    let c := fun x => if x ∈ l then cl x else σ (cr x)
    have hc_l : ∀ x ∈ l, c x = cl x := fun x hx => if_pos hx
    have hc_r : ∀ x ∈ r, c x = σ (cr x) := fun x hx => by
      by_cases h : x ∈ l
      · rw [hc_l x h, key x h hx, hσq]
      · exact if_neg h
    have hpal : ∀ x ∈ l, ∀ y ∈ r, A q x → A q y → c x ≠ c y := fun x hx y hy hqx hqy => by
      rw [hc_l x hx, hc_r y hy]
      exact (hσ y hy hqy x hx hqx).symm
    refine ⟨c, fun a ha b hb hab => ?_, fun a ha b hb d hd e he hab hbd hde had hbe hcad => ?_⟩
    · rcases hedge a ha b hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hc_l a h1, hc_l b h2]
        exact hcl a h1 b h2 hab
      · rw [hc_r a h1, hc_r b h2]
        exact σ.injective.ne (hcr a h1 b h2 hab)
    rcases hedge a ha b hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hedge b hb d hd hbd with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases hedge d hd e he hde with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [hc_l a h1, hc_l d h4] at hcad
      rw [hc_l b h2, hc_l e h6]
      exact scl a h1 b h2 d h4 e h6 hab hbd hde had hbe hcad
    · cases key d h4 h5
      exact hpal b h2 e h6 (hsym _ _ hbd) hde
    · cases key b h2 h3
      cases key d h5 h4
      exact absurd hbd (hirrefl _)
    · cases key b h2 h3
      exact absurd hcad (hpal a h1 d h4 (hsym _ _ hab) hbd)
    · cases key b h3 h2
      exact absurd hcad.symm (hpal d h4 a h1 hbd (hsym _ _ hab))
    · cases key b h3 h2
      cases key d h4 h5
      exact absurd hbd (hirrefl _)
    · cases key d h5 h4
      exact (hpal e h6 b h2 hde (hsym _ _ hbd)).symm
    · rw [hc_r a h1, hc_r d h4] at hcad
      rw [hc_r b h2, hc_r e h6]
      exact σ.injective.ne (scr a h1 b h2 d h4 e h6 hab hbd hde had hbe (σ.injective hcad))
