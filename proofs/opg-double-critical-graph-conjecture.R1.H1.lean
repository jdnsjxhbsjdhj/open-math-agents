import OMAReductions.R_opg_double_critical_graph_conjecture_R1

-- Step opg-double-critical-graph-conjecture.R1.H1: hypothesis H1 of reduction opg-double-critical-graph-conjecture.R1
-- Credit: @ehsanmok

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1.H1 := by
  intro V _ G hd h3
  classical
  have key : ∀ u v x y, G.Adj u v → G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v := by
    intro u v x y huv hxy
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3', h4⟩ := hne
    have hadj : (G.induce ({u, v} : Set V)ᶜ).Adj ⟨x, by simp [h1, h2]⟩ ⟨y, by simp [h3', h4]⟩ := by
      simpa using hxy
    have h2le := two_le_chromaticNumber_of_adj hadj
    have hk := hd.2 u v huv
    rw [h3] at hk
    have : (2 : ℕ∞) + 2 ≤ 3 := by rw [← hk]; gcongr
    norm_num at this
  have star : ∀ u, ∃ a b, G.Adj a b ∧ a ≠ u ∧ b ≠ u := by
    intro u
    by_contra hne
    push Not at hne
    let c : G.Coloring (Fin 2) := Coloring.mk (fun x => if x = u then 0 else 1) (by
      intro a b hab
      by_cases ha : a = u
      · have hb : b ≠ u := fun hb => G.ne_of_adj hab (ha.trans hb.symm)
        simp [ha, hb]
      · have hb : b = u := hne a b hab ha
        simp [ha, hb])
    have h := c.colorable.chromaticNumber_le
    rw [h3] at h
    norm_num at h
  have next : ∀ a b, G.Adj a b → ∃ c, G.Adj b c ∧ c ≠ a := by
    intro a b hab
    obtain ⟨p, q, hpq, hpa, hqa⟩ := star a
    rcases key a b p q hab hpq with h | h | h | h
    · exact (hpa h).elim
    · subst p
      exact ⟨q, by simpa using hpq, hqa⟩
    · exact (hqa h).elim
    · subst q
      exact ⟨p, hpq.symm, hpa⟩
  by_cases he : ∃ u v, G.Adj u v
  · obtain ⟨u, v, huv⟩ := he
    have hne_uv := G.ne_of_adj huv
    obtain ⟨w, hvw, hwu⟩ := next u v huv
    obtain ⟨x, hux, hxv⟩ := next v u huv.symm
    have hxw : x = w := by
      rcases key v w u x hvw hux with h | h | h | h
      · exact absurd h hne_uv
      · exact absurd h hwu.symm
      · exact absurd h hxv
      · exact h
    subst hxw
    have hall : ∀ y, y = u ∨ y = v ∨ y = x := by
      intro y
      by_contra hy
      push Not at hy
      obtain ⟨hyu, hyv, hyx⟩ := hy
      obtain ⟨p⟩ := hd.1.preconnected y u
      obtain ⟨z, hyz⟩ : ∃ z, G.Adj y z := by
        cases p with
        | nil => exact absurd rfl hyu
        | cons h _ => exact ⟨_, h⟩
      have k1 := key u v y z huv hyz
      have k2 := key v x y z hvw hyz
      have k3 := key u x y z hux hyz
      have hux' : u ≠ x := G.ne_of_adj hux
      grind
    ext a b
    simp only [top_adj]
    constructor
    · exact fun hab => G.ne_of_adj hab
    · intro hab
      rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | assumption | exact huv.symm | exact hvw.symm | exact hux.symm
  · push Not at he
    exact OMA.R_opg_double_critical_graph_conjecture_R1.eq_top_of_no_adj G hd.1 he
