import OMAReductions.R_Erdos151_erdos_151_R1_H2_R3

open Finset SimpleGraph
open scoped Classical

private def pent (a b : Fin 5) : Prop := a + 1 = b ∨ b + 1 = a

private lemma pent_free : ∀ a b d : Fin 5, pent a b → pent a d → pent b d → False := by
  unfold pent
  decide

private lemma pent_hits : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
    pent a b ∨ pent a d ∨ pent b d := by
  unfold pent
  decide

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H2_R3.H1 := by
  intro m G hc
  obtain ⟨c, hc⟩ := hc
  -- Keep every edge without a common neighbor as well as the pentagon edges.
  let F : SimpleGraph (Fin m) := {
    Adj := fun x y => G.Adj x y ∧
      (pent (c x) (c y) ∨ ∀ z, G.Adj x z → G.Adj y z → False)
    symm := ⟨by
      rintro x y ⟨h, hp | hn⟩
      · exact ⟨h.symm, Or.inl (Or.symm hp)⟩
      · exact ⟨h.symm, Or.inr fun z hy hx => hn z hx hy⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨F, fun _ _ h => h.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
    exact pent_free (c x) (c y) (c z)
      (hxy.2.resolve_right fun h => h z hxz.1 hyz.1)
      (hxz.2.resolve_right fun h => h y hxy.1 hyz.1.symm)
      (hyz.2.resolve_right fun h => h x hxy.1.symm hxz.1.symm)
  intro Q hQ
  by_cases h : 3 ≤ Q.card
  · obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp (hc Q hQ h)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    rcases pent_hits _ _ _ hab had hbd with hp | hp | hp
    · exact ⟨x, hx, y, hy, hQ.1.1 hx hy (mt (congrArg c) hab), Or.inl hp⟩
    · exact ⟨x, hx, z, hz, hQ.1.1 hx hz (mt (congrArg c) had), Or.inl hp⟩
    · exact ⟨y, hy, z, hz, hQ.1.1 hy hz (mt (congrArg c) hbd), Or.inl hp⟩
  have hbig := hQ.2
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (show Q.card = 2 by omega)
  have hx : x ∈ ({x, y} : Finset (Fin m)) := by simp
  have hy : y ∈ ({x, y} : Finset (Fin m)) := by simp
  refine ⟨x, hx, y, hy, hQ.1.1 hx hy hxy, Or.inr ?_⟩
  intro z hzx hzy
  have hz := OMA.R_Erdos151_erdos_151_R1_H2_R3.in_maximal hQ z (by
    intro w hw _
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hzx.symm
    · exact hzy.symm)
  exact (mem_insert.mp hz).elim hzx.symm.ne (fun e => hzy.symm.ne (mem_singleton.mp e))
