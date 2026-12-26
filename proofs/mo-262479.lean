import OMAStatements.S_mo_262479
import Mathlib

open OMA.S_mo_262479

theorem OMA.solution : type_of% @OMA.S_mo_262479.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ ⟨x, y, z, w⟩
    constructor
    · rintro ⟨_, hg⟩
      simp only [conifoldGrad, Prod.mk.injEq, neg_eq_zero] at hg
      obtain ⟨hy, hx, hw, hz⟩ := hg
      simp [hx, hy, hz, hw]
    · rintro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hx, hy, hz, hw⟩ := h
      subst hx hy hz hw
      simp [conifoldEq, conifoldGrad]
  · intro k _ t ht ⟨x, y, z, w⟩ heq hg
    simp only [conifoldGrad, Prod.mk.injEq, neg_eq_zero] at hg
    obtain ⟨hy, hx, hw, hz⟩ := hg
    rw [hx, hy, hz, hw] at heq
    simp only [conifoldEq, mul_zero, sub_self, zero_sub, neg_eq_zero] at heq
    exact ht heq
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨x, y, z, w⟩, hxy⟩
      dsimp only [conifoldEq] at hxy
      have hprod : x * y = z * w := by linear_combination hxy
      by_cases hx : x = 0
      · by_cases hw : w = 0
        · exact ⟨⟨((x, y, z, w), none), ⟨hx, hw⟩⟩, rfl⟩
        · have hz0 : z = 0 := by
            rw [hx, zero_mul] at hprod
            exact (mul_eq_zero.mp hprod.symm).resolve_right hw
          refine ⟨⟨((x, y, z, w), some (y * w⁻¹)), ?_, ?_⟩, rfl⟩
          · rw [hx, hz0, zero_mul]
          · field_simp [hw]
      · refine ⟨⟨((x, y, z, w), some (z * x⁻¹)), ?_, ?_⟩, rfl⟩
        · field_simp [hx]
        · field_simp [hx]; linear_combination hprod
    · exact ⟨{
        toFun := fun q => q.1.1.2
        invFun := fun o =>
          ⟨⟨((0, 0, 0, 0), o), by cases o <;> simp⟩, rfl⟩
        left_inv := fun ⟨⟨⟨p, o⟩, ho⟩, hp⟩ => by
          dsimp only [smallResProj] at hp
          subst hp
          rfl
        right_inv := fun _ => rfl
      }⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨⟨x1, y1, z1, w1⟩, o1⟩, h1⟩, hn1⟩ ⟨⟨⟨⟨x2, y2, z2, w2⟩, o2⟩, h2⟩, hn2⟩ heq
        have hp : (x1, y1, z1, w1) = (x2, y2, z2, w2) :=
          congrArg (fun q => q.1.1) heq
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
        have ho : o1 = o2 := by
          cases o1 with
          | none =>
            cases o2 with
            | none => rfl
            | some a =>
              dsimp only at h1 h2
              simp only [h1.1, h1.2, zero_mul] at h2
              exact absurd (by change (x1, y1, z1, w1) = (0, 0, 0, 0); simp [h1.1, h1.2, h2.1, h2.2]) hn1
          | some a1 =>
            cases o2 with
            | none =>
              dsimp only at h1 h2
              simp only [h2.1, h2.2, zero_mul] at h1
              exact absurd (by change (x1, y1, z1, w1) = (0, 0, 0, 0); simp [h1.1, h1.2, h2.1, h2.2]) hn1
            | some a2 =>
              dsimp only at h1 h2
              by_cases hx : x1 = 0
              · by_cases hw : w1 = 0
                · simp only [hx, hw, zero_mul] at h1
                  exact absurd (by change (x1, y1, z1, w1) = (0, 0, 0, 0); simp [hx, hw, h1.1, h1.2]) hn1
                · have ha : a1 = a2 := mul_left_cancel₀ hw (by rw [← h1.2, h2.2])
                  exact congrArg some ha
              · have ha : a1 = a2 := mul_left_cancel₀ hx (by rw [← h1.1, h2.1])
                exact congrArg some ha
        subst ho
        rfl
      · rintro ⟨⟨⟨x, y, z, w⟩, hxy⟩, hne⟩
        dsimp only [conifoldEq] at hxy
        have hprod : x * y = z * w := by linear_combination hxy
        by_cases hx : x = 0
        · by_cases hw : w = 0
          · exact ⟨⟨⟨((x, y, z, w), none), ⟨hx, hw⟩⟩, hne⟩, rfl⟩
          · have hz0 : z = 0 := by
              rw [hx, zero_mul] at hprod
              exact (mul_eq_zero.mp hprod.symm).resolve_right hw
            refine ⟨⟨⟨((x, y, z, w), some (y * w⁻¹)), ?_⟩, hne⟩, rfl⟩
            exact ⟨by rw [hx, hz0, zero_mul], by field_simp [hw]⟩
        · refine ⟨⟨⟨((x, y, z, w), some (z * x⁻¹)), ?_⟩, hne⟩, rfl⟩
          exact ⟨by field_simp [hx], by field_simp [hx]; linear_combination hprod⟩
  · intro chi h11 h21 k r hchi
    exact ⟨by linarith, by ring⟩
  · intro V G ⟨v0, hv0⟩ u v
    exact (hv0 u).symm.trans (hv0 v)
  · intro V _ G c hc hc1
    classical
    let reps : Finset G.ConnectedComponent := Finset.univ
    have hcard : reps.card = c := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc]
    obtain ⟨c0, _⟩ : reps.Nonempty := Finset.card_pos.mp (by omega)
    let pick : G.ConnectedComponent → V := fun comp =>
      Classical.choose comp.exists_rep
    have hpick : ∀ comp, G.connectedComponentMk (pick comp) = comp :=
      fun comp => Classical.choose_spec comp.exists_rep
    let E : Finset (Sym2 V) := (reps.erase c0).image (fun comp => s(pick c0, pick comp))
    have hEcard : E.card ≤ c - 1 := by
      calc E.card ≤ (reps.erase c0).card := Finset.card_image_le
        _ = reps.card - 1 := Finset.card_erase_of_mem (Finset.mem_univ c0)
        _ = c - 1 := by rw [hcard]
    let H : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∨ (u ≠ v ∧ s(u, v) ∈ E)
        symm := ⟨fun u v h => by
          rcases h with h | ⟨hne, hm⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨hne, _⟩
          · exact G.loopless.irrefl u h
          · exact hne rfl⟩ }
    have hle : G ≤ H := fun _ _ h => Or.inl h
    have hreach_c0 : ∀ v : V, H.Reachable (pick c0) v := by
      intro v
      let cv := G.connectedComponentMk v
      have h1 : H.Reachable (pick c0) (pick cv) := by
        by_cases heq : cv = c0
        · rw [heq]
        · have hne : pick c0 ≠ pick cv := by
            intro h
            have hc_eq := congrArg G.connectedComponentMk h
            rw [hpick c0, hpick cv] at hc_eq
            exact heq hc_eq.symm
          have hmem : s(pick c0, pick cv) ∈ E :=
            Finset.mem_image.mpr ⟨cv, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ cv⟩, rfl⟩
          exact SimpleGraph.Adj.reachable (Or.inr ⟨hne, hmem⟩)
      have h2 : G.Reachable (pick cv) v :=
        SimpleGraph.ConnectedComponent.exact (by rw [hpick cv])
      exact h1.trans (h2.mono hle)
    refine ⟨H, hle, fun u v => (hreach_c0 u).symm.trans (hreach_c0 v), E, hEcard, ?_⟩
    intro u v h
    rcases h with h | ⟨_, hm⟩
    · exact Or.inl h
    · exact Or.inr hm
