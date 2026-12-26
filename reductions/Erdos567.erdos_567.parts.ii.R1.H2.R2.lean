import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1

open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R2

/-- A degree trimming estimate. Keeping the lower half of the degrees in a
grid-free graph should give this by the Kővári–Sós–Turán bound and a union bound. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ, ∀ C : SimpleGraph (Fin (k * m)), ¬ (∃ a b : Fin 3 → Fin (k * m), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
    ∃ S : Finset (Fin (k * m)), k * m ≤ 2 * S.card ∧
      ∀ T : Finset (Fin (k * m)), T ⊆ S → T.card ^ 3 ≤ m →
        3 * m ≤ (S.filter (fun y => ∀ z ∈ T, ¬ C.Adj y z)).card

/-- Only the induced core with minimum degree exceeding the cube root of
the original edge count needs a Ramsey embedding. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    let m := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
    ∀ C : SimpleGraph (Fin (k * m)), ¬ (∃ a b : Fin 3 → Fin (k * m), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
    ∀ S : Finset (Fin (k * m)), k * m ≤ 2 * S.card →
    ∀ A : Finset (Fin n), (∀ u ∈ A, m < (A.filter (H.Adj u)).card ^ 3) →
      (0 < m ∨ n = 0) → (∃ g : Fin n → Fin (k * m), Set.InjOn g ↑A ∧ (∀ u ∈ A, g u ∈ S) ∧
    ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ¬ C.Adj (g u) (g v))

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_ii_R1.H2 := by
  rintro ⟨L, trim⟩ ⟨K, core⟩
  let k := L + K + 1
  refine ⟨k, by unfold k; omega, ?_⟩
  intro n H hn C
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  let m := E.card
  change SimpleGraph (Fin (k * m)) at C
  by_cases grid : (∃ a b : Fin 3 → Fin (k * m), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j))
  · exact Or.inl grid
  right
  have size : n ≤ 2 * m := by
    have sub : (Finset.univ : Finset (Fin n)) ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
      intro v _
      obtain ⟨w, h⟩ := hn v
      rcases lt_or_gt_of_ne h.ne with l | l
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(v,w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, h⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(w,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, h.symm⟩, rfl⟩)
    have b := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    simpa [two_mul, m] using b
  obtain ⟨S, hs, pool⟩ := trim k (by unfold k; omega) m C grid
  have embed : ∀ A : Finset (Fin n), (∃ g : Fin n → Fin (k * m), Set.InjOn g ↑A ∧ (∀ u ∈ A, g u ∈ S) ∧
    ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ¬ C.Adj (g u) (g v)) := by
    intro A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases dense : ∀ u ∈ A, m < (A.filter (H.Adj u)).card ^ 3
      · exact core k (by unfold k; omega) n H C grid S hs A dense (by change 0 < m ∨ n = 0; omega)
      push Not at dense
      obtain ⟨u, hu, low⟩ := dense
      obtain ⟨g, inj, inside, good⟩ := ih (A.erase u) (Finset.erase_ssubset hu)
      let B := (A.erase u).filter (H.Adj u)
      have small : (B.image g).card ^ 3 ≤ m := by
        apply le_trans _ low
        exact Nat.pow_le_pow_left (Finset.card_image_le.trans (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset u A)))) _
      have sub : B.image g ⊆ S := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        exact inside v (Finset.mem_filter.mp hv).1
      have many := pool _ sub small
      have used : ((A.erase u).image g).card < 3 * m := by
        have ha := Finset.card_le_univ A
        rw [Fintype.card_fin] at ha
        have hb := Finset.card_lt_card (Finset.erase_ssubset hu)
        exact lt_of_le_of_lt Finset.card_image_le (by omega)
      obtain ⟨y, hy, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (used.trans_le many)
      obtain ⟨ys, safe⟩ := Finset.mem_filter.mp hy
      have diff : ∀ v ∈ A, v ≠ u → y ≠ g v := by
        intro v hv ne eq
        exact fresh (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨ne,hv⟩, eq.symm⟩)
      have ok : ∀ v ∈ A, H.Adj u v → ¬ C.Adj y (g v) := by
        intro v hv h
        exact safe _ (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨h.ne.symm,hv⟩,h⟩, rfl⟩)
      refine ⟨Function.update g u y, ?_, ?_, ?_⟩
      · intro v hv w hw
        by_cases a : v = u
        · subst v
          by_cases b : w = u
          · exact fun _ => b.symm
          simp [Function.update_of_ne b, diff w hw b]
        by_cases b : w = u
        · subst w
          simp [Function.update_of_ne a, (diff v hv a).symm]
        rw [Function.update_of_ne a, Function.update_of_ne b]
        exact fun e => inj (Finset.mem_erase.mpr ⟨a,hv⟩) (Finset.mem_erase.mpr ⟨b,hw⟩) e
      · intro v hv
        by_cases a : v = u
        · simpa [a] using ys
        rw [Function.update_of_ne a]
        exact inside v (Finset.mem_erase.mpr ⟨a,hv⟩)
      · intro v hv w hw h
        by_cases a : v = u
        · subst v
          rw [Function.update_self, Function.update_of_ne h.ne.symm]
          exact ok w hw h
        rw [Function.update_of_ne a]
        by_cases b : w = u
        · subst w
          rw [Function.update_self]
          exact fun e => ok v hv h.symm e.symm
        rw [Function.update_of_ne b]
        exact good v (Finset.mem_erase.mpr ⟨a,hv⟩) w (Finset.mem_erase.mpr ⟨b,hw⟩) h
  obtain ⟨g, inj, _, good⟩ := embed Finset.univ
  exact ⟨g, fun _ _ e => inj (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun u v => good u (Finset.mem_univ _) v (Finset.mem_univ _)⟩

end OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R2
