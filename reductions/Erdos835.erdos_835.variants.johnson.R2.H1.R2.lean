import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2

/-!
Delete a point d. On the remaining 2p-4 points we need only a proper coloring
of the middle layer. Each star misses exactly one color, which determines
the color of the block obtained by adjoining d. For stars containing d,
each prescribed color defines a matching on p vertices.
-/

open Finset

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2

/-- Color the middle layer on the points other than d, with no repetitions
among the p-1 extensions of any face. -/
def H1 : Prop :=
  ∃ (p : ℕ), Nat.Prime p ∧ 17 ≤ p ∧
    ∃ (d : Fin (2 * p - 3)) (c : Finset (Fin (2 * p - 3)) → Fin p),
      ∀ T : Finset (Fin (2 * p - 3)), d ∉ T → #T = p - 3 →
        Set.InjOn (fun y => c (insert y T)) (↑((insert d T)ᶜ) : Set (Fin (2 * p - 3)))

/-- Every matching on an odd set leaves a vertex uncovered. -/
def H2 : Prop :=
  ∀ (n : ℕ) (V : Finset (Fin n)), Odd #V →
    ∀ R : Fin n → Fin n → Prop,
      (∀ x ∈ V, ∀ y ∈ V, R x y → R y x) →
      (∀ x ∈ V, ¬ R x x) →
      (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R x y → R x z → y = z) →
      ∃ x ∈ V, ∀ y ∈ V, ¬ R x y

theorem main : H1 → H2 → OMA.R_Erdos835_erdos_835_variants_johnson_R2.H1 := by
  classical
  rintro ⟨p, hp, h17, d, c, hc⟩ matchOdd
  let seen (T : Finset (Fin (2 * p - 3))) : Finset (Fin p) :=
    ((insert d T)ᶜ).image (fun y => c (insert y T))
  have missing (T : Finset (Fin (2 * p - 3))) (hd : d ∉ T) (ht : #T = p - 3) :
      ∃ a : Fin p, ∀ b : Fin p, b ∉ seen T → a = b := by
    have h : #(seen T)ᶜ = 1 := by
      unfold seen
      rw [card_compl, Fintype.card_fin, card_image_iff.mpr (hc T hd ht),
        card_compl, Fintype.card_fin, card_insert_of_notMem hd, ht]
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp h
    refine ⟨a, fun b hb => ?_⟩
    have hm : b ∈ (seen T)ᶜ := mem_compl.mpr hb
    rw [ha] at hm
    exact (mem_singleton.mp hm).symm
  let m (T : Finset (Fin (2 * p - 3))) : Fin p :=
    if h : d ∉ T ∧ #T = p - 3 then (missing T h.1 h.2).choose else ⟨0, by omega⟩
  have hm (T : Finset (Fin (2 * p - 3))) (hd : d ∉ T) (ht : #T = p - 3)
      (b : Fin p) (hb : b ∉ seen T) : m T = b := by
    unfold m
    rw [dif_pos (And.intro hd ht)]
    exact (missing T hd ht).choose_spec b hb
  refine ⟨p, hp, h17, fun S => if d ∈ S then m (S.erase d) else c S, ?_⟩
  intro T ht b
  by_cases hd : d ∈ T
  · let U := T.erase d
    let V := Tᶜ
    have hv : #V = p := by
      unfold V
      rw [card_compl, Fintype.card_fin, ht]
      omega
    have ho : Odd #V := hv.symm ▸ hp.odd_of_ne_two (by omega)
    let R := fun x y => x ≠ y ∧ c (insert y (insert x U)) = b
    have face (x : Fin (2 * p - 3)) (hx : x ∈ V) :
        d ∉ insert x U ∧ #(insert x U) = p - 3 ∧ insert d (insert x U) = insert x T := by
      have hn := mem_compl.mp hx
      have hdx : d ≠ x := by rintro rfl; contradiction
      have hu : x ∉ U := fun h => hn (mem_of_mem_erase h)
      unfold U at *
      rw [card_insert_of_notMem hu, card_erase_of_mem hd, insert_comm d x, insert_erase hd]
      exact ⟨by simp [hdx], by omega, rfl⟩
    have avail (x y : Fin (2 * p - 3)) (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
        y ∈ (insert d (insert x U))ᶜ := by
      rw [(face x hx).2.2]
      exact mem_compl.mpr (by simp [Ne.symm hne, mem_compl.mp hy])
    have symm : ∀ x ∈ V, ∀ y ∈ V, R x y → R y x := by
      intro x _ y _ h
      exact ⟨h.1.symm, by rw [insert_comm]; exact h.2⟩
    have uniq : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, R x y → R x z → y = z := by
      intro x hx y hy z hz hxy hxz
      exact hc _ (face x hx).1 (face x hx).2.1 (avail x y hx hy hxy.1)
        (avail x z hx hz hxz.1) (hxy.2.trans hxz.2.symm)
    obtain ⟨x, hx, hiso⟩ := matchOdd _ V ho R symm (fun _ _ h => h.1 rfl) uniq
    have hn := mem_compl.mp hx
    have hxd : x ≠ d := fun e => hn (e.symm ▸ hd)
    refine ⟨x, hn, ?_⟩
    dsimp only
    rw [if_pos (mem_insert_of_mem hd), erase_insert_of_ne hxd]
    apply hm _ (face x hx).1 (face x hx).2.1
    intro hb
    obtain ⟨y, hy, he⟩ := mem_image.mp hb
    rw [(face x hx).2.2, mem_compl, mem_insert, not_or] at hy
    exact hiso y (mem_compl.mpr hy.2) ⟨Ne.symm hy.1, he⟩
  · by_cases hb : b ∈ seen T
    · obtain ⟨y, hy, he⟩ := mem_image.mp hb
      rw [mem_compl, mem_insert, not_or] at hy
      exact ⟨y, hy.2, by simp [hd, Ne.symm hy.1, he]⟩
    · exact ⟨d, hd, by simp [erase_insert hd, hm T hd ht b hb]⟩

end OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2
