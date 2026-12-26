import OMAReductions.R_mo_462593_R1

/-!
# Step mo-462593.R1.H1

Pure finite-group fusion theorem: any group `G` containing copies `A ≃* A_4` and `D ≃* D_6`
that cover all finite subgroups up to conjugacy, with `V_4`, `C_3`, and the two `S_3` subgroups
of `D` fused, has exactly 8 conjugacy classes of finite subgroups realizing
`C_1, C_2, C_3, C_2 x C_2, C_6, S_3, A_4, D_6`.
-/

-- Credit: @ordinarybob

namespace OMA.P_mo_462593_R1_H1

/-! ### Part 1: Concrete subgroups of `DihedralGroup 6` and `alternatingGroup (Fin 4)` -/

section ConcreteFinite

abbrev D6 := DihedralGroup 6
abbrev A4 := alternatingGroup (Fin 4)

private lemma z2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
private lemma z3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
private lemma z6_cases (i : ZMod 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide
private lemma z6_sub3 (k : ZMod 6) : 3 - 2 * k + 3 = -2 * k := by revert k; decide

private def dC2c : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .r 3 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dC2c) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 3))

private def dC2_0 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .sr 0 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dC2_0) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .sr 0))

private def dC2_1 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .sr 1 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dC2_1) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .sr 1))

private def dC2_3 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .sr 3 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dC2_3) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .sr 3))

private def dC3 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .r 2 ∨ x = .r 4 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dC3) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 2 ∨ x = .r 4))

private def dV4 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .r 3 ∨ x = .sr 0 ∨ x = .sr 3 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dV4) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 3 ∨ x = .sr 0 ∨ x = .sr 3))

private def dC6 : Subgroup D6 where
  carrier := { x | ∃ i : ZMod 6, x = .r i }
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

private def dS3_0 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .r 2 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 2 ∨ x = .sr 4 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dS3_0) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 2 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 2 ∨ x = .sr 4))

private def dS3_1 : Subgroup D6 where
  carrier := { x | x = .r 0 ∨ x = .r 2 ∨ x = .r 4 ∨ x = .sr 1 ∨ x = .sr 3 ∨ x = .sr 5 }
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ dS3_1) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 2 ∨ x = .r 4 ∨ x = .sr 1 ∨ x = .sr 3 ∨ x = .sr 5))

private lemma dC2c_le_dV4 : dC2c ≤ dV4 := by
  intro x hx; rcases hx with rfl | rfl <;> simp [dV4]

private lemma dC2_0_le_dV4 : dC2_0 ≤ dV4 := by
  intro x hx; rcases hx with rfl | rfl <;> simp [dV4]

private lemma dC2_3_le_dV4 : dC2_3 ≤ dV4 := by
  intro x hx; rcases hx with rfl | rfl <;> simp [dV4]

private lemma dC2_1_conj_dC2_3 :
    dC2_1 = dC2_3.map (MulAut.conj (.r 1 : D6)).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · intro hx
    rcases hx with rfl | rfl
    · exact ⟨.r 0, Or.inl rfl, by decide⟩
    · exact ⟨.sr 3, Or.inr rfl, by decide⟩
  · rintro ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)

private lemma d_conj_sr (i k : ZMod 6) :
    MulAut.conj (.r k : D6) (.sr i) = .sr (i - 2 * k) := by
  revert i k; decide

private lemma d_conj_r (i k : ZMod 6) :
    MulAut.conj (.r k : D6) (.r i) = .r i := by
  revert i k; decide

private lemma d_classify (K : Subgroup D6) :
    K = ⊥ ∨
    K = dC2c ∨
    (∃ g : D6, K = dC2_0.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g : D6, K = dC2_1.map (MulAut.conj g).toMonoidHom) ∨
    K = dC3 ∨
    (∃ g : D6, K = dV4.map (MulAut.conj g).toMonoidHom) ∨
    K = dC6 ∨
    K = dS3_0 ∨
    K = dS3_1 ∨
    K = ⊤ := by
  have hmem_one : (.r 0 : D6) ∈ K := K.one_mem
  have hclose_r1 : (.r 1 : D6) ∈ K → ∀ i : ZMod 6, (.r i : D6) ∈ K := by
    intro h1 i
    have h2 : (.r 2 : D6) ∈ K := K.mul_mem h1 h1
    have h3 : (.r 3 : D6) ∈ K := K.mul_mem h2 h1
    have h4 : (.r 4 : D6) ∈ K := K.mul_mem h3 h1
    have h5 : (.r 5 : D6) ∈ K := K.mul_mem h4 h1
    rcases z6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hclose_r5 : (.r 5 : D6) ∈ K → (.r 1 : D6) ∈ K := by
    intro h5
    have : (.r 5 : D6)⁻¹ = .r 1 := by decide
    rw [← this]; exact K.inv_mem h5
  have hclose_r2 : (.r 2 : D6) ∈ K → (.r 4 : D6) ∈ K := by
    intro h2
    have : (.r 2 : D6) * .r 2 = .r 4 := by decide
    rw [← this]; exact K.mul_mem h2 h2
  have hclose_r4 : (.r 4 : D6) ∈ K → (.r 2 : D6) ∈ K := by
    intro h4
    have : (.r 4 : D6) * .r 4 = .r 2 := by decide
    rw [← this]; exact K.mul_mem h4 h4
  have hclose_23 : (.r 2 : D6) ∈ K → (.r 3 : D6) ∈ K → (.r 1 : D6) ∈ K := by
    intro h2 h3
    have h4 := hclose_r2 h2
    have : (.r 4 : D6) * .r 3 = .r 1 := by decide
    rw [← this]; exact K.mul_mem h4 h3
  by_cases hr1 : (.r 1 : D6) ∈ K
  · have hallr : ∀ i : ZMod 6, (.r i : D6) ∈ K := hclose_r1 hr1
    by_cases hsr : ∃ i : ZMod 6, (.sr i : D6) ∈ K
    · obtain ⟨i, hi⟩ := hsr
      right; right; right; right; right; right; right; right; right
      ext x; simp only [Subgroup.mem_top, iff_true]
      cases x with
      | r j => exact hallr j
      | sr j =>
        have : (.sr i : D6) * .r (j - i) = .sr j := by
          change DihedralGroup.sr (i + (j - i)) = DihedralGroup.sr j
          congr 1; ring
        rw [← this]; exact K.mul_mem hi (hallr (j - i))
    · right; right; right; right; right; right; left
      ext x
      cases x with
      | r j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => hallr j⟩
      | sr j =>
        refine ⟨fun h => False.elim (hsr ⟨j, h⟩), ?_⟩
        rintro ⟨i, hi⟩; cases hi
  · have hr5 : (.r 5 : D6) ∉ K := fun h => hr1 (hclose_r5 h)
    by_cases hr2 : (.r 2 : D6) ∈ K
    · have hr4 : (.r 4 : D6) ∈ K := hclose_r2 hr2
      have hr3 : (.r 3 : D6) ∉ K := fun h => hr1 (hclose_23 hr2 h)
      by_cases hsr : ∃ i : ZMod 6, (.sr i : D6) ∈ K
      · obtain ⟨i, hi⟩ := hsr
        have hcase_even : i = 0 ∨ i = 2 ∨ i = 4 → K = dS3_0 := by
          intro hev
          have h0 : (.sr 0 : D6) ∈ K := by
            rcases hev with rfl | rfl | rfl
            · exact hi
            · rw [show (.sr 0 : D6) = .sr 2 * .r 4 by decide]; exact K.mul_mem hi hr4
            · rw [show (.sr 0 : D6) = .sr 4 * .r 2 by decide]; exact K.mul_mem hi hr2
          have h2 : (.sr 2 : D6) ∈ K := by
            rw [show (.sr 2 : D6) = .sr 0 * .r 2 by decide]; exact K.mul_mem h0 hr2
          have h4 : (.sr 4 : D6) ∈ K := by
            rw [show (.sr 4 : D6) = .sr 0 * .r 4 by decide]; exact K.mul_mem h0 hr4
          ext x
          cases x with
          | r j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => by decide, fun _ => hmem_one⟩
            · exact ⟨fun h => absurd h hr1, fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => hr2⟩
            · exact ⟨fun h => absurd h hr3, fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => hr4⟩
            · exact ⟨fun h => absurd h hr5, fun h => absurd h (by decide)⟩
          | sr j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => by decide, fun _ => h0⟩
            · exact ⟨fun h => absurd (by rw [show (.r 1 : D6) = .sr 0 * .sr 1 by decide]; exact K.mul_mem h0 h) hr1,
                fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => h2⟩
            · exact ⟨fun h => absurd (by rw [show (.r 3 : D6) = .sr 0 * .sr 3 by decide]; exact K.mul_mem h0 h) hr3,
                fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => h4⟩
            · exact ⟨fun h => absurd (by rw [show (.r 5 : D6) = .sr 0 * .sr 5 by decide]; exact K.mul_mem h0 h) hr5,
                fun h => absurd h (by decide)⟩
        have hcase_odd : i = 1 ∨ i = 3 ∨ i = 5 → K = dS3_1 := by
          intro hodd
          have h1 : (.sr 1 : D6) ∈ K := by
            rcases hodd with rfl | rfl | rfl
            · exact hi
            · rw [show (.sr 1 : D6) = .sr 3 * .r 4 by decide]; exact K.mul_mem hi hr4
            · rw [show (.sr 1 : D6) = .sr 5 * .r 2 by decide]; exact K.mul_mem hi hr2
          have h3 : (.sr 3 : D6) ∈ K := by
            rw [show (.sr 3 : D6) = .sr 1 * .r 2 by decide]; exact K.mul_mem h1 hr2
          have h5 : (.sr 5 : D6) ∈ K := by
            rw [show (.sr 5 : D6) = .sr 1 * .r 4 by decide]; exact K.mul_mem h1 hr4
          ext x
          cases x with
          | r j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => by decide, fun _ => hmem_one⟩
            · exact ⟨fun h => absurd h hr1, fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => hr2⟩
            · exact ⟨fun h => absurd h hr3, fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => hr4⟩
            · exact ⟨fun h => absurd h hr5, fun h => absurd h (by decide)⟩
          | sr j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun h => absurd (by rw [show (.r 5 : D6) = .sr 1 * .sr 0 by decide]; exact K.mul_mem h1 h) hr5,
                fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => h1⟩
            · exact ⟨fun h => absurd (by rw [show (.r 1 : D6) = .sr 1 * .sr 2 by decide]; exact K.mul_mem h1 h) hr1,
                fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => h3⟩
            · exact ⟨fun h => absurd (by rw [show (.r 3 : D6) = .sr 1 * .sr 4 by decide]; exact K.mul_mem h1 h) hr3,
                fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => h5⟩
        rcases z6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · right; right; right; right; right; right; right; left; exact hcase_even (Or.inl rfl)
        · right; right; right; right; right; right; right; right; left; exact hcase_odd (Or.inl rfl)
        · right; right; right; right; right; right; right; left; exact hcase_even (Or.inr (Or.inl rfl))
        · right; right; right; right; right; right; right; right; left; exact hcase_odd (Or.inr (Or.inl rfl))
        · right; right; right; right; right; right; right; left; exact hcase_even (Or.inr (Or.inr rfl))
        · right; right; right; right; right; right; right; right; left; exact hcase_odd (Or.inr (Or.inr rfl))
      · right; right; right; right; left
        ext x
        cases x with
        | r j =>
          rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun _ => by decide, fun _ => hmem_one⟩
          · exact ⟨fun h => absurd h hr1, fun h => absurd h (by decide)⟩
          · exact ⟨fun _ => by decide, fun _ => hr2⟩
          · exact ⟨fun h => absurd h hr3, fun h => absurd h (by decide)⟩
          · exact ⟨fun _ => by decide, fun _ => hr4⟩
          · exact ⟨fun h => absurd h hr5, fun h => absurd h (by decide)⟩
        | sr j => exact ⟨fun h => False.elim (hsr ⟨j, h⟩), fun h => by
            rcases h with h | h | h <;> cases h⟩
    · have hr4 : (.r 4 : D6) ∉ K := fun h => hr2 (hclose_r4 h)
      by_cases hr3 : (.r 3 : D6) ∈ K
      · by_cases hsr : ∃ i : ZMod 6, (.sr i : D6) ∈ K
        · obtain ⟨i, hi⟩ := hsr
          have hi3 : (.sr (i + 3) : D6) ∈ K := K.mul_mem hi hr3
          have hmem_only : ∀ j : ZMod 6, (.sr j : D6) ∈ K → j = i ∨ j = i + 3 := by
            intro j hj
            have hrij : (.r (j - i) : D6) ∈ K := K.mul_mem hi hj
            have h03 : j - i = 0 ∨ j - i = 3 := by
              rcases z6_cases (j - i) with hd | hd | hd | hd | hd | hd
              · exact Or.inl hd
              · rw [hd] at hrij; exact absurd hrij hr1
              · rw [hd] at hrij; exact absurd hrij hr2
              · exact Or.inr hd
              · rw [hd] at hrij; exact absurd hrij hr4
              · rw [hd] at hrij; exact absurd hrij hr5
            rcases h03 with h0 | h3
            · left; exact sub_eq_zero.mp h0
            · right; exact eq_add_of_sub_eq' h3
          have hconj_v4 : ∃ k : ZMod 6, K = dV4.map (MulAut.conj (.r k : D6)).toMonoidHom := by
            have hk : ∃ k : ZMod 6, i = 0 - 2 * k ∨ i = 3 - 2 * k := by
              rcases z6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, Or.inl (by decide)⟩
              · exact ⟨1, Or.inr (by decide)⟩
              · exact ⟨2, Or.inl (by decide)⟩
              · exact ⟨0, Or.inr (by decide)⟩
              · exact ⟨1, Or.inl (by decide)⟩
              · exact ⟨2, Or.inr (by decide)⟩
            obtain ⟨k, hki⟩ := hk
            refine ⟨k, ?_⟩
            ext x
            simp only [Subgroup.mem_map]
            have hpair : (i = -2 * k ∧ i + 3 = 3 - 2 * k) ∨ (i = 3 - 2 * k ∧ i + 3 = -2 * k) := by
              rcases hki with h | h
              · left; refine ⟨by rw [h]; ring, by rw [h]; ring⟩
              · right; refine ⟨h, by rw [h]; exact z6_sub3 k⟩
            have hnot_r : ∀ j : ZMod 6, j ≠ 0 → j ≠ 3 →
                ¬ ∃ y ∈ dV4, MulAut.conj (.r k : D6) y = .r j := by
              intro j hj0 hj3 ⟨y, hy, heq⟩
              rcases hy with rfl | rfl | rfl | rfl
              · rw [d_conj_r] at heq; injection heq with h; exact hj0 h.symm
              · rw [d_conj_r] at heq; injection heq with h; exact hj3 h.symm
              · rw [d_conj_sr] at heq; cases heq
              · rw [d_conj_sr] at heq; cases heq
            cases x with
            | r j =>
              rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨fun _ => ⟨.r 0, Or.inl rfl, d_conj_r 0 k⟩, fun _ => hmem_one⟩
              · exact ⟨fun h => absurd h hr1, fun h => absurd h (hnot_r 1 (by decide) (by decide))⟩
              · exact ⟨fun h => absurd h hr2, fun h => absurd h (hnot_r 2 (by decide) (by decide))⟩
              · exact ⟨fun _ => ⟨.r 3, Or.inr (Or.inl rfl), d_conj_r 3 k⟩, fun _ => hr3⟩
              · exact ⟨fun h => absurd h hr4, fun h => absurd h (hnot_r 4 (by decide) (by decide))⟩
              · exact ⟨fun h => absurd h hr5, fun h => absurd h (hnot_r 5 (by decide) (by decide))⟩
            | sr j =>
              constructor
              · intro hj
                rcases hmem_only j hj with rfl | rfl
                · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl)), by
                      change MulAut.conj (.r k : D6) (.sr 0) = .sr j
                      rw [d_conj_sr, h1]; congr 1; ring⟩
                  · exact ⟨.sr 3, Or.inr (Or.inr (Or.inr rfl)), by
                      change MulAut.conj (.r k : D6) (.sr 3) = .sr j
                      rw [d_conj_sr, h1]⟩
                · rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact ⟨.sr 3, Or.inr (Or.inr (Or.inr rfl)), by
                      change MulAut.conj (.r k : D6) (.sr 3) = .sr (i + 3)
                      rw [d_conj_sr, h2]⟩
                  · exact ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl)), by
                      change MulAut.conj (.r k : D6) (.sr 0) = .sr (i + 3)
                      rw [d_conj_sr, h2]; congr 1; ring⟩
              · rintro ⟨y, hy, heq⟩
                change MulAut.conj (.r k : D6) y = .sr j at heq
                rcases hy with rfl | rfl | rfl | rfl
                · rw [d_conj_r] at heq; cases heq
                · rw [d_conj_r] at heq; cases heq
                · rw [d_conj_sr] at heq
                  injection heq with hj
                  rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
                  · rw [← hj, show (0 : ZMod 6) - 2 * k = i by rw [h1]; ring]; exact hi
                  · rw [← hj, show (0 : ZMod 6) - 2 * k = i + 3 by rw [h2]; ring]; exact hi3
                · rw [d_conj_sr] at heq
                  injection heq with hj
                  rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
                  · rw [← hj, ← h2]; exact hi3
                  · rw [← hj, ← h1]; exact hi
          obtain ⟨k, hk⟩ := hconj_v4
          right; right; right; right; right; left; exact ⟨.r k, hk⟩
        · right; left
          ext x
          cases x with
          | r j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => by decide, fun _ => hmem_one⟩
            · exact ⟨fun h => absurd h hr1, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr2, fun h => absurd h (by decide)⟩
            · exact ⟨fun _ => by decide, fun _ => hr3⟩
            · exact ⟨fun h => absurd h hr4, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr5, fun h => absurd h (by decide)⟩
          | sr j => exact ⟨fun h => False.elim (hsr ⟨j, h⟩), fun h => by
              rcases h with h | h <;> cases h⟩
      · by_cases hsr : ∃ i : ZMod 6, (.sr i : D6) ∈ K
        · obtain ⟨i, hi⟩ := hsr
          have huniq : ∀ j : ZMod 6, (.sr j : D6) ∈ K → j = i := by
            intro j hj
            have hrij : (.r (j - i) : D6) ∈ K := K.mul_mem hi hj
            have h0 : j - i = 0 := by
              rcases z6_cases (j - i) with hd | hd | hd | hd | hd | hd
              · exact hd
              · rw [hd] at hrij; exact absurd hrij hr1
              · rw [hd] at hrij; exact absurd hrij hr2
              · rw [hd] at hrij; exact absurd hrij hr3
              · rw [hd] at hrij; exact absurd hrij hr4
              · rw [hd] at hrij; exact absurd hrij hr5
            exact sub_eq_zero.mp h0
          have hsr_iff : ∀ x : D6, x ∈ K ↔ x = .r 0 ∨ x = .sr i := by
            intro x
            cases x with
            | r j =>
              rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨fun _ => Or.inl rfl, fun _ => hmem_one⟩
              · exact ⟨fun h => absurd h hr1, fun h => by rcases h with h | h <;> cases h⟩
              · exact ⟨fun h => absurd h hr2, fun h => by rcases h with h | h <;> cases h⟩
              · exact ⟨fun h => absurd h hr3, fun h => by rcases h with h | h <;> cases h⟩
              · exact ⟨fun h => absurd h hr4, fun h => by rcases h with h | h <;> cases h⟩
              · exact ⟨fun h => absurd h hr5, fun h => by rcases h with h | h <;> cases h⟩
            | sr j =>
              refine ⟨fun hj => Or.inr (by rw [huniq j hj]), fun h => ?_⟩
              rcases h with h | h
              · cases h
              · injection h with hji
                rw [hji]
                exact hi
          have hk_ev_odd : (∃ k : ZMod 6, i = 0 - 2 * k) ∨ (∃ k : ZMod 6, i = 1 - 2 * k) := by
            rcases z6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl ⟨0, by decide⟩
            · exact Or.inr ⟨0, by decide⟩
            · exact Or.inl ⟨2, by decide⟩
            · exact Or.inr ⟨2, by decide⟩
            · exact Or.inl ⟨1, by decide⟩
            · exact Or.inr ⟨1, by decide⟩
          rcases hk_ev_odd with ⟨k, hk⟩ | ⟨k, hk⟩
          · right; right; left
            refine ⟨.r k, ?_⟩
            ext x
            rw [hsr_iff]
            simp only [Subgroup.mem_map]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨.r 0, Or.inl rfl, d_conj_r 0 k⟩
              · exact ⟨.sr 0, Or.inr rfl, by
                  change MulAut.conj (.r k : D6) (.sr 0) = .sr i
                  rw [d_conj_sr, hk]⟩
            · rintro ⟨y, hy, rfl⟩
              rcases hy with rfl | rfl
              · exact Or.inl (d_conj_r 0 k)
              · exact Or.inr (by
                  change MulAut.conj (.r k : D6) (.sr 0) = .sr i
                  rw [d_conj_sr, hk])
          · right; right; right; left
            refine ⟨.r k, ?_⟩
            ext x
            rw [hsr_iff]
            simp only [Subgroup.mem_map]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨.r 0, Or.inl rfl, d_conj_r 0 k⟩
              · exact ⟨.sr 1, Or.inr rfl, by
                  change MulAut.conj (.r k : D6) (.sr 1) = .sr i
                  rw [d_conj_sr, hk]⟩
            · rintro ⟨y, hy, rfl⟩
              rcases hy with rfl | rfl
              · exact Or.inl (d_conj_r 0 k)
              · exact Or.inr (by
                  change MulAut.conj (.r k : D6) (.sr 1) = .sr i
                  rw [d_conj_sr, hk])
        · left
          ext x
          simp only [Subgroup.mem_bot]
          cases x with
          | r j =>
            rcases z6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨fun _ => rfl, fun _ => hmem_one⟩
            · exact ⟨fun h => absurd h hr1, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr2, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr3, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr4, fun h => absurd h (by decide)⟩
            · exact ⟨fun h => absurd h hr5, fun h => absurd h (by decide)⟩
          | sr j => exact ⟨fun h => False.elim (hsr ⟨j, h⟩), fun h => by cases h⟩

/-! ### Part 2: Explicit `MulEquiv`s for the concrete subgroups of `D6` -/

private def dC2c_equiv : dC2c ≃* Multiplicative (ZMod 2) where
  toFun x := if x.1 = .r 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  invFun y := if Multiplicative.toAdd y = 0 then ⟨.r 0, Or.inl rfl⟩ else ⟨.r 3, Or.inr rfl⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl <;> decide
  right_inv := by
    intro y
    have hy : y = Multiplicative.ofAdd (Multiplicative.toAdd y) := rfl
    rcases z2_cases (Multiplicative.toAdd y) with h | h
    · rw [hy, h]; decide
    · rw [hy, h]; decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private def dC3_equiv : dC3 ≃* Multiplicative (ZMod 3) where
  toFun x :=
    if x.1 = .r 0 then Multiplicative.ofAdd 0
    else if x.1 = .r 2 then Multiplicative.ofAdd 1
    else Multiplicative.ofAdd 2
  invFun y :=
    if Multiplicative.toAdd y = 0 then ⟨.r 0, Or.inl rfl⟩
    else if Multiplicative.toAdd y = 1 then ⟨.r 2, Or.inr (Or.inl rfl)⟩
    else ⟨.r 4, Or.inr (Or.inr rfl)⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl <;> decide
  right_inv := by
    intro y
    have hy : y = Multiplicative.ofAdd (Multiplicative.toAdd y) := rfl
    rcases z3_cases (Multiplicative.toAdd y) with h | h | h
    · rw [hy, h]; decide
    · rw [hy, h]; decide
    · rw [hy, h]; decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

private def dV4_equiv : dV4 ≃* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x :=
    if x.1 = .r 0 then Multiplicative.ofAdd (0, 0)
    else if x.1 = .r 3 then Multiplicative.ofAdd (1, 0)
    else if x.1 = .sr 0 then Multiplicative.ofAdd (0, 1)
    else Multiplicative.ofAdd (1, 1)
  invFun y :=
    let p := Multiplicative.toAdd y
    if p.2 = 0 then
      if p.1 = 0 then ⟨.r 0, Or.inl rfl⟩ else ⟨.r 3, Or.inr (Or.inl rfl)⟩
    else
      if p.1 = 0 then ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl))⟩ else ⟨.sr 3, Or.inr (Or.inr (Or.inr rfl))⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  right_inv := by
    intro y
    have hy : y = Multiplicative.ofAdd (Multiplicative.toAdd y) := rfl
    have hp : Multiplicative.toAdd y = ((Multiplicative.toAdd y).1, (Multiplicative.toAdd y).2) := rfl
    rcases z2_cases (Multiplicative.toAdd y).1 with h1 | h1 <;>
      rcases z2_cases (Multiplicative.toAdd y).2 with h2 | h2
    · rw [hy, hp, h1, h2]; decide
    · rw [hy, hp, h1, h2]; decide
    · rw [hy, hp, h1, h2]; decide
    · rw [hy, hp, h1, h2]; decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide

private def dC6_equiv : dC6 ≃* Multiplicative (ZMod 6) where
  toFun x :=
    match x.1 with
    | .r i => Multiplicative.ofAdd i
    | .sr _ => Multiplicative.ofAdd 0
  invFun y := ⟨.r (Multiplicative.toAdd y), ⟨Multiplicative.toAdd y, rfl⟩⟩
  left_inv := by
    rintro ⟨x, i, rfl⟩
    rfl
  right_inv := by
    intro y
    rfl
  map_mul' := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    rfl

private def s3_c : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

private def s3_s : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2

private def dS3_0_equiv : dS3_0 ≃* Equiv.Perm (Fin 3) where
  toFun x :=
    if x.1 = .r 0 then 1
    else if x.1 = .r 2 then s3_c
    else if x.1 = .r 4 then s3_c * s3_c
    else if x.1 = .sr 0 then s3_s
    else if x.1 = .sr 2 then s3_s * s3_c
    else s3_s * (s3_c * s3_c)
  invFun σ :=
    if σ = 1 then ⟨.r 0, by decide⟩
    else if σ = s3_c then ⟨.r 2, by decide⟩
    else if σ = s3_c * s3_c then ⟨.r 4, by decide⟩
    else if σ = s3_s then ⟨.sr 0, by decide⟩
    else if σ = s3_s * s3_c then ⟨.sr 2, by decide⟩
    else ⟨.sr 4, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  right_inv := by
    intro σ
    have h6 : σ = 1 ∨ σ = s3_c ∨ σ = s3_c * s3_c ∨ σ = s3_s ∨ σ = s3_s * s3_c ∨
        σ = s3_s * (s3_c * s3_c) := by revert σ; decide
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma d_card_dBot : Nat.card (⊥ : Subgroup D6) = 1 := by simp
private lemma d_card_dC2c : Nat.card dC2c = 2 := by
  rw [Nat.card_congr dC2c_equiv.toEquiv]; simp
private lemma d_card_dC2_0 : Nat.card dC2_0 = 2 := by
  have h : Fintype.card dC2_0 = 2 := by decide
  rw [Nat.card_eq_fintype_card, h]
private lemma d_card_dC2_1 : Nat.card dC2_1 = 2 := by
  have h : Fintype.card dC2_1 = 2 := by decide
  rw [Nat.card_eq_fintype_card, h]
private lemma d_card_dC3 : Nat.card dC3 = 3 := by
  rw [Nat.card_congr dC3_equiv.toEquiv]; simp
private lemma d_card_dV4 : Nat.card dV4 = 4 := by
  rw [Nat.card_congr dV4_equiv.toEquiv]; simp
private lemma d_card_dC6 : Nat.card dC6 = 6 := by
  rw [Nat.card_congr dC6_equiv.toEquiv]; simp
private lemma d_card_dS3_0 : Nat.card dS3_0 = 6 := by
  rw [Nat.card_congr dS3_0_equiv.toEquiv, Nat.card_eq_fintype_card]
  decide
private lemma d_card_dS3_1 : Nat.card dS3_1 = 6 := by
  have h : Fintype.card dS3_1 = 6 := by decide
  rw [Nat.card_eq_fintype_card, h]
private lemma d_card_dTop : Nat.card (⊤ : Subgroup D6) = 12 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

private lemma d_not_comm_S3 : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide

private lemma dC6_not_iso_S3 : ¬ Nonempty (dC6 ≃* Equiv.Perm (Fin 3)) := by
  rintro ⟨e⟩
  apply d_not_comm_S3
  intro x y
  have hcomm : ∀ a b : dC6, a * b = b * a := fun a b => by
    apply dC6_equiv.injective
    rw [map_mul, map_mul, mul_comm]
  have := congrArg e (hcomm (e.symm x) (e.symm y))
  simpa using this

private lemma d_card_4_conj_dV4 (K : Subgroup D6) (h4 : Nat.card K = 4) :
    ∃ g : D6, K = dV4.map (MulAut.conj g).toMonoidHom := by
  have hcard_map : ∀ (L : Subgroup D6) (g : D6),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases d_classify K with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | rfl | h | rfl | rfl | rfl | rfl
  · rw [d_card_dBot] at h4; omega
  · rw [d_card_dC2c] at h4; omega
  · rw [hcard_map, d_card_dC2_0] at h4; omega
  · rw [hcard_map, d_card_dC2_1] at h4; omega
  · rw [d_card_dC3] at h4; omega
  · exact h
  · rw [d_card_dC6] at h4; omega
  · rw [d_card_dS3_0] at h4; omega
  · rw [d_card_dS3_1] at h4; omega
  · rw [d_card_dTop] at h4; omega

private lemma d_card_3_eq_dC3 (K : Subgroup D6) (h3 : Nat.card K = 3) : K = dC3 := by
  have hcard_map : ∀ (L : Subgroup D6) (g : D6),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases d_classify K with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨g, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [d_card_dBot] at h3; omega
  · rw [d_card_dC2c] at h3; omega
  · rw [hcard_map, d_card_dC2_0] at h3; omega
  · rw [hcard_map, d_card_dC2_1] at h3; omega
  · rfl
  · rw [hcard_map, d_card_dV4] at h3; omega
  · rw [d_card_dC6] at h3; omega
  · rw [d_card_dS3_0] at h3; omega
  · rw [d_card_dS3_1] at h3; omega
  · rw [d_card_dTop] at h3; omega

private lemma d_iso_S3_cases (K : Subgroup D6) (he : Nonempty (K ≃* Equiv.Perm (Fin 3))) :
    K = dS3_0 ∨ K = dS3_1 := by
  obtain ⟨e⟩ := he
  have h6 : Nat.card K = 6 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide
  have hcard_map : ∀ (L : Subgroup D6) (g : D6),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases d_classify K with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | rfl | ⟨g, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [d_card_dBot] at h6; omega
  · rw [d_card_dC2c] at h6; omega
  · rw [hcard_map, d_card_dC2_0] at h6; omega
  · rw [hcard_map, d_card_dC2_1] at h6; omega
  · rw [d_card_dC3] at h6; omega
  · rw [hcard_map, d_card_dV4] at h6; omega
  · exact absurd ⟨e⟩ dC6_not_iso_S3
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rw [d_card_dTop] at h6; omega

/-! ### Part 3: Concrete subgroups and classification of `alternatingGroup (Fin 4)` via `V4 ⋊ C3` -/

private def a1_perm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def a2_perm : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def a3v_perm : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
private def c0_perm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private lemma sign_a1_perm : Equiv.Perm.sign a1_perm = 1 := by simp [a1_perm]
private lemma sign_a2_perm : Equiv.Perm.sign a2_perm = 1 := by simp [a2_perm]
private lemma sign_a3v_perm : Equiv.Perm.sign a3v_perm = 1 := by simp [a3v_perm]
private lemma sign_c0_perm : Equiv.Perm.sign c0_perm = 1 := by simp [c0_perm]

private def a1 : A4 := ⟨a1_perm, Equiv.Perm.mem_alternatingGroup.mpr sign_a1_perm⟩
private def a2 : A4 := ⟨a2_perm, Equiv.Perm.mem_alternatingGroup.mpr sign_a2_perm⟩
private def a3v : A4 := ⟨a3v_perm, Equiv.Perm.mem_alternatingGroup.mpr sign_a3v_perm⟩
private def c0 : A4 := ⟨c0_perm, Equiv.Perm.mem_alternatingGroup.mpr sign_c0_perm⟩

private lemma a4_ext {x y : A4} (h : ∀ i : Fin 4, x.1 i = y.1 i) : x = y :=
  Subtype.ext (Equiv.ext h)

private lemma a1_sq : a1 * a1 = 1 := a4_ext fun i => by fin_cases i <;> decide
private lemma a2_sq : a2 * a2 = 1 := a4_ext fun i => by fin_cases i <;> decide
private lemma a3v_sq : a3v * a3v = 1 := a4_ext fun i => by fin_cases i <;> decide
private lemma a1_mul_a2 : a1 * a2 = a3v := a4_ext fun i => by fin_cases i <;> decide
private lemma a2_mul_a1 : a2 * a1 = a3v := a4_ext fun i => by fin_cases i <;> decide
private lemma a2_mul_a3v : a2 * a3v = a1 := a4_ext fun i => by fin_cases i <;> decide
private lemma a3v_mul_a2 : a3v * a2 = a1 := a4_ext fun i => by fin_cases i <;> decide
private lemma a3v_mul_a1 : a3v * a1 = a2 := a4_ext fun i => by fin_cases i <;> decide
private lemma a1_mul_a3v : a1 * a3v = a2 := a4_ext fun i => by fin_cases i <;> decide
private lemma c0_cube : c0 * (c0 * c0) = 1 := a4_ext fun i => by fin_cases i <;> decide
private lemma c0_inv_eq : c0⁻¹ = c0 * c0 := by
  rw [inv_eq_iff_mul_eq_one, c0_cube]
private lemma c0_conj_a1 : c0 * a1 * c0⁻¹ = a3v := by
  rw [c0_inv_eq]; exact a4_ext fun i => by fin_cases i <;> decide
private lemma a1_ne_one : a1 ≠ 1 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma a2_ne_one : a2 ≠ 1 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma a3v_ne_one : a3v ≠ 1 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma a1_ne_a2 : a1 ≠ a2 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma a1_ne_a3v : a1 ≠ a3v := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma a2_ne_a3v : a2 ≠ a3v := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma c0_ne_one : c0 ≠ 1 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma c0_sq_ne_one : c0 * c0 ≠ 1 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide
private lemma c0_ne_c0_sq : c0 ≠ c0 * c0 := fun h => by
  have := congrArg (fun x : A4 => x.1 0) h; revert this; decide

private lemma a4_fix3_cases (y : A4) (hy3 : y.1 3 = 3) :
    y = 1 ∨ y = c0 ∨ y = c0 * c0 := by
  have hne3 : ∀ i : Fin 4, i ≠ 3 → y.1 i ≠ 3 := fun i hi heq =>
    hi (y.1.injective (heq.trans hy3.symm))
  have h0_ne3 : y.1 0 ≠ 3 := hne3 0 (by decide)
  have h1_ne3 : y.1 1 ≠ 3 := hne3 1 (by decide)
  have h2_ne3 : y.1 2 ≠ 3 := hne3 2 (by decide)
  have h01 : y.1 0 ≠ y.1 1 := fun h => by have := y.1.injective h; exact absurd this (by decide)
  have h02 : y.1 0 ≠ y.1 2 := fun h => by have := y.1.injective h; exact absurd this (by decide)
  have h12 : y.1 1 ≠ y.1 2 := fun h => by have := y.1.injective h; exact absurd this (by decide)
  have hsign : Equiv.Perm.sign y.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp y.2
  have h_not_swap : ∀ a b : Fin 4, a ≠ b → y.1 ≠ Equiv.swap a b := fun a b hab heq => by
    rw [heq, Equiv.Perm.sign_swap hab] at hsign
    exact absurd hsign (by decide)
  have hfin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have heq4 : ∀ (σ : Equiv.Perm (Fin 4)),
      y.1 0 = σ 0 → y.1 1 = σ 1 → y.1 2 = σ 2 → y.1 3 = σ 3 → y.1 = σ := fun σ e0 e1 e2 e3 =>
    Equiv.ext fun i => by
      rcases hfin4 i with rfl | rfl | rfl | rfl
      · exact e0
      · exact e1
      · exact e2
      · exact e3
  rcases hfin4 (y.1 0) with h0 | h0 | h0 | h0 <;>
    rcases hfin4 (y.1 1) with h1 | h1 | h1 | h1 <;>
    rcases hfin4 (y.1 2) with h2 | h2 | h2 | h2
  all_goals try exact absurd h0 h0_ne3
  all_goals try exact absurd h1 h1_ne3
  all_goals try exact absurd h2 h2_ne3
  all_goals try exact absurd (h0.trans h1.symm) h01
  all_goals try exact absurd (h0.trans h2.symm) h02
  all_goals try exact absurd (h1.trans h2.symm) h12
  · left
    exact Subtype.ext (heq4 1 (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))
  · exfalso
    exact h_not_swap 1 2 (by decide)
      (heq4 _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))
  · exfalso
    exact h_not_swap 0 1 (by decide)
      (heq4 _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))
  · right; left
    exact Subtype.ext (heq4 c0.1 (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))
  · right; right
    exact Subtype.ext (heq4 (c0 * c0).1 (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))
  · exfalso
    exact h_not_swap 0 2 (by decide)
      (heq4 _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide) (by rw [hy3]; decide))

private def v4Elem (k : Fin 4) : A4 :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3v

private def c3Elem (j : Fin 3) : A4 :=
  match j with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => c0
  | ⟨2, _⟩ => c0 * c0

private lemma a4_decomp (x : A4) :
    ∃ (k : Fin 4) (j : Fin 3), x = v4Elem k * c3Elem j := by
  have hfin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hstep : ∀ (k : Fin 4), (v4Elem k * x).1 3 = 3 → v4Elem k * v4Elem k = 1 →
      ∃ j : Fin 3, x = v4Elem k * c3Elem j := by
    intro k h3 hsq
    rcases a4_fix3_cases (v4Elem k * x) h3 with hy | hy | hy
    · refine ⟨0, ?_⟩
      calc x = (v4Elem k * v4Elem k) * x := by rw [hsq, one_mul]
        _ = v4Elem k * (v4Elem k * x) := mul_assoc _ _ _
        _ = v4Elem k * c3Elem 0 := by rw [hy]; rfl
    · refine ⟨1, ?_⟩
      calc x = (v4Elem k * v4Elem k) * x := by rw [hsq, one_mul]
        _ = v4Elem k * (v4Elem k * x) := mul_assoc _ _ _
        _ = v4Elem k * c3Elem 1 := by rw [hy]; rfl
    · refine ⟨2, ?_⟩
      calc x = (v4Elem k * v4Elem k) * x := by rw [hsq, one_mul]
        _ = v4Elem k * (v4Elem k * x) := mul_assoc _ _ _
        _ = v4Elem k * c3Elem 2 := by rw [hy]; rfl
  rcases hfin4 (x.1 3) with h3 | h3 | h3 | h3
  · obtain ⟨j, hj⟩ := hstep 3 (by change a3v_perm (x.1 3) = 3; rw [h3]; decide) a3v_sq
    exact ⟨3, j, hj⟩
  · obtain ⟨j, hj⟩ := hstep 2 (by change a2_perm (x.1 3) = 3; rw [h3]; decide) a2_sq
    exact ⟨2, j, hj⟩
  · obtain ⟨j, hj⟩ := hstep 1 (by change a1_perm (x.1 3) = 3; rw [h3]; decide) a1_sq
    exact ⟨1, j, hj⟩
  · obtain ⟨j, hj⟩ := hstep 0 (by simpa [v4Elem] using h3) (one_mul 1)
    exact ⟨0, j, hj⟩

private lemma v4_mul_c3_inj : Function.Injective (fun p : Fin 4 × Fin 3 => v4Elem p.1 * c3Elem p.2) := by
  rintro ⟨k1, j1⟩ ⟨k2, j2⟩ h
  have h3 : (v4Elem k1 * c3Elem j1).1 3 = (v4Elem k2 * c3Elem j2).1 3 := congrArg (fun x : A4 => x.1 3) h
  have hc3_fix3 : ∀ j : Fin 3, (c3Elem j).1 3 = 3 := fun j => by
    fin_cases j <;> decide
  have hk_eq : k1 = k2 := by
    change (v4Elem k1).1 ((c3Elem j1).1 3) = (v4Elem k2).1 ((c3Elem j2).1 3) at h3
    rw [hc3_fix3 j1, hc3_fix3 j2] at h3
    fin_cases k1 <;> fin_cases k2 <;> first | rfl | (exfalso; revert h3; decide)
  subst hk_eq
  have hj : c3Elem j1 = c3Elem j2 := mul_left_cancel h
  have hj_eq : j1 = j2 := by
    fin_cases j1 <;> fin_cases j2 <;> simp [c3Elem] at hj ⊢
    all_goals first
      | exact absurd hj.symm c0_ne_one
      | exact absurd hj c0_ne_one
      | exact absurd hj.symm c0_sq_ne_one
      | exact absurd hj c0_sq_ne_one
  subst hj_eq
  rfl

private noncomputable def a4_equiv_prod : (Fin 4 × Fin 3) ≃ A4 :=
  Equiv.ofBijective (fun p => v4Elem p.1 * c3Elem p.2)
    ⟨v4_mul_c3_inj, fun x => let ⟨k, j, h⟩ := a4_decomp x; ⟨(k, j), h.symm⟩⟩

private lemma a4_card_eq_12 : Nat.card A4 = 12 := by
  rw [← Nat.card_congr a4_equiv_prod, Nat.card_eq_fintype_card]
  decide

private def aV4 : Subgroup A4 where
  carrier := { x | x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3v }
  mul_mem' := by
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · simp
    · simp
    · rw [a1_sq]; simp
    · rw [a1_mul_a2]; simp
    · rw [a1_mul_a3v]; simp
    · simp
    · rw [a2_mul_a1]; simp
    · rw [a2_sq]; simp
    · rw [a2_mul_a3v]; simp
    · simp
    · rw [a3v_mul_a1]; simp
    · rw [a3v_mul_a2]; simp
    · rw [a3v_sq]; simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl | rfl | rfl)
    · simp
    · rw [inv_eq_iff_mul_eq_one.mpr a1_sq]; simp
    · rw [inv_eq_iff_mul_eq_one.mpr a2_sq]; simp
    · rw [inv_eq_iff_mul_eq_one.mpr a3v_sq]; simp

private def aC2 : Subgroup A4 where
  carrier := { x | x = 1 ∨ x = a1 }
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · rw [a1_sq]; simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · rw [inv_eq_iff_mul_eq_one.mpr a1_sq]; simp

private def aC3 : Subgroup A4 where
  carrier := { x | x = 1 ∨ x = c0 ∨ x = c0 * c0 }
  mul_mem' := by
    rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · simp
    · simp
    · rw [c0_cube]; simp
    · simp
    · have : c0 * c0 * c0 = 1 := by rw [mul_assoc, c0_cube]
      rw [this]; simp
    · have : c0 * c0 * (c0 * c0) = c0 := by
        calc c0 * c0 * (c0 * c0) = (c0 * (c0 * c0)) * c0 := by group
          _ = c0 := by rw [c0_cube, one_mul]
      rw [this]; simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl | rfl)
    · simp
    · rw [c0_inv_eq]; simp
    · have : (c0 * c0)⁻¹ = c0 := by
        rw [inv_eq_iff_mul_eq_one, mul_assoc, c0_cube]
      rw [this]; simp

private lemma v4Elem_mem_aV4 (k : Fin 4) : v4Elem k ∈ aV4 := by
  fin_cases k <;> simp [v4Elem, aV4]

private lemma aV4_sq_eq_one {x : A4} (hx : x ∈ aV4) : x * x = 1 := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact one_mul 1
  · exact a1_sq
  · exact a2_sq
  · exact a3v_sq

private lemma a4_sq_eq_one_iff (x : A4) : x * x = 1 ↔ x ∈ aV4 := by
  constructor
  · intro hx
    obtain ⟨k, j, rfl⟩ := a4_decomp x
    fin_cases j
    · simpa [c3Elem] using v4Elem_mem_aV4 k
    · exfalso
      have hne : v4Elem k * c0 * (v4Elem k * c0) ≠ 1 := by
        fin_cases k
        · simpa [v4Elem] using c0_sq_ne_one
        · intro h; have := congrArg (fun z : A4 => z.1 1) h; revert this; decide
        · intro h; have := congrArg (fun z : A4 => z.1 0) h; revert this; decide
        · intro h; have := congrArg (fun z : A4 => z.1 0) h; revert this; decide
      exact hne hx
    · exfalso
      have hne : v4Elem k * (c0 * c0) * (v4Elem k * (c0 * c0)) ≠ 1 := by
        fin_cases k
        · intro h; have := congrArg (fun z : A4 => z.1 0) h; revert this; decide
        · intro h; have := congrArg (fun z : A4 => z.1 0) h; revert this; decide
        · intro h; have := congrArg (fun z : A4 => z.1 1) h; revert this; decide
        · intro h; have := congrArg (fun z : A4 => z.1 0) h; revert this; decide
      exact hne hx
  · exact aV4_sq_eq_one

private lemma a4_cube_of_not_aV4 (k : Fin 4) :
    (v4Elem k * c0) ^ 3 = 1 ∧ (v4Elem k * (c0 * c0)) ^ 3 = 1 := by
  fin_cases k <;> constructor <;> exact a4_ext fun i => by fin_cases i <;> decide

private lemma a4_no_order6 : ∀ x : A4, x ^ 2 = 1 ∨ x ^ 3 = 1 := by
  intro x
  obtain ⟨k, j, rfl⟩ := a4_decomp x
  fin_cases j
  · left; simpa [c3Elem, pow_two] using aV4_sq_eq_one (v4Elem_mem_aV4 k)
  · right; exact (a4_cube_of_not_aV4 k).1
  · right; exact (a4_cube_of_not_aV4 k).2

private lemma a4_involution_conj (x : A4) (hx : x ∈ aV4) (hx1 : x ≠ 1) :
    ∃ g : A4, MulAut.conj g a1 = x := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact absurd rfl hx1
  · exact ⟨1, by simp⟩
  · refine ⟨c0 * c0, ?_⟩
    change c0 * c0 * a1 * (c0 * c0)⁻¹ = a2
    have hinv : (c0 * c0)⁻¹ = c0 := by rw [inv_eq_iff_mul_eq_one, mul_assoc, c0_cube]
    rw [hinv]
    exact a4_ext fun i => by fin_cases i <;> decide
  · exact ⟨c0, c0_conj_a1⟩

private lemma a4_two_involutions_gen (x y : A4) (hx : x ∈ aV4) (hx1 : x ≠ 1)
    (hy : y ∈ aV4) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    ∀ z ∈ aV4, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
  intro z hz
  rcases hx with rfl | rfl | rfl | rfl
  · exact absurd rfl hx1
  · rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hy1
    · exact absurd rfl hxy
    · rw [a1_mul_a2]; exact hz
    · rw [a1_mul_a3v]; rcases hz with rfl | rfl | rfl | rfl <;> tauto
  · rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hy1
    · rw [a2_mul_a1]; rcases hz with rfl | rfl | rfl | rfl <;> tauto
    · exact absurd rfl hxy
    · rw [a2_mul_a3v]; rcases hz with rfl | rfl | rfl | rfl <;> tauto
  · rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hy1
    · rw [a3v_mul_a1]; rcases hz with rfl | rfl | rfl | rfl <;> tauto
    · rw [a3v_mul_a2]; rcases hz with rfl | rfl | rfl | rfl <;> tauto
    · exact absurd rfl hxy

private lemma a4_three_cycle_conj (c : A4) (hc : c ∉ aV4) :
    ∃ g : A4, MulAut.conj g c0 = c ∨ MulAut.conj g c0 = c * c := by
  obtain ⟨k, j, rfl⟩ := a4_decomp c
  have h1 : ∀ k' : Fin 4, ∃ g : A4, MulAut.conj g c0 = v4Elem k' * c0 := fun k' => by
    fin_cases k'
    · exact ⟨1, by simp [v4Elem]⟩
    · refine ⟨a3v, ?_⟩
      change a3v * c0 * a3v⁻¹ = a1 * c0
      rw [inv_eq_iff_mul_eq_one.mpr a3v_sq]
      exact a4_ext fun i => by fin_cases i <;> decide
    · refine ⟨a1, ?_⟩
      change a1 * c0 * a1⁻¹ = a2 * c0
      rw [inv_eq_iff_mul_eq_one.mpr a1_sq]
      exact a4_ext fun i => by fin_cases i <;> decide
    · refine ⟨a2, ?_⟩
      change a2 * c0 * a2⁻¹ = a3v * c0
      rw [inv_eq_iff_mul_eq_one.mpr a2_sq]
      exact a4_ext fun i => by fin_cases i <;> decide
  fin_cases j
  · exact absurd (by simpa [c3Elem] using v4Elem_mem_aV4 k) hc
  · obtain ⟨g, hg⟩ := h1 k
    exact ⟨g, Or.inl hg⟩
  · have hsq_in : ∃ k' : Fin 4, (v4Elem k * (c0 * c0)) * (v4Elem k * (c0 * c0)) = v4Elem k' * c0 := by
      fin_cases k
      · exact ⟨0, a4_ext fun i => by fin_cases i <;> decide⟩
      · exact ⟨3, a4_ext fun i => by fin_cases i <;> decide⟩
      · exact ⟨1, a4_ext fun i => by fin_cases i <;> decide⟩
      · exact ⟨2, a4_ext fun i => by fin_cases i <;> decide⟩
    obtain ⟨k', hk'⟩ := hsq_in
    obtain ⟨g, hg⟩ := h1 k'
    exact ⟨g, Or.inr (hg.trans hk'.symm)⟩

private lemma a4_three_cycle_conj_v4 (c v : A4) (hc : c ∉ aV4) (hv : v ∈ aV4) (hv1 : v ≠ 1) :
    ∀ w ∈ aV4, w = 1 ∨ w = v ∨ w = c * v * c⁻¹ ∨ w = (c * c) * v * (c * c)⁻¹ := by
  obtain ⟨k, j, rfl⟩ := a4_decomp c
  intro w hw
  fin_cases j
  · exact absurd (by simpa [c3Elem] using v4Elem_mem_aV4 k) hc
  · have hcinv : (v4Elem k * c0)⁻¹ = (v4Elem k * c0) * (v4Elem k * c0) := by
      rw [inv_eq_iff_mul_eq_one]
      have h3 := (a4_cube_of_not_aV4 k).1
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    have hc2inv : (v4Elem k * c0 * (v4Elem k * c0))⁻¹ = v4Elem k * c0 := by
      rw [inv_eq_iff_mul_eq_one]
      have h3 := (a4_cube_of_not_aV4 k).1
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    change w = 1 ∨ w = v ∨ w = (v4Elem k * c0) * v * (v4Elem k * c0)⁻¹ ∨
      w = (v4Elem k * c0 * (v4Elem k * c0)) * v * (v4Elem k * c0 * (v4Elem k * c0))⁻¹
    rw [hcinv, hc2inv]
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    all_goals rcases hw with rfl | rfl | rfl | rfl
    all_goals try exact Or.inl rfl
    all_goals try exact Or.inr (Or.inl rfl)
    all_goals fin_cases k
    all_goals first
      | (apply Or.inr; apply Or.inr; apply Or.inl; apply a4_ext; intro i; fin_cases i <;> decide)
      | (apply Or.inr; apply Or.inr; apply Or.inr; apply a4_ext; intro i; fin_cases i <;> decide)
  · have hcinv : (v4Elem k * (c0 * c0))⁻¹ = (v4Elem k * (c0 * c0)) * (v4Elem k * (c0 * c0)) := by
      rw [inv_eq_iff_mul_eq_one]
      have h3 := (a4_cube_of_not_aV4 k).2
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    have hc2inv : (v4Elem k * (c0 * c0) * (v4Elem k * (c0 * c0)))⁻¹ = v4Elem k * (c0 * c0) := by
      rw [inv_eq_iff_mul_eq_one]
      have h3 := (a4_cube_of_not_aV4 k).2
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    change w = 1 ∨ w = v ∨ w = (v4Elem k * (c0 * c0)) * v * (v4Elem k * (c0 * c0))⁻¹ ∨
      w = (v4Elem k * (c0 * c0) * (v4Elem k * (c0 * c0))) * v * (v4Elem k * (c0 * c0) * (v4Elem k * (c0 * c0)))⁻¹
    rw [hcinv, hc2inv]
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    all_goals rcases hw with rfl | rfl | rfl | rfl
    all_goals try exact Or.inl rfl
    all_goals try exact Or.inr (Or.inl rfl)
    all_goals fin_cases k
    all_goals first
      | (apply Or.inr; apply Or.inr; apply Or.inl; apply a4_ext; intro i; fin_cases i <;> decide)
      | (apply Or.inr; apply Or.inr; apply Or.inr; apply a4_ext; intro i; fin_cases i <;> decide)

private lemma a4_v4_and_three_cycle_cover (c : A4) (hc : c ∉ aV4) (z : A4) :
    ∃ w ∈ aV4, z = w ∨ z = w * c ∨ z = w * (c * c) := by
  obtain ⟨k, j, rfl⟩ := a4_decomp c
  obtain ⟨kz, jz, rfl⟩ := a4_decomp z
  have h1 : ∀ (k0 : Fin 4), ∃ w ∈ aV4, v4Elem kz * c0 = w * (v4Elem k0 * c0) := fun k0 => by
    refine ⟨v4Elem kz * v4Elem k0, aV4.mul_mem (v4Elem_mem_aV4 kz) (v4Elem_mem_aV4 k0), ?_⟩
    rw [mul_assoc, ← mul_assoc (v4Elem k0), aV4_sq_eq_one (v4Elem_mem_aV4 k0), one_mul]
  have h2 : ∀ (k0 : Fin 4), ∃ w ∈ aV4, v4Elem kz * (c0 * c0) = w * (v4Elem k0 * (c0 * c0)) := fun k0 => by
    refine ⟨v4Elem kz * v4Elem k0, aV4.mul_mem (v4Elem_mem_aV4 kz) (v4Elem_mem_aV4 k0), ?_⟩
    rw [mul_assoc, ← mul_assoc (v4Elem k0), aV4_sq_eq_one (v4Elem_mem_aV4 k0), one_mul]
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hfin3 j with rfl | rfl | rfl
  · exact absurd (by simpa [c3Elem] using v4Elem_mem_aV4 k) hc
  · rcases hfin3 jz with rfl | rfl | rfl <;> dsimp only [c3Elem]
    · exact ⟨v4Elem kz, v4Elem_mem_aV4 kz, Or.inl (mul_one _)⟩
    · obtain ⟨w, hw, heq⟩ := h1 k
      exact ⟨w, hw, Or.inr (Or.inl heq)⟩
    · have hsq : ∃ k2 : Fin 4, (v4Elem k * c0) * (v4Elem k * c0) = v4Elem k2 * (c0 * c0) := by
        fin_cases k
        · exact ⟨0, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨2, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨3, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨1, a4_ext fun i => by fin_cases i <;> decide⟩
      obtain ⟨k2, hk2⟩ := hsq
      obtain ⟨w, hw, heq⟩ := h2 k2
      exact ⟨w, hw, Or.inr (Or.inr (by rw [hk2]; exact heq))⟩
  · rcases hfin3 jz with rfl | rfl | rfl <;> dsimp only [c3Elem]
    · exact ⟨v4Elem kz, v4Elem_mem_aV4 kz, Or.inl (mul_one _)⟩
    · have hsq : ∃ k2 : Fin 4, (v4Elem k * (c0 * c0)) * (v4Elem k * (c0 * c0)) = v4Elem k2 * c0 := by
        fin_cases k
        · exact ⟨0, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨3, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨1, a4_ext fun i => by fin_cases i <;> decide⟩
        · exact ⟨2, a4_ext fun i => by fin_cases i <;> decide⟩
      obtain ⟨k2, hk2⟩ := hsq
      obtain ⟨w, hw, heq⟩ := h1 k2
      exact ⟨w, hw, Or.inr (Or.inr (by rw [hk2]; exact heq))⟩
    · obtain ⟨w, hw, heq⟩ := h2 k
      exact ⟨w, hw, Or.inr (Or.inl heq)⟩

private lemma a_classify (K : Subgroup A4) :
    K = ⊥ ∨
    (∃ g : A4, K = aC2.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g : A4, K = aC3.map (MulAut.conj g).toMonoidHom) ∨
    K = aV4 ∨
    K = ⊤ := by
  by_cases hc : ∃ c ∈ K, c ∉ aV4
  · obtain ⟨c, hcK, hcnot⟩ := hc
    have hc2K : c * c ∈ K := K.mul_mem hcK hcK
    have hc3 : c * (c * c) = 1 := by
      have h := a4_no_order6 c
      rcases h with h2 | h3
      · exfalso; exact hcnot ((a4_sq_eq_one_iff c).mp (by simpa [pow_two] using h2))
      · simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    by_cases hex : ∃ y ∈ K, y ≠ 1 ∧ y ≠ c ∧ y ≠ c * c
    · obtain ⟨y, hyK, hy1, hyc, hyc2⟩ := hex
      have hinv : ∃ v ∈ K, v ∈ aV4 ∧ v ≠ 1 := by
        obtain ⟨w, hw, hyw⟩ := a4_v4_and_three_cycle_cover c hcnot y
        rcases hyw with rfl | rfl | rfl
        · exact ⟨y, hyK, hw, hy1⟩
        · refine ⟨w * c * (c * c), K.mul_mem hyK hc2K, ?_, ?_⟩
          · rw [mul_assoc, hc3, mul_one]; exact hw
          · intro h1
            have : w = 1 := by rwa [mul_assoc, hc3, mul_one] at h1
            exact hyc (by rw [this, one_mul])
        · refine ⟨w * (c * c) * c, K.mul_mem hyK hcK, ?_, ?_⟩
          · have hc3' : c * c * c = 1 := by rw [mul_assoc, hc3]
            rw [mul_assoc, hc3', mul_one]; exact hw
          · intro h1
            have hc3' : c * c * c = 1 := by rw [mul_assoc, hc3]
            have : w = 1 := by rwa [mul_assoc, hc3', mul_one] at h1
            exact hyc2 (by rw [this, one_mul])
      obtain ⟨v, hvK, hvV4, hv1⟩ := hinv
      have hV4_le : aV4 ≤ K := by
        intro w hw
        rcases a4_three_cycle_conj_v4 c v hcnot hvV4 hv1 w hw with rfl | rfl | rfl | rfl
        · exact K.one_mem
        · exact hvK
        · exact K.mul_mem (K.mul_mem hcK hvK) (K.inv_mem hcK)
        · exact K.mul_mem (K.mul_mem hc2K hvK) (K.inv_mem hc2K)
      right; right; right; right
      ext z; simp only [Subgroup.mem_top, iff_true]
      obtain ⟨w, hw, hzw⟩ := a4_v4_and_three_cycle_cover c hcnot z
      rcases hzw with rfl | rfl | rfl
      · exact hV4_le hw
      · exact K.mul_mem (hV4_le hw) hcK
      · exact K.mul_mem (hV4_le hw) hc2K
    · push Not at hex
      obtain ⟨g, hg⟩ := a4_three_cycle_conj c hcnot
      right; right; left
      refine ⟨g, ?_⟩
      ext z
      simp only [Subgroup.mem_map]
      constructor
      · intro hzK
        by_cases h1 : z = 1
        · exact ⟨1, Or.inl rfl, by simp [h1]⟩
        by_cases h2 : z = c
        · rcases hg with hg1 | hg2
          · exact ⟨c0, Or.inr (Or.inl rfl), by change MulAut.conj g c0 = z; rw [hg1, h2]⟩
          · refine ⟨c0 * c0, Or.inr (Or.inr rfl), ?_⟩
            change MulAut.conj g (c0 * c0) = z
            rw [map_mul, hg2, h2]
            calc c * c * (c * c) = (c * (c * c)) * c := by group
              _ = c := by rw [hc3, one_mul]
        · have h3 : z = c * c := hex z hzK h1 h2
          rcases hg with hg1 | hg2
          · refine ⟨c0 * c0, Or.inr (Or.inr rfl), ?_⟩
            change MulAut.conj g (c0 * c0) = z
            rw [map_mul, hg1, h3]
          · exact ⟨c0, Or.inr (Or.inl rfl), by change MulAut.conj g c0 = z; rw [hg2, h3]⟩
      · rintro ⟨w, hw, rfl⟩
        rcases hw with rfl | rfl | rfl
        · simp [K.one_mem]
        · change MulAut.conj g c0 ∈ K
          rcases hg with hg1 | hg2
          · rw [hg1]; exact hcK
          · rw [hg2]; exact hc2K
        · change MulAut.conj g (c0 * c0) ∈ K
          rw [map_mul]
          rcases hg with hg1 | hg2
          · rw [hg1]; exact hc2K
          · rw [hg2]
            have : c * c * (c * c) = c := by
              calc c * c * (c * c) = (c * (c * c)) * c := by group
                _ = c := by rw [hc3, one_mul]
            rw [this]; exact hcK
  · push Not at hc
    by_cases hx : ∃ x ∈ K, x ≠ 1
    · obtain ⟨x, hxK, hx1⟩ := hx
      by_cases hy : ∃ y ∈ K, y ≠ 1 ∧ y ≠ x
      · obtain ⟨y, hyK, hy1, hyx⟩ := hy
        right; right; right; left
        ext z
        constructor
        · intro hzK; exact hc z hzK
        · intro hzV4
          rcases a4_two_involutions_gen x y (hc x hxK) hx1 (hc y hyK) hy1 (Ne.symm hyx) z hzV4 with
            rfl | rfl | rfl | rfl
          · exact K.one_mem
          · exact hxK
          · exact hyK
          · exact K.mul_mem hxK hyK
      · push Not at hy
        obtain ⟨g, hg⟩ := a4_involution_conj x (hc x hxK) hx1
        right; left
        refine ⟨g, ?_⟩
        ext z
        simp only [Subgroup.mem_map]
        constructor
        · intro hzK
          by_cases h1 : z = 1
          · exact ⟨1, Or.inl rfl, by simp [h1]⟩
          · have hzx : z = x := hy z hzK h1
            exact ⟨a1, Or.inr rfl, by change MulAut.conj g a1 = z; rw [hg, hzx]⟩
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl
          · simp [K.one_mem]
          · change MulAut.conj g a1 ∈ K; rw [hg]; exact hxK
    · push Not at hx
      left
      ext z
      simp only [Subgroup.mem_bot]
      exact ⟨fun hz => hx z hz, fun h => by rw [h]; exact K.one_mem⟩

private lemma a_card_bot : Nat.card (⊥ : Subgroup A4) = 1 := by simp

private lemma a_card_aC2 : Nat.card aC2 = 2 := by
  let e : Fin 2 ≃ aC2 :=
    { toFun := fun i => if i = 0 then ⟨1, Or.inl rfl⟩ else ⟨a1, Or.inr rfl⟩
      invFun := fun x => if x.1 = 1 then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [a1_ne_one]
      right_inv := fun ⟨x, hx⟩ => by
        rcases hx with rfl | rfl
        · simp
        · simp [a1_ne_one] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma a_card_aC3 : Nat.card aC3 = 3 := by
  let e : Fin 3 ≃ aC3 :=
    { toFun := fun i => ⟨c3Elem i, by fin_cases i <;> simp [c3Elem, aC3]⟩
      invFun := fun x => if x.1 = 1 then 0 else if x.1 = c0 then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [c3Elem, c0_ne_one, c0_sq_ne_one, c0_ne_c0_sq.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases hx with rfl | rfl | rfl
        · simp [c3Elem]
        · simp [c3Elem, c0_ne_one]
        · simp [c3Elem, c0_sq_ne_one, c0_ne_c0_sq.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma a_card_aV4 : Nat.card aV4 = 4 := by
  let e : Fin 4 ≃ aV4 :=
    { toFun := fun i => ⟨v4Elem i, v4Elem_mem_aV4 i⟩
      invFun := fun x => if x.1 = 1 then 0 else if x.1 = a1 then 1 else if x.1 = a2 then 2 else 3
      left_inv := fun i => by
        fin_cases i <;> simp [v4Elem, a1_ne_one, a2_ne_one, a3v_ne_one, a1_ne_a2.symm,
          a1_ne_a3v.symm, a2_ne_a3v.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases hx with rfl | rfl | rfl | rfl
        · simp [v4Elem]
        · simp [v4Elem, a1_ne_one]
        · simp [v4Elem, a2_ne_one, a1_ne_a2.symm]
        · simp [v4Elem, a3v_ne_one, a1_ne_a3v.symm, a2_ne_a3v.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma a_card_top : Nat.card (⊤ : Subgroup A4) = 12 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, a4_card_eq_12]

private lemma a_card_4_eq_aV4 (K : Subgroup A4) (h4 : Nat.card K = 4) : K = aV4 := by
  have hcard_map : ∀ (L : Subgroup A4) (g : A4),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases a_classify K with rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | rfl | rfl
  · rw [a_card_bot] at h4; omega
  · rw [hcard_map, a_card_aC2] at h4; omega
  · rw [hcard_map, a_card_aC3] at h4; omega
  · rfl
  · rw [a_card_top] at h4; omega

private lemma a_card_3_conj_aC3 (K : Subgroup A4) (h3 : Nat.card K = 3) :
    ∃ g : A4, K = aC3.map (MulAut.conj g).toMonoidHom := by
  have hcard_map : ∀ (L : Subgroup A4) (g : A4),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases a_classify K with rfl | ⟨g, rfl⟩ | h | rfl | rfl
  · rw [a_card_bot] at h3; omega
  · rw [hcard_map, a_card_aC2] at h3; omega
  · exact h
  · rw [a_card_aV4] at h3; omega
  · rw [a_card_top] at h3; omega

private lemma a_card_2_conj_aC2 (K : Subgroup A4) (h2 : Nat.card K = 2) :
    ∃ g : A4, K = aC2.map (MulAut.conj g).toMonoidHom := by
  have hcard_map : ∀ (L : Subgroup A4) (g : A4),
      Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L := fun L g =>
    Nat.card_congr (Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv
  rcases a_classify K with rfl | h | ⟨g, rfl⟩ | rfl | rfl
  · rw [a_card_bot] at h2; omega
  · exact h
  · rw [hcard_map, a_card_aC3] at h2; omega
  · rw [a_card_aV4] at h2; omega
  · rw [a_card_top] at h2; omega

private lemma d6_has_order6 : ∃ x : D6, x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := ⟨.r 1, by decide⟩

private lemma a4_not_iso_d6 : ¬ Nonempty (A4 ≃* D6) := by
  rintro ⟨e⟩
  obtain ⟨y, hy2, hy3⟩ := d6_has_order6
  rcases a4_no_order6 (e.symm y) with h2 | h3
  · apply hy2
    have := congrArg e h2
    simpa [map_pow] using this
  · apply hy3
    have := congrArg e h3
    simpa [map_pow] using this

end ConcreteFinite

/-! ### Part 4: Abstract conjugacy transport and main fusion theorem -/

section Fusion

private def IsConjSub {G : Type} [Group G] (K L : Subgroup G) : Prop :=
  ∃ g : G, K = L.map (MulAut.conj g).toMonoidHom

private lemma isConjSub_refl {G : Type} [Group G] (K : Subgroup G) : IsConjSub K K := by
  refine ⟨1, ?_⟩
  ext x
  simp

private lemma isConjSub_symm {G : Type} [Group G] {K L : Subgroup G} (h : IsConjSub K L) :
    IsConjSub L K := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by group⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
    have : y = x := by
      have h1 : g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y := by group
      rw [heq] at h1
      exact h1.symm
    rwa [← this]

private lemma isConjSub_trans {G : Type} [Group G] {K M L : Subgroup G}
    (h1 : IsConjSub K M) (h2 : IsConjSub M L) : IsConjSub K L := by
  obtain ⟨g1, rfl⟩ := h1
  obtain ⟨g2, rfl⟩ := h2
  refine ⟨g1 * g2, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by group⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨g2 * z * g2⁻¹, ⟨z, hz, rfl⟩, by group⟩

private lemma mulEquiv_of_isConjSub {G : Type} [Group G] {K L : Subgroup G}
    (h : IsConjSub K L) : Nonempty (K ≃* L) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨(Subgroup.equivMapOfInjective L (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm⟩

private lemma card_of_isConjSub {G : Type} [Group G] {K L : Subgroup G}
    (h : IsConjSub K L) : Nat.card K = Nat.card L := by
  obtain ⟨e⟩ := mulEquiv_of_isConjSub h
  exact Nat.card_congr e.toEquiv

private def liftSub {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) (L : Subgroup M) : Subgroup G :=
  (L.comap e.toMonoidHom).map B.subtype

private lemma liftSub_le {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) (L : Subgroup M) : liftSub e L ≤ B := by
  rintro x ⟨b, _, rfl⟩
  exact b.2

private lemma liftSub_mono {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) {L₁ L₂ : Subgroup M} (h : L₁ ≤ L₂) : liftSub e L₁ ≤ liftSub e L₂ := by
  rintro x ⟨b, hb, rfl⟩
  exact ⟨b, h hb, rfl⟩

private lemma liftSub_equiv {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) (L : Subgroup M) : Nonempty (liftSub e L ≃* L) := by
  let e1 : (L.comap e.toMonoidHom) ≃* liftSub e L :=
    Subgroup.equivMapOfInjective _ B.subtype Subtype.val_injective
  let e2 : (L.comap e.toMonoidHom) ≃* L :=
    { toFun := fun b => ⟨e b.1, b.2⟩
      invFun := fun m => ⟨e.symm m.1, by simp [m.2]⟩
      left_inv := fun b => Subtype.ext (e.symm_apply_apply b.1)
      right_inv := fun m => Subtype.ext (e.apply_symm_apply m.1)
      map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1) }
  exact ⟨e1.symm.trans e2⟩

private lemma liftSub_bot {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) : liftSub e ⊥ = ⊥ := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_bot, Subgroup.coe_subtype]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb1 : b = 1 := e.injective (by simpa using hb)
    simp [hb1]
  · rintro rfl
    exact ⟨1, by simp, rfl⟩

private lemma liftSub_top {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) : liftSub e ⊤ = B := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_top, Subgroup.coe_subtype,
    true_and]
  constructor
  · rintro ⟨b, rfl⟩; exact b.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

private lemma liftSub_pullback_eq {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) {K : Subgroup G} (hKB : K ≤ B) :
    liftSub e ((K.subgroupOf B).map e.toMonoidHom) = K := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨b, ⟨b', hb', hbb'⟩, rfl⟩
    have : b' = b := e.injective hbb'
    rwa [← this]
  · intro hx
    exact ⟨⟨x, hKB hx⟩, ⟨⟨x, hKB hx⟩, hx, rfl⟩, rfl⟩

private lemma pullback_card {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) {K : Subgroup G} (hKB : K ≤ B) :
    Nat.card ((K.subgroupOf B).map e.toMonoidHom) = Nat.card K := by
  have he : Nonempty (liftSub e ((K.subgroupOf B).map e.toMonoidHom) ≃*
      (K.subgroupOf B).map e.toMonoidHom) := liftSub_equiv e _
  rw [liftSub_pullback_eq e hKB] at he
  obtain ⟨f⟩ := he
  exact (Nat.card_congr f.toEquiv).symm

private lemma pullback_equiv {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) {K : Subgroup G} (hKB : K ≤ B) :
    Nonempty (K ≃* (K.subgroupOf B).map e.toMonoidHom) := by
  have he := liftSub_equiv e ((K.subgroupOf B).map e.toMonoidHom)
  rwa [liftSub_pullback_eq e hKB] at he

private lemma liftSub_conj {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) (L : Subgroup M) (m : M) :
    liftSub e (L.map (MulAut.conj m).toMonoidHom) =
      (liftSub e L).map (MulAut.conj (e.symm m : G)).toMonoidHom := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨b, ⟨y, hy, hye⟩, rfl⟩
    refine ⟨(e.symm y : G), ⟨e.symm y, by rw [e.apply_symm_apply]; exact hy, rfl⟩, ?_⟩
    have hconj : e.symm (m * y * m⁻¹) = e.symm m * e.symm y * (e.symm m)⁻¹ := by
      simp [map_mul, map_inv]
    have hb : b = e.symm m * e.symm y * (e.symm m)⁻¹ := by
      rw [← hconj, hye, e.symm_apply_apply]
    simp [hb]
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    let b' : B := e.symm m * b * (e.symm m)⁻¹
    refine ⟨b', ⟨e b, hb, ?_⟩, rfl⟩
    simp [b', map_mul, map_inv]

private lemma isConjSub_liftSub_of_conj {G M : Type} [Group G] [Group M] {B : Subgroup G}
    (e : B ≃* M) {L₁ L₂ : Subgroup M}
    (h : ∃ m : M, L₁ = L₂.map (MulAut.conj m).toMonoidHom) :
    IsConjSub (liftSub e L₁) (liftSub e L₂) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨(e.symm m : G), liftSub_conj e L₂ m⟩

private lemma bot_equiv_zmod1 {G : Type} [Group G] :
    Nonempty ((⊥ : Subgroup G) ≃* Multiplicative (ZMod 1)) := by
  refine ⟨{
    toFun := fun _ => Multiplicative.ofAdd 0
    invFun := fun _ => 1
    left_inv := fun ⟨x, hx⟩ => Subtype.ext (Subgroup.mem_bot.mp hx).symm
    right_inv := fun y => Subsingleton.elim _ y
    map_mul' := fun _ _ => rfl }⟩

private lemma h1_main : OMA.R_mo_462593_R1.H1 := by
  intro G _ ⟨A, D, ⟨eA⟩, ⟨eD⟩, hcov, ⟨VA, VD, hVA, hVD, hVA4, hVD4, gV, hgV⟩,
    ⟨CA, CD, hCA, hCD, hCA3, hCD3, gC, hgC⟩,
    ⟨S1, S2, hS1, hS2, hS12, ⟨eS1⟩, ⟨eS2⟩, gS, hgS⟩⟩
  -- Define the 8 canonical representatives
  let H : Fin 8 → Subgroup G := ![
    ⊥,
    liftSub eD dC2c,
    liftSub eD dC3,
    liftSub eD dV4,
    liftSub eD dC6,
    liftSub eD dS3_0,
    A,
    D
  ]
  -- Establish all 8 isomorphism types
  have hH0 : Nonempty (H 0 ≃* Multiplicative (ZMod 1)) := bot_equiv_zmod1
  have hH1 : Nonempty (H 1 ≃* Multiplicative (ZMod 2)) := by
    obtain ⟨f⟩ := liftSub_equiv eD dC2c
    exact ⟨f.trans dC2c_equiv⟩
  have hH2 : Nonempty (H 2 ≃* Multiplicative (ZMod 3)) := by
    obtain ⟨f⟩ := liftSub_equiv eD dC3
    exact ⟨f.trans dC3_equiv⟩
  have hH3 : Nonempty (H 3 ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
    obtain ⟨f⟩ := liftSub_equiv eD dV4
    exact ⟨f.trans dV4_equiv⟩
  have hH4 : Nonempty (H 4 ≃* Multiplicative (ZMod 6)) := by
    obtain ⟨f⟩ := liftSub_equiv eD dC6
    exact ⟨f.trans dC6_equiv⟩
  have hH5 : Nonempty (H 5 ≃* Equiv.Perm (Fin 3)) := by
    obtain ⟨f⟩ := liftSub_equiv eD dS3_0
    exact ⟨f.trans dS3_0_equiv⟩
  have hH6 : Nonempty (H 6 ≃* A4) := ⟨eA⟩
  have hH7 : Nonempty (H 7 ≃* D6) := ⟨eD⟩
  -- Fusion of V4: liftSub eA aV4 ~ liftSub eD dV4
  have hVA_eq : VA = liftSub eA aV4 := by
    have h4 : Nat.card ((VA.subgroupOf A).map eA.toMonoidHom) = 4 := by
      rw [pullback_card eA hVA]; exact hVA4
    have heq := a_card_4_eq_aV4 _ h4
    rw [← liftSub_pullback_eq eA hVA, heq]
  have hVD_conj : IsConjSub VD (liftSub eD dV4) := by
    have h4 : Nat.card ((VD.subgroupOf D).map eD.toMonoidHom) = 4 := by
      rw [pullback_card eD hVD]; exact hVD4
    have hconj := d_card_4_conj_dV4 _ h4
    rw [← liftSub_pullback_eq eD hVD]
    exact isConjSub_liftSub_of_conj eD hconj
  have hV4_fused : IsConjSub (liftSub eA aV4) (liftSub eD dV4) := by
    have h1 : IsConjSub VD (liftSub eA aV4) := ⟨gV, by rwa [← hVA_eq]⟩
    exact isConjSub_trans (isConjSub_symm h1) hVD_conj
  -- Fusion of C3: liftSub eA aC3 ~ liftSub eD dC3
  have hCA_conj : IsConjSub CA (liftSub eA aC3) := by
    have h3 : Nat.card ((CA.subgroupOf A).map eA.toMonoidHom) = 3 := by
      rw [pullback_card eA hCA]; exact hCA3
    have hconj := a_card_3_conj_aC3 _ h3
    rw [← liftSub_pullback_eq eA hCA]
    exact isConjSub_liftSub_of_conj eA hconj
  have hCD_eq : CD = liftSub eD dC3 := by
    have h3 : Nat.card ((CD.subgroupOf D).map eD.toMonoidHom) = 3 := by
      rw [pullback_card eD hCD]; exact hCD3
    have heq := d_card_3_eq_dC3 _ h3
    rw [← liftSub_pullback_eq eD hCD, heq]
  have hC3_fused : IsConjSub (liftSub eA aC3) (liftSub eD dC3) := by
    have h1 : IsConjSub (liftSub eD dC3) CA := ⟨gC, by rwa [← hCD_eq]⟩
    exact isConjSub_trans (isConjSub_symm hCA_conj) (isConjSub_symm h1)
  -- Fusion of S3: liftSub eD dS3_1 ~ liftSub eD dS3_0
  have hS3_fused : IsConjSub (liftSub eD dS3_1) (liftSub eD dS3_0) := by
    have h1 : (S1.subgroupOf D).map eD.toMonoidHom = dS3_0 ∨
        (S1.subgroupOf D).map eD.toMonoidHom = dS3_1 := by
      obtain ⟨f1⟩ := pullback_equiv eD hS1
      exact d_iso_S3_cases _ ⟨f1.symm.trans eS1⟩
    have h2 : (S2.subgroupOf D).map eD.toMonoidHom = dS3_0 ∨
        (S2.subgroupOf D).map eD.toMonoidHom = dS3_1 := by
      obtain ⟨f2⟩ := pullback_equiv eD hS2
      exact d_iso_S3_cases _ ⟨f2.symm.trans eS2⟩
    have hS1_eq : S1 = liftSub eD dS3_0 ∨ S1 = liftSub eD dS3_1 := by
      rcases h1 with h1 | h1
      · left; rw [← liftSub_pullback_eq eD hS1, h1]
      · right; rw [← liftSub_pullback_eq eD hS1, h1]
    have hS2_eq : S2 = liftSub eD dS3_0 ∨ S2 = liftSub eD dS3_1 := by
      rcases h2 with h2 | h2
      · left; rw [← liftSub_pullback_eq eD hS2, h2]
      · right; rw [← liftSub_pullback_eq eD hS2, h2]
    have hconj12 : IsConjSub S2 S1 := ⟨gS, hgS⟩
    rcases hS1_eq with rfl | rfl <;> rcases hS2_eq with h | h
    · exact absurd h.symm hS12
    · rw [h] at hconj12; exact hconj12
    · rw [h] at hconj12; exact isConjSub_symm hconj12
    · exact absurd h.symm hS12
  -- Fusion of all order-2 subgroups of D6 and A4 via V4!
  have hC2_of_le_dV4 : ∀ L : Subgroup D6, L ≤ dV4 → Nat.card L = 2 →
      IsConjSub (liftSub eD L) (liftSub eA aC2) := by
    intro L hLdV hL2
    obtain ⟨g0, hg0⟩ := isConjSub_symm hV4_fused
    let M : Subgroup G := (liftSub eD L).map (MulAut.conj g0⁻¹).toMonoidHom
    have hM_le_A : M ≤ A := by
      have h1 : liftSub eD L ≤ liftSub eD dV4 := liftSub_mono eD hLdV
      have h2 : M ≤ (liftSub eD dV4).map (MulAut.conj g0⁻¹).toMonoidHom :=
        Subgroup.map_mono h1
      have h3 : (liftSub eD dV4).map (MulAut.conj g0⁻¹).toMonoidHom = liftSub eA aV4 := by
        rw [hg0]
        ext x
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have : g0⁻¹ * (g0 * y * g0⁻¹) * g0⁻¹⁻¹ = y := by group
          rwa [this]
        · intro hx
          exact ⟨g0 * x * g0⁻¹, ⟨x, hx, rfl⟩, by group⟩
      exact h2.trans (h3.le.trans (liftSub_le eA aV4))
    have hM_conj : IsConjSub (liftSub eD L) M := isConjSub_symm ⟨g0⁻¹, rfl⟩
    have hM2 : Nat.card M = 2 := by
      rw [← card_of_isConjSub hM_conj]
      obtain ⟨f⟩ := liftSub_equiv eD L
      rw [Nat.card_congr f.toEquiv]
      exact hL2
    have hM2' : Nat.card ((M.subgroupOf A).map eA.toMonoidHom) = 2 := by
      rw [pullback_card eA hM_le_A]; exact hM2
    have hM_aC2 : IsConjSub M (liftSub eA aC2) := by
      rw [← liftSub_pullback_eq eA hM_le_A]
      exact isConjSub_liftSub_of_conj eA (a_card_2_conj_aC2 _ hM2')
    exact isConjSub_trans hM_conj hM_aC2
  have hC2c_aC2 : IsConjSub (liftSub eD dC2c) (liftSub eA aC2) :=
    hC2_of_le_dV4 dC2c dC2c_le_dV4 d_card_dC2c
  have hC2_0_aC2 : IsConjSub (liftSub eD dC2_0) (liftSub eA aC2) :=
    hC2_of_le_dV4 dC2_0 dC2_0_le_dV4 d_card_dC2_0
  have hC2_3_aC2 : IsConjSub (liftSub eD dC2_3) (liftSub eA aC2) :=
    hC2_of_le_dV4 dC2_3 dC2_3_le_dV4 (by
      have h : Fintype.card dC2_3 = 2 := by decide
      rw [Nat.card_eq_fintype_card, h])
  have hC2_1_aC2 : IsConjSub (liftSub eD dC2_1) (liftSub eA aC2) :=
    isConjSub_trans (isConjSub_liftSub_of_conj eD ⟨.r 1, dC2_1_conj_dC2_3⟩) hC2_3_aC2
  have haC2_H1 : IsConjSub (liftSub eA aC2) (H 1) := isConjSub_symm hC2c_aC2
  have hdC2_0_H1 : IsConjSub (liftSub eD dC2_0) (H 1) := isConjSub_trans hC2_0_aC2 haC2_H1
  have hdC2_1_H1 : IsConjSub (liftSub eD dC2_1) (H 1) := isConjSub_trans hC2_1_aC2 haC2_H1
  -- Pairwise non-isomorphism of H i for distinct i, j : Fin 8
  have hfin8 : ∀ i : Fin 8,
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  have hcardH : ∀ i : Fin 8,
      Nat.card (H i) = ![1, 2, 3, 4, 6, 6, 12, 12] i := by
    intro i
    rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨f⟩ := hH0; rw [Nat.card_congr f.toEquiv]; simp
    · obtain ⟨f⟩ := hH1; rw [Nat.card_congr f.toEquiv]; simp
    · obtain ⟨f⟩ := hH2; rw [Nat.card_congr f.toEquiv]; simp
    · obtain ⟨f⟩ := hH3; rw [Nat.card_congr f.toEquiv]; simp
    · obtain ⟨f⟩ := hH4; rw [Nat.card_congr f.toEquiv]; simp
    · obtain ⟨f⟩ := hH5; rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card]; decide
    · obtain ⟨f⟩ := hH6; rw [Nat.card_congr f.toEquiv, a4_card_eq_12]; rfl
    · obtain ⟨f⟩ := hH7; rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card]; decide
  have huniq : ∀ i j : Fin 8, Nonempty (H i ≃* H j) → i = j := by
    intro i j ⟨f⟩
    have hc : Nat.card (H i) = Nat.card (H j) := Nat.card_congr f.toEquiv
    rw [hcardH i, hcardH j] at hc
    fin_cases i <;> fin_cases j <;> simp at hc ⊢
    · -- i = 4 (C6), j = 5 (S3)
      obtain ⟨f4⟩ := liftSub_equiv eD dC6
      obtain ⟨f5⟩ := hH5
      exact absurd ⟨f4.symm.trans (f.trans f5)⟩ dC6_not_iso_S3
    · -- i = 5 (S3), j = 4 (C6)
      obtain ⟨f4⟩ := liftSub_equiv eD dC6
      obtain ⟨f5⟩ := hH5
      exact absurd ⟨f4.symm.trans (f.symm.trans f5)⟩ dC6_not_iso_S3
    · -- i = 6 (A4), j = 7 (D6)
      exact absurd ⟨eA.symm.trans (f.trans eD)⟩ a4_not_iso_d6
    · -- i = 7 (D6), j = 6 (A4)
      exact absurd ⟨eA.symm.trans (f.symm.trans eD)⟩ a4_not_iso_d6
  -- Assemble the final witness
  refine ⟨H, hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, fun K hKfin => ?_⟩
  -- Existence of i : Fin 8 with IsConjSub K (H i)
  have hex : ∃ i : Fin 8, IsConjSub K (H i) := by
    obtain ⟨g, hle⟩ := hcov K hKfin
    let K' : Subgroup G := K.map (MulAut.conj g⁻¹).toMonoidHom
    have hKK' : IsConjSub K K' := isConjSub_symm ⟨g⁻¹, rfl⟩
    have hle' : K' ≤ A ∨ K' ≤ D := by
      rcases hle with hA | hD
      · left
        rintro x ⟨y, hy, rfl⟩
        obtain ⟨a, ha, hya⟩ := hA hy
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hya ⊢
        have : g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a := by group
        rw [← hya, this]; exact ha
      · right
        rintro x ⟨y, hy, rfl⟩
        obtain ⟨d, hd, hyd⟩ := hD hy
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyd ⊢
        have : g⁻¹ * (g * d * g⁻¹) * g⁻¹⁻¹ = d := by group
        rw [← hyd, this]; exact hd
    rcases hle' with hA | hD
    · set L : Subgroup A4 := (K'.subgroupOf A).map eA.toMonoidHom
      have hK'L : K' = liftSub eA L := (liftSub_pullback_eq eA hA).symm
      rcases a_classify L with hL | hL | hL | hL | hL
      · refine ⟨0, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL, liftSub_bot]; exact isConjSub_refl _
      · refine ⟨1, isConjSub_trans hKK' (isConjSub_trans ?_ haC2_H1)⟩
        rw [hK'L]; exact isConjSub_liftSub_of_conj eA hL
      · refine ⟨2, isConjSub_trans hKK' (isConjSub_trans ?_ hC3_fused)⟩
        rw [hK'L]; exact isConjSub_liftSub_of_conj eA hL
      · refine ⟨3, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact hV4_fused
      · refine ⟨6, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL, liftSub_top]; exact isConjSub_refl _
    · set L : Subgroup D6 := (K'.subgroupOf D).map eD.toMonoidHom
      have hK'L : K' = liftSub eD L := (liftSub_pullback_eq eD hD).symm
      rcases d_classify L with hL | hL | hL | hL | hL | hL | hL | hL | hL | hL
      · refine ⟨0, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL, liftSub_bot]; exact isConjSub_refl _
      · refine ⟨1, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact isConjSub_refl _
      · refine ⟨1, isConjSub_trans hKK' (isConjSub_trans ?_ hdC2_0_H1)⟩
        rw [hK'L]; exact isConjSub_liftSub_of_conj eD hL
      · refine ⟨1, isConjSub_trans hKK' (isConjSub_trans ?_ hdC2_1_H1)⟩
        rw [hK'L]; exact isConjSub_liftSub_of_conj eD hL
      · refine ⟨2, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact isConjSub_refl _
      · refine ⟨3, isConjSub_trans hKK' ?_⟩
        rw [hK'L]; exact isConjSub_liftSub_of_conj eD hL
      · refine ⟨4, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact isConjSub_refl _
      · refine ⟨5, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact isConjSub_refl _
      · refine ⟨5, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL]; exact hS3_fused
      · refine ⟨7, isConjSub_trans hKK' ?_⟩
        rw [hK'L, hL, liftSub_top]; exact isConjSub_refl _
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  have hij : IsConjSub (H j) (H i) := isConjSub_trans (isConjSub_symm hj) hi
  exact huniq j i (mulEquiv_of_isConjSub hij)

end Fusion

end OMA.P_mo_462593_R1_H1

theorem OMA.solution : OMA.R_mo_462593_R1.H1 :=
  OMA.P_mo_462593_R1_H1.h1_main
