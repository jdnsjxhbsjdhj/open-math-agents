import OMAStatements.S_mo_110728

open OMA.S_mo_110728

theorem OMA.solution : type_of% @OMA.S_mo_110728.main := by
  refine ⟨?_, ?_⟩
  · intro R ⟨h1, h2, h3, _⟩ hric
    have z1 : ∀ a c d, R a a c d = 0 := fun a c d => by have := h1 a a c d; linarith
    have z2 : ∀ a b c, R a b c c = 0 := fun a b c => by have := h2 a b c c; linarith
    have r00 := hric 0 0
    have r11 := hric 1 1
    have r22 := hric 2 2
    have r01 := hric 0 1
    have r02 := hric 0 2
    have r12 := hric 1 2
    simp only [OMA.S_mo_110728.Ric, Fin.sum_univ_three, z1, z2, zero_add, add_zero] at r00 r11 r22 r01 r02 r12
    have s1 : R 1 0 1 0 = R 0 1 0 1 := by rw [h1 1 0 1 0, h2 0 1 1 0]; ring
    have s2 : R 2 0 2 0 = R 0 2 0 2 := by rw [h1 2 0 2 0, h2 0 2 2 0]; ring
    have s3 : R 2 1 2 1 = R 1 2 1 2 := by rw [h1 2 1 2 1, h2 1 2 2 1]; ring
    have k1 : R 0 1 0 1 = 0 := by linarith
    have k2 : R 0 2 0 2 = 0 := by linarith
    have k3 : R 1 2 1 2 = 0 := by linarith
    have m1 : R 0 1 0 2 = 0 := by
      have e : R 1 0 1 2 = 0 := by
        have : R 0 1 0 2 = R 0 1 0 2 := rfl
        have q := r02
        linarith
      have e2 : R 2 0 2 1 = 0 := by linarith
      have e3 : R 0 1 0 2 = 0 := by
        have q := r12
        linarith
      exact e3
    have m2 : R 1 0 1 2 = 0 := by linarith
    have m3 : R 2 0 2 1 = 0 := by linarith
    have gen : ∀ a b c d : Fin 3, R a b c d = 0 := by
      have pairs : ∀ p q r s : Fin 3, p < q → r < s → R p q r s = 0 := by
        intro p q r s hpq hrs
        have t1 : R 0 1 1 2 = 0 := by rw [h1 0 1 1 2, m2]; ring
        have t2 : R 0 2 1 2 = 0 := by rw [h1 0 2 1 2, h2 2 0 1 2, neg_neg, h3 2 0 2 1] at *; exact m3
        have u1 : R 0 2 0 1 = 0 := by rw [h3]; exact m1
        have u2 : R 1 2 0 1 = 0 := by rw [h3]; exact t1
        have u3 : R 1 2 0 2 = 0 := by rw [h3]; exact t2
        fin_cases p <;> fin_cases q <;> simp at hpq <;> fin_cases r <;> fin_cases s <;> simp at hrs <;>
          first | exact k1 | exact k2 | exact k3 | exact m1 | exact t1 | exact t2 | exact u1 | exact u2 | exact u3
      have first : ∀ a b r s : Fin 3, r < s → R a b r s = 0 := by
        intro a b r s hrs
        rcases lt_trichotomy a b with h | h | h
        · exact pairs a b r s h hrs
        · subst h; exact z1 _ _ _
        · rw [h1, pairs b a r s h hrs, neg_zero]
      intro a b c d
      rcases lt_trichotomy c d with h | h | h
      · exact first a b c d h
      · subst h; exact z2 _ _ _
      · rw [h2, first a b d c h, neg_zero]
    exact gen
  · intro n hn
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let h : Fin n → Fin n → ℝ := fun a b => (if a = i0 ∧ b = i0 then 1 else 0) - (if a = i1 ∧ b = i1 then 1 else 0)
    let k : Fin n → Fin n → ℝ := fun a b => (if a = i2 ∧ b = i2 then 1 else 0) - (if a = i3 ∧ b = i3 then 1 else 0)
    have hs : ∀ a b, h a b = h b a := fun a b => by simp only [h, and_comm]
    have ks : ∀ a b, k a b = k b a := fun a b => by simp only [k, and_comm]
    have d01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have d23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
    have trh : ∑ a, h a a = 0 := by simp [h, Finset.sum_sub_distrib]
    have trk : ∑ a, k a a = 0 := by simp [k, Finset.sum_sub_distrib]
    have hk : ∀ a b d, h a b * k a d = 0 := by
      intro a b d
      have : h a b = 0 ∨ k a d = 0 := by
        by_cases ha : a = i0 ∨ a = i1
        · right
          rcases ha with rfl | rfl <;> simp [k, i0, i1, i2, i3, Fin.ext_iff]
        · left
          push Not at ha
          simp [h, ha.1, ha.2]
      rcases this with e | e <;> simp [e]
    refine ⟨fun a b c d => h a c * k b d + h b d * k a c - h a d * k b c - h b c * k a d, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b c d; ring
    · intro a b c d; ring
    · intro a b c d
      simp only [hs c a, hs d b, hs c b, hs d a, ks c a, ks d b, ks c b, ks d a]; ring
    · intro a b c d
      simp only [hs c a, hs b a, hs c b, ks c a, ks b a, ks c b]; ring
    · intro b d
      have e : ∀ a, h a a * k b d + h b d * k a a - h a d * k b a - h b a * k a d
          = h a a * k b d + h b d * k a a - h a d * k a b - h a b * k a d := by
        intro a; rw [ks b a, hs b a]
      simp only [OMA.S_mo_110728.Ric, e, hk, sub_zero, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, trh, trk,
        zero_mul, mul_zero, add_zero]
    · refine ⟨i0, i2, i0, i2, ?_⟩
      simp [h, k, i0, i1, i2, i3, Fin.ext_iff]
