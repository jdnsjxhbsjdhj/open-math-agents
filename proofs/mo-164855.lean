import OMAStatements.S_mo_164855

open OMA.S_mo_164855

theorem OMA.solution : type_of% @OMA.S_mo_164855.main := by
  intro v k mu m1 m2 r t hmu hk hp hm htrace hsum hprod
  have hv : 1 ≤ v := by
    by_contra h
    have hz : v = 0 := by omega
    have hpos : 0 < k * (k - 1 + mu) :=
      Nat.mul_pos (by omega) (by omega)
    simp [hz] at hp
    omega
  have hmz : (m1 : ℤ) + (m2 : ℤ) = (v : ℤ) - 1 := by
    omega
  have hd : (r - t) ^ 2 = (mu : ℤ) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
    calc
      (r - t) ^ 2 = (r + t) ^ 2 - 4 * (r * t) := by ring
      _ = _ := by rw [hsum, hprod]; ring
  have ht : (r - t) * ((m1 : ℤ) - (m2 : ℤ)) =
      (mu : ℤ) * ((v : ℤ) - 1) - 2 * (k : ℤ) := by
    calc
      (r - t) * ((m1 : ℤ) - (m2 : ℤ)) =
        2 * ((m1 : ℤ) * r + (m2 : ℤ) * t) -
          (r + t) * ((m1 : ℤ) + (m2 : ℤ)) := by ring
      _ = _ := by
        rw [hsum, hmz]
        have h : (m1 : ℤ) * r + (m2 : ℤ) * t = -(k : ℤ) := by omega
        rw [h]
        ring
  refine ⟨hd, ht, ?_⟩
  rintro rfl
  have hp' : v - 1 = k * k := by
    have h : k - 1 + 1 = k := by omega
    simpa [h] using hp
  have hpz : (v : ℤ) - 1 = (k : ℤ) * (k : ℤ) := by
    have h : (v : ℤ) = (k : ℤ) * (k : ℤ) + 1 := by
      exact_mod_cast (show v = k * k + 1 by omega)
    omega
  let s := r - t
  have hs : s ^ 2 = 4 * (k : ℤ) - 3 := by
    dsimp [s]
    rw [hd]
    ring
  have hst : s * ((m1 : ℤ) - (m2 : ℤ)) = (k : ℤ) * ((k : ℤ) - 2) := by
    dsimp [s]
    rw [ht, hpz]
    ring
  have hdiv : s ∣ (15 : ℤ) := by
    refine ⟨s * (s ^ 2 - 2) - 16 * ((m1 : ℤ) - (m2 : ℤ)), ?_⟩
    calc
      (15 : ℤ) = s ^ 2 * (s ^ 2 - 2) - 16 * ((k : ℤ) * ((k : ℤ) - 2)) := by
        rw [hs]
        ring
      _ = _ := by rw [← hst]; ring
  have habs : s.natAbs ≤ 15 := by
    have h : s.natAbs ∣ (15 : ℕ) := by
      obtain ⟨q, hq⟩ := hdiv
      exact ⟨q.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hq⟩
    exact Nat.le_of_dvd (by decide) h
  have hlo : -15 ≤ s := by omega
  have hhi : s ≤ 15 := by omega
  have hk' : k = 3 ∨ k = 7 ∨ k = 57 := by
    interval_cases s <;> norm_num at hs hdiv <;> omega
  rcases hk' with h | h | h <;> subst k <;> norm_num at hp' ⊢ <;> omega
