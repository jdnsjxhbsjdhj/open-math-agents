import OMAReductions.R_mo_511399_R2

-- Credit: @zebramaster
-- The product of a row's coordinates, scaled by V, is K times a square.
private lemma scaleRow (k l n w s : ℕ) (eq : k*w*s = n*l*(k+w)) :
    n*w * (l*(k+w) * (l*w) * (w*s)) = k*l * (w^2*s)^2 := by
  calc
    _ = (n*l*(k+w)) * (l*w^3*s) := by ring
    _ = _ := by rw [← eq]; ring

theorem OMA.solution : OMA.R_mo_511399_R2.H1 := by
  intro K V k l n w s k' l' n' w' s' a b c x
    hl hn hw hk hv he hk' hv' he' h1 h2 h3
  have hpos : 0 < k*w*s := he.symm ▸ (show 0 < n*l*(k+w) by positivity)
  have hkpos : 0 < K := by
    rw [← hk]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)) hl
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have h := scaleRow k l n w s he
  have h' := scaleRow k' l' n' w' s' he'
  rw [hk, hv] at h
  rw [hk', hv', h1, h2, h3] at h'
  let y := w^2*s
  let z := w'^2*s'
  let P := (a*x+1)*(b*x+1)*(c*x+1)
  have hy : 0 < y := by unfold y; positivity
  have eq : y^2 * P = z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hkpos
    rw [← mul_assoc, ← h, ← h']
    unfold P
    ring
  obtain ⟨d, hd⟩ : y ∣ z :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp ⟨P, eq.symm⟩
  refine ⟨d, Nat.eq_of_mul_eq_mul_left (pow_pos hy 2) ?_⟩
  change y^2 * P = y^2 * (d*d)
  rw [eq, hd, mul_pow, sq d]
