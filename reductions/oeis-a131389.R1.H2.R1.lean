import OMAReductions.R_oeis_a131389_R1

namespace OMA.R_oeis_a131389_R1_H2_R1

open OMA.S_oeis_a131389 KimberlingWalk

private theorem seen {i j : ℕ} (h : i ≤ j) {z : ℤ} (hz : z ∈ (state i).1) :
    z ∈ (state j).1 := by
  obtain ⟨k,hk,e⟩ := (history i z).1.mp hz
  exact (history j z).1.mpr ⟨k,hk.trans h,e⟩

private theorem used {i j : ℕ} (h : i ≤ j) {z : ℤ} (hz : z ∈ (state i).2) :
    z ∈ (state j).2 := by
  rcases (history i z).2.mp hz with he|⟨k,hk,e⟩
  · exact (history j z).2.mpr (.inl he)
  · exact (history j z).2.mpr (.inr ⟨k,hk.trans_le h,e⟩)

/-- A missing positive jump forces visits to a low vacant interval
to occur in reverse order along each progression of that stride. -/
private theorem delay {t : ℕ} {a u h : ℤ} (hp : 0 < h)
    (neg : ∀ b : ℤ, 0 < b → 5*b ≤ t → -b ∈ (state t).2)
    (vac : ∀ y : ℤ, a ≤ y → y ≤ u → y ∉ (state t).1)
    (low : ∀ z : ℤ, 0 < z → (t : ℤ) ≤ 5*(u-z) → z ∈ (state t).1)
    (miss : ∀ i, h ∉ (state i).2)
    (late : ∀ i, t ≤ i → 0 < (state (i+1)).2.headD 0 →
      h < (state (i+1)).2.headD 0)
    (m : ℕ) {y : ℤ} (hy : a ≤ y) (bound : y + m*h ≤ u) :
    y ∉ (state (t+m)).1 := by
  induction m generalizing y with
  | zero => exact vac y hy (by simpa using bound)
  | succ m ih =>
    push_cast at bound
    rw [add_mul, one_mul] at bound
    intro mem
    obtain ⟨i,hi,eq⟩ := (history _ _).1.mp mem
    have hu : y ≤ u := by have := mul_nonneg (Int.natCast_nonneg m) hp.le; omega
    have ht : t < i := by
      by_contra! hle
      exact vac y hy hu ((history t y).1.mpr ⟨i,hle,eq⟩)
    obtain ⟨_,move,free,fresh,_,_,least⟩ := state_facts i
    rw [eq] at move least
    have up : 0 < (state (i+1)).2.headD 0 := by
      by_contra! hn
      have nz := jump_nonzero i
      have lo := positive_visits (i+1)
      by_cases small : 5*(-((state (i+1)).2.headD 0)) ≤ (t : ℤ)
      · have hb := used ht.le (neg _ (by omega) small)
        rw [neg_neg] at hb
        exact free hb
      · exact fresh (seen ht.le (low _ lo (by omega)))
    have old : y+h ∈ (state i).1 := by
      by_contra absent
      exact (late i ht.le up).not_ge (least h up hp (miss i) absent)
    obtain ⟨j,hj,hval⟩ := (history i _).1.mp old
    have hj' : j < i := by
      apply lt_of_le_of_ne hj
      rintro rfl
      omega
    exact ih (y := y+h) (by omega) (by omega)
      ((history _ _).1.mpr ⟨j,by omega,hval⟩)

/-- A quantitative rate for the negative range proved in the parent. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∀ b : ℤ, 0 < b → 5*b ≤ t → -b ∈ (state t).2

/-- Arbitrarily late, a long vacant interval in the low part of the walk
is penetrated quickly at its left endpoint. Only positions occur here. -/
def H2 : Prop :=
  ∀ L : ℤ, 0 < L → ∀ N : ℕ, ∃ t q : ℕ, ∃ x : ℤ, N ≤ t ∧
    x ∈ (state (t+q)).1 ∧
    (∀ y : ℤ, x ≤ y → y ≤ x+q*L → y ∉ (state t).1) ∧
    ∀ z : ℤ, 0 < z → (t : ℤ) ≤ 5*(x+q*L-z) →
      z ∈ (state t).1

theorem positive_range (rate : H1) (gaps : H2) (h : ℤ) (hp : 0 < h) :
    ∃ n : ℕ, 1 ≤ n ∧ d n = h := by
  by_contra! missing
  have miss (i : ℕ) : h ∉ (state i).2 := by
    intro mem
    rcases (history i h).2.mp mem with e|⟨j,_,e⟩
    · omega
    · exact missing (j+2) (by omega) e
  obtain ⟨N,hn⟩ := rate
  obtain ⟨T,ht⟩ := leaves_interval _ distinct_jumps 1 h
  obtain ⟨t,q,x,htime,hit,vac,low⟩ := gaps h hp (max N T)
  apply delay hp (hn t (by omega)) vac low miss _ q (le_refl x) (le_refl _) hit
  intro i hi hu
  exact (ht i (by omega)).resolve_left (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a131389_R1.H2 := by
  intro rate gaps k
  exact positive_range rate gaps _ (by omega)

end OMA.R_oeis_a131389_R1_H2_R1
