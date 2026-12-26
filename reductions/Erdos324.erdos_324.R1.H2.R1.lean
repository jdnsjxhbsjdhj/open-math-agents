import OMAReductions.R_Erdos324_erdos_324_R1

namespace OMA.R_Erdos324_erdos_324_R1_H2_R1

/-- Strict increase of fifth-power increments with the base point.
This follows by expanding the two powers and comparing the mixed terms. -/
def H1 : Prop :=
  ∀ x y k : ℕ, x < y → 0 < k →
    (x + k)^5 + y^5 < x^5 + (y + k)^5

/-- Bound the common divisors of the starting points and gaps of two
disjoint intervals when the excess in left length exactly compensates
for the deficit in left fifth-power increment. No height bound is needed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ x y h k m : ℕ, x + h < y → 0 < k → k < h →
    m ∣ x → m ∣ y → m ∣ h → m ∣ k →
    (x + h)^5 + y^5 + h = x^5 + (y + k)^5 + k → m ≤ B

/-- Restrict the quintic plus the identity to multiples of B + 1. -/
theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_R1.H2 := by
  intro inc bound
  obtain ⟨B, hb⟩ := bound
  let m := B + 1
  have hm : 0 < m := Nat.succ_pos B
  let c : Fin 5 → ℤ := ![(m : ℤ), 0, 0, 0, (m : ℤ)^5]
  have ev (n : ℕ) :
      (∑ i : Fin 5, c i * (n : ℤ) ^ (i.1 + 1)) =
      (↑((m*n)^5 + m*n) : ℤ) := by
    simp [Fin.sum_univ_succ, c, mul_pow, add_comm]
  refine ⟨5, c, ?_⟩
  intro a b u v hab huv hau he
  simp only [ev, ← Nat.cast_add, Nat.cast_inj] at he
  have mono (p q : ℕ) (hp : p ≤ q) : p^5 ≤ q^5 := Nat.pow_le_pow_left hp 5
  have hxy := Nat.mul_lt_mul_of_pos_left huv hm
  rcases hau.eq_or_lt with rfl | ha
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy b v with h | h | h
    · have hl := Nat.mul_lt_mul_of_pos_left h hm
      have := mono _ _ hl.le
      omega
    · exact h
    · have hl := Nat.mul_lt_mul_of_pos_left h hm
      have := mono _ _ hl.le
      omega
  have hl := Nat.mul_lt_mul_of_pos_left ha hm
  have hr : m*v < m*b := by
    by_contra! h
    have := mono _ _ h
    have := mono _ _ hl.le
    omega
  let h := m*u - m*a
  let k := m*b - m*v
  have eh : m*a + h = m*u := Nat.add_sub_of_le hl.le
  have ek : m*v + k = m*b := Nat.add_sub_of_le hr.le
  have hk : 0 < k := Nat.sub_pos_of_lt hr
  have kh : k < h := by
    by_contra! le
    have hi := inc (m*a) (m*v) h (by omega) (Nat.sub_pos_of_lt hl)
    rw [eh] at hi
    have := mono (m*v + h) (m*b) (by omega)
    omega
  have bad := hb (m*a) (m*v) h k m (by omega) hk kh
    (dvd_mul_right _ _) (dvd_mul_right _ _)
    (Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))
    (Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) (by
      rw [eh, ek]
      omega)
  exact False.elim (Nat.not_succ_le_self B bad)

end OMA.R_Erdos324_erdos_324_R1_H2_R1
