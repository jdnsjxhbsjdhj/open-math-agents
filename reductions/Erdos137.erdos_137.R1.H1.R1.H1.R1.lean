import OMAReductions.R_Erdos137_erdos_137_R1_H1_R1

/-! Search by square divisors. For fixed x,y,z the middle term lies in
three prescribed residue classes and is bounded above by y³. The two
outer multipliers allow a single extra factor of two. -/

namespace OMA.R_Erdos137_erdos_137_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ x y z m : ℕ, 1 < m ∧ y^2 ∣ m ∧ m ∣ y^3 ∧
    ((x^2 ∣ m-1 ∧ m-1 ∣ x^3 ∧ z^2 ∣ m+1 ∧ m+1 ∣ z^3) ∨
     (4 ∣ m-1 ∧ x^2 ∣ m-1 ∧ m-1 ∣ x^3 ∧ 2*z^2 ∣ m+1 ∧ m+1 ∣ 2*z^3) ∨
     (4 ∣ m+1 ∧ 2*x^2 ∣ m-1 ∧ m-1 ∣ 2*x^3 ∧ z^2 ∣ m+1 ∧ m+1 ∣ z^3))

def H2 : Prop :=
  ∀ n d : ℕ, d^2 ∣ n → n ∣ d^3 → n.Powerful

theorem certificate : H2 := by
  intro n d h₁ h₂ p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact dvd_trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow (hdvd.trans h₂)) 2) h₁

private theorem half (h : H2) (n d : ℕ) (hl : 2*d^2 ∣ n) (hu : n ∣ 2*d^3) :
    (n/2).Powerful := by
  obtain ⟨k, rfl⟩ := hl
  rw [mul_assoc] at hu ⊢
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact h _ d (dvd_mul_right _ _) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hu)

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H1_R1.H1 := by
  rintro ⟨x,y,z,m,hm,hy,hy',hs⟩ h
  refine ⟨m-1, by omega, ?_⟩
  rw [show m-1+2 = m+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have mid := h m y hy hy'
  rcases hs with ⟨a,b,c,d⟩ | ⟨e,a,b,c,d⟩ | ⟨e,a,b,c,d⟩
  · exact Or.inl ⟨h _ x a b, mid, h _ z c d⟩
  · exact Or.inr (Or.inl ⟨e, h _ x a b, mid, half h _ z c d⟩)
  · exact Or.inr (Or.inr ⟨e, half h _ x a b, mid, h _ z c d⟩)

end OMA.R_Erdos137_erdos_137_R1_H1_R1_H1_R1
