import OMAReductions.R_Erdos137_erdos_137_R1_H2_R1

namespace OMA.R_Erdos137_erdos_137_R1_H2_R1_H1_R1

/-- Two square-times-cube values at the same odd square. -/
def H1 : Prop :=
  ∃ z s t u v : ℕ, 5 ≤ z ∧ Odd z ∧
    z^2 = s^2 * t^3 + 9 ∧ z^2 = u^2 * v^3 + 1

/-- A prime confined to one factor inherits the square divisibility. -/
def H2 : Prop :=
  ∀ p x y s t : ℕ, p.Prime → p ∣ x → ¬ p ∣ y →
    x*y = s^2 * t^3 → p^2 ∣ x

theorem split_factor : H2 := by
  intro p x y s t hp hx hy he
  apply ((hp.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right
  have hd := dvd_mul_of_dvd_left hx y
  rw [he] at hd ⊢
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow t (by decide : 2 ≤ 3))) _

private theorem pair (h : H2) (x d s t p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hd : 0 < d) (hlt : d < p)
    (he : 4*x*(x+d) = s^2*t^3) :
    (p ∣ x → p^2 ∣ x) ∧ (p ∣ x+d → p^2 ∣ x+d) := by
  have hf : ¬ p ∣ 4 := by
    intro hf
    have := hp.dvd_of_dvd_pow (show p ∣ 2^2 from hf)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have sep (hx : p ∣ x) (hy : p ∣ x+d) : False := by
    have := Nat.le_of_dvd hd ((Nat.dvd_add_right hx).mp hy)
    omega
  constructor
  · intro hx
    apply h p x (4*(x+d)) s t hp hx
    · exact fun hy => (hp.dvd_mul.mp hy).elim hf (sep hx)
    · rw [← he]; ring
  · intro hy
    apply h p (x+d) (4*x) s t hp hy
    · exact fun hx => (hp.dvd_mul.mp hx).elim hf (fun hx' => sep hx' hy)
    · rw [← he]; ring

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_R1_H2_R1.H1 := by
  rintro ⟨z,s,t,u,v,hz,⟨k,hk⟩,hs,hu⟩ h
  let a := k-1
  have ha : 0 < a := by omega
  have ez : z = 2*a+3 := by omega
  rw [ez] at hs hu
  have ho : 4*a*(a+3) = s^2*t^3 := by nlinarith
  have hi : 4*(a+1)*(a+1+1) = u^2*v^3 := by nlinarith
  refine ⟨a,ha,?_,?_⟩
  · intro x hx p hp hg
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hx
    obtain ⟨o₁,o₂⟩ := pair h a 3 s t p hp (by omega) (by decide) hg ho
    obtain ⟨i₁,i₂⟩ := pair h (a+1) 1 u v p hp (by omega) (by decide) (by omega) hi
    rcases (show x = a ∨ x = a+1 ∨ x = a+1+1 ∨ x = a+3 by omega) with rfl | rfl | rfl | rfl
    · exact o₁
    · exact i₁
    · exact i₂
    · exact o₂
  · obtain ⟨i₁,i₂⟩ := pair h (a+1) 1 u v 3 Nat.prime_three (by decide)
      (by decide) (by decide) hi
    by_cases h0 : a%3 = 0
    · exact Or.inl h0
    right
    by_cases h1 : a%3 = 1
    · rw [show a+3-a%3 = a+1+1 by omega]
      exact i₂ (by omega)
    · rw [show a+3-a%3 = a+1 by omega]
      exact i₁ (by omega)

end OMA.R_Erdos137_erdos_137_R1_H2_R1_H1_R1
