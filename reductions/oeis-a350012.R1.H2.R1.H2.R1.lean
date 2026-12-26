import OMAReductions.R_oeis_a350012_R1_H2_R1

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

namespace OMA.A350012Parity

/-- The representation with odd z and exponent w = 0. -/
private def OddForm (n : ℕ) : Prop :=
  ∃ x y u : ℕ, n = 4*x^4 + y^2 + 2*u*(u+1) + 1

/-- The representation with even z and exponent w = v+1. -/
private def EvenForm (n : ℕ) : Prop :=
  ∃ x y u v : ℕ, n = 4*x^4 + y^2 + 2*u^2 + 2*4^v

theorem odd_form_sound {n : ℕ} (h : OddForm n) :
    ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n := by
  obtain ⟨x, y, u, rfl⟩ := h
  exact ⟨x, y, 2*u+1, 0, by ring⟩

theorem even_form_sound {n : ℕ} (h : EvenForm n) :
    ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n := by
  obtain ⟨x, y, u, v, rfl⟩ := h
  exact ⟨x, y, 2*u, v+1, by rw [pow_succ (4 : ℕ) v]; ring⟩

theorem scale16 {n : ℕ} (h : ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n) :
    ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*(n*16) := by
  obtain ⟨x, y, z, w, he⟩ := h
  refine ⟨2*x, 4*y, 4*z, w+2, ?_⟩
  rw [pow_add (4 : ℕ) w 2]
  calc _ = 16*(8*x^4 + 2*y^2 + z^2 + 4^w) := by ring
       _ = _ := by rw [he]; ring

theorem scale16_pow {n : ℕ} (h : ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n)
    (k : ℕ) : ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*(n*16^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [pow_succ (16 : ℕ) k, mul_assoc] using scale16 ih

theorem forms_iff (n : ℕ) :
    (∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n) ↔
      OddForm n ∨ EvenForm n := by
  constructor
  · rintro ⟨x, y, z, w, he⟩
    cases w with
    | zero =>
      left
      rw [pow_zero] at he
      have hzSq : z^2 % 2 = 1 := by omega
      have hz : z % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one z with h | h
        · rw [Nat.pow_mod, h] at hzSq
          contradiction
        · exact h
      let u := z/2
      have hzE : z = 2*u+1 := by
        have h := Nat.mod_add_div z 2
        dsimp [u]
        omega
      rw [hzE] at he
      have he' : 2*(4*x^4 + y^2 + 2*u*(u+1) + 1) = 2*n := by
        calc _ = 8*x^4 + 2*y^2 + (2*u+1)^2 + 1 := by ring
             _ = _ := he
      exact ⟨x,y,u,by omega⟩
    | succ v =>
      right
      rw [pow_succ' (4 : ℕ) v] at he
      have hzSq : z^2 % 2 = 0 := by omega
      have hz : z % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one z with h | h
        · exact h
        · rw [Nat.pow_mod, h] at hzSq
          contradiction
      let u := z/2
      have hzE : z = 2*u := by
        have h := Nat.mod_add_div z 2
        dsimp [u]
        omega
      rw [hzE] at he
      have he' : 2*(4*x^4 + y^2 + 2*u^2 + 2*4^v) = 2*n := by
        calc _ = 8*x^4 + 2*y^2 + (2*u)^2 + 4*4^v := by ring
             _ = _ := he
      exact ⟨x,y,u,v,by omega⟩
  · exact fun h => h.elim odd_form_sound even_form_sound

private theorem sq_residue (y : ℕ) : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
  have hd := Nat.mod_add_div y 2
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have hy : y = 2*(y/2) := by omega
    have e : y^2 = 4*(y/2)^2 := by
      calc _ = (2*(y/2))^2 := congrArg (·^2) hy
           _ = _ := by ring
    exact Or.inl (by rw [e, Nat.mul_mod_right])
  · have hy : y = 2*(y/2)+1 := by omega
    have e : y^2 = 4*((y/2)^2+y/2)+1 := by
      calc _ = (2*(y/2)+1)^2 := congrArg (·^2) hy
           _ = _ := by ring
    exact Or.inr (by rw [e]; omega)

theorem odd_form_residue {n : ℕ} (h : OddForm n) : n % 4 = 1 ∨ n % 4 = 2 := by
  obtain ⟨x, y, u, hn⟩ := h
  have hd : 2 ∣ u*(u+1) := (Nat.even_mul_succ_self u).two_dvd
  obtain ⟨b, hb⟩ := hd
  have he : n = 4*x^4+y^2+4*b+1 := by
    calc _ = 4*x^4+y^2+2*(u*(u+1))+1 := by rw [hn, mul_assoc]
         _ = _ := by rw [hb]; ring
  rcases sq_residue y with hy | hy <;> omega

end OMA.A350012Parity


namespace OMA.R_oeis_a350012_R1_H2_R1_H2_R1

open OMA.A350012Parity

/-- Kernel-checkable initial segment of the remaining range. -/
def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 5000 →
    ∃ x y z w : ℕ, 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n

/-- A scaling of a value in the verified range. -/
private def ScalableHit (n : ℕ) : Prop :=
  ∃ s k : ℕ, 350 < s ∧ s ≤ 5000 ∧ n = s*16^k

/-- Residues 0 and 3 outside the scalings require the even-z representation. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → (¬ ∃ s k : ℕ, 350 < s ∧ s ≤ 5000 ∧ n = s*16^k) →
    (n % 4 = 0 ∨ n % 4 = 3) → ∃ x y u v : ℕ, n = 4*x^4 + y^2 + 2*u^2 + 2*4^v

/-- For residues 1 and 2, the odd-z representation is only needed when the even-z form fails. -/
def H3 : Prop :=
  ∀ n : ℕ, 5000 < n → (¬ ∃ s k : ℕ, 350 < s ∧ s ≤ 5000 ∧ n = s*16^k) →
    (n % 4 = 1 ∨ n % 4 = 2) →
    (¬ ∃ x y u v : ℕ, n = 4*x^4 + y^2 + 2*u^2 + 2*4^v) →
    ∃ x y u : ℕ, n = 4*x^4 + y^2 + 2*u*(u+1) + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a350012_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn _
  by_cases hn' : n ≤ 5000
  · exact h₁ n hn hn'
  · have htail : 5000 < n := Nat.lt_of_not_ge hn'
    by_cases hs : ScalableHit n
    · obtain ⟨s, k, hslo, hshi, rfl⟩ := hs
      exact scale16_pow (h₁ s hslo hshi) k
    · by_cases he : EvenForm n
      · exact even_form_sound he
      · apply odd_form_sound
        refine h₃ n htail hs ?_ he
        by_contra hc
        have hm := Nat.mod_lt n (by decide : 0 < 4)
        exact he (h₂ n htail hs (by omega))

end OMA.R_oeis_a350012_R1_H2_R1_H2_R1

