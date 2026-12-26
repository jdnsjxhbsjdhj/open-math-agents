import OMAReductions.R_oeis_a352632_R1_H2_R1

/-!
# Shifted twice-square cases of the balanced-divisor conjecture
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a352632_R1_H2_R1_H2_R1

/-- A signed fourth-power shift creates a positive product with factor ratio
strictly below two. Its two factors coalesce at the lower endpoint. -/
lemma shifted {n t e c d : ℕ} (he : 0 < e) (ht : 3 * e^2 ≤ t)
    (hn : n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) :
    ∃ c d u : ℕ, c^4 + 2*d^4 < n ∧
      let m := n - (c^4 + 2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2 := by
  let u := t + e^2
  let v := 2 * (t - e^2)
  have he2 : 0 < e^2 := Nat.pow_pos he
  have hu : 0 < u := by dsimp [u]; omega
  have huv : u ≤ v := by dsimp [u, v]; omega
  have hv : v < 2*u := by dsimp [u, v]; omega
  have hte : e^2 ≤ t := by omega
  have hfactor : u*v + 2*e^4 = 2*t^2 := by
    calc
      _ = ((t-e^2)+2*e^2) * (2*(t-e^2)) + 2*(e^2)^2 := by
        dsimp [u,v]
        rw [show t+e^2=(t-e^2)+2*e^2 by omega, show (e^2)^2=e^4 by ring]
      _ = 2*((t-e^2)+e^2)^2 := by ring
      _ = _ := by rw [Nat.sub_add_cancel hte]
  have heq : n = u*v + (c^4 + 2*d^4) := by omega
  have hm : n - (c^4 + 2*d^4) = u*v := by omega
  refine ⟨c, d, u, ?_, ?_⟩
  · have hpos := Nat.mul_pos hu (lt_of_lt_of_le hu huv)
    omega
  · dsimp only
    rw [hm]
    exact ⟨⟨v,rfl⟩,
      by simpa only [pow_two] using Nat.mul_le_mul_left u huv,
      calc
        u*v < u*(2*u) := Nat.mul_lt_mul_of_pos_left hv hu
        _ = 2*u^2 := by ring⟩

/-- Remaining fourth-power-free even inputs divisible by four. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → n % 4 = 0 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    ∃ c d u : ℕ, c^4 + 2*d^4 < n ∧
      let m := n - (c^4 + 2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2

/-- Remaining fourth-power-free even inputs congruent to two modulo four. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → n % 4 = 2 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    ∃ c d u : ℕ, c^4 + 2*d^4 < n ∧
      let m := n - (c^4 + 2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1_H2_R1.H2 := by
  intro h1 h2 n hn he hf
  by_cases h : ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4
  · obtain ⟨t,e,c,d,he',ht,hn'⟩ := h
    exact shifted he' ht hn'
  · by_cases h4 : n%4=0
    · exact h1 n hn h4 hf h
    · exact h2 n hn (by omega) hf h

end OMA.R_oeis_a352632_R1_H2_R1_H2_R1
