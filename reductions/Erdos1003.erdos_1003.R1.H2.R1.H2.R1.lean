import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1

-- The Euler product after adjoining a new prime.
def H1 : Prop := ∀ a p : ℕ, p.Prime → ¬ p ∣ a →
  p * a * (∏ r ∈ (p * a).primeFactors, (r - 1)) =
    (p - 1) * a.totient * (∏ r ∈ (p * a).primeFactors, r)

-- Write the two cofactor totients as g*y and g*x. The positive
-- determinant d = a*x - b*y fixes the multiplier t = (b-a-1)/d.
-- For example (a,b,g,x,y,d,t) = (4,255,2,64,1,1,250).
def H2 : Prop := ∀ N : ℕ, ∃ a b g x y d t : ℕ,
  N ≤ a ∧ 0 < d ∧ a.totient = g * y ∧ b.totient = g * x ∧
  a * x = b * y + d ∧ b = a + 1 + d * t ∧
  (x * t + 1).Prime ∧ ¬ (x * t + 1) ∣ a ∧
  (y * t + 1).Prime ∧ ¬ (y * t + 1) ∣ b

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1_H2_R1.H2 := by
  intro h1 h2 N hN
  obtain ⟨a,b,g,x,y,d,t,ha,_,hA,hB,hd,hb,hp,hpa,hq,hqb⟩ := h2 N
  have step : (x * t + 1) * a + 1 = (y * t + 1) * b := by
    calc
      _ = a * x * t + (a + 1) := by ring
      _ = y * t * b + (a + 1 + d * t) := by rw [hd]; ring
      _ = _ := by rw [← hb]; ring
  have lower : a ≤ (x * t + 1) * a := by rw [Nat.add_mul, one_mul]; omega
  refine ⟨(x * t + 1) * a, ha.trans lower, by omega, ?_⟩
  rw [step, h1 a _ hp hpa, h1 b _ hq hqb, hA, hB,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

end OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1
