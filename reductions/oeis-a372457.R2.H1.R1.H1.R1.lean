import OMAReductions.R_oeis_a372457_R2_H1_R1

/-!
Split H1 interval 512 < e at e = 812.
-/

namespace OMA.R_oeis_a372457_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ e : ℕ, 512 < e → e ≤ 812 → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 13^e ∣ k^2+k+1}

def H2 : Prop :=
  ∀ e : ℕ, 812 < e → sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤
    sInf {k : ℕ | 13^e ∣ k^2+k+1}

theorem main : H1 → H2 → OMA.R_oeis_a372457_R2_H1_R1.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 812
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_oeis_a372457_R2_H1_R1_H1_R1
