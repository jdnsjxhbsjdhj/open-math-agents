import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1

/-!
Split H1 interval 100 < n at n = 400.
-/

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1

open OeisA7468

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → n % 2 = 0 → a n % 4 = 0 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    (a n / 4).sqrt ^ 2 < a n / 4

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → n % 2 = 0 → a n % 4 = 0 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    (a n / 4).sqrt ^ 2 < a n / 4

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1
