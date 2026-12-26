import OMAReductions.R_Erdos364_erdos_364_R1

namespace OMA.R_Erdos364_erdos_364_R1_H3_R2

private theorem oddPart (a x : ℕ) (h : a * x^2 % 2 = 1) :
    a * x^2 % 4 = a % 4 := by
  have hx : x % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod] at h
    by_contra hn
    have he : x % 2 = 0 := by omega
    simp [he] at h
  have hs : x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases show x % 4 = 1 ∨ x % 4 = 3 by omega with h1 | h1 <;> rw [h1] <;> decide
  rw [Nat.mul_mod, hs, mul_one, Nat.mod_mod]

/-- Extract the squarefree part. Each odd prime exponent in a powerful
number is at least three, so the squarefree part divides the square root
of the remaining square. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Nat.Powerful m →
    ∃ a x : ℕ, Squarefree a ∧ a ∣ x ∧ m = a * x^2

/-- When the largest term is a square, two Pell equations share its root. -/
def H2 : Prop :=
  ∀ a b x y z : ℕ, Squarefree a → Squarefree b → a.Coprime b →
    a % 4 = 3 → a ∣ x → b ∣ y →
    a * x^2 + 2 = z^2 → b * y^2 + 1 = z^2 → False

/-- Remaining simultaneous equations with coprime squarefree coefficients.
Both outer coefficients are nontrivial and lie in opposite odd classes. -/
def H3 : Prop :=
  ∀ a b c x y z : ℕ, Squarefree a → Squarefree b → Squarefree c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    a % 4 = 3 → c % 4 = 1 → 5 ≤ c →
    a ∣ x → b ∣ y → c ∣ z →
    a * x^2 + 1 = b * y^2 → b * y^2 + 1 = c * z^2 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos364_erdos_364_R1.H3 := by
  rintro extract squareCase generalCase n hn ⟨p, q, r⟩
  obtain ⟨a, x, sa, ax, ha⟩ := extract n (by omega) p
  obtain ⟨b, y, sb, by', hb⟩ := extract (n + 1) (by omega) q
  obtain ⟨c, z, sc, cz, hc⟩ := extract (n + 2) (by omega) r
  have da : a ∣ n := ⟨_, ha⟩
  have db : b ∣ n + 1 := ⟨_, hb⟩
  have dc : c ∣ n + 2 := ⟨_, hc⟩
  have ab := Nat.Coprime.of_dvd da db (by simp [Nat.coprime_self_add_right])
  have bc := Nat.Coprime.of_dvd db dc (by
    change (n + 1).Coprime (n + 1 + 1)
    simp [Nat.coprime_self_add_right])
  have ac := Nat.Coprime.of_dvd da dc (by
    rw [Nat.coprime_self_add_right, Nat.coprime_two_right, Nat.odd_iff]
    omega)
  have ra := oddPart a x (by omega)
  have rc := oddPart c z (by omega)
  by_cases h : c = 1
  · rw [h, one_mul] at hc
    exact squareCase a b x y z sa sb ab (by omega) ax by' (by omega) (by omega)
  · exact generalCase a b c x y z sa sb sc ab ac bc (by omega) (by omega)
      (by omega) ax by' cz (by omega) (by omega)

end OMA.R_Erdos364_erdos_364_R1_H3_R2
