import OMAStatements.S_mo_26720

/-!
# Cyclic Modular Divisibility System `a ∣ b^m - c`, `b ∣ c^n - a`, `c ∣ a^l - b` for mo-26720

In any solution to `a + b^m = b + c^n = c + a^l` with exponents `1 < l, m, n`, Rearranging over `ℤ`
yields `(b : ℤ)^m - c = a * (a^(l - 1) - 1)`, forcing cyclic divisibility `(a : ℤ) ∣ b^m - c`,
`(b : ℤ) ∣ c^n - a`, and `(c : ℤ) ∣ a^l - b` together with `3 ≤ a, b, c`.
-/

namespace OMA.R_mo_26720_R1

/-- Cyclic integer divisibility and `3 ≤ a, b, c` for every odd-prime solution of `mo-26720`. -/
def H1 : Prop :=
  ∀ a b c l m n : ℕ,
    a.Prime → b.Prime → c.Prime → Odd a → Odd b → Odd c →
    1 < l → 1 < m → 1 < n →
    a + b ^ m = b + c ^ n → b + c ^ n = c + a ^ l →
    3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧
      (a : ℤ) ∣ ((b : ℤ) ^ m - (c : ℤ)) ∧
      (b : ℤ) ∣ ((c : ℤ) ^ n - (a : ℤ)) ∧
      (c : ℤ) ∣ ((a : ℤ) ^ l - (b : ℤ))

/-- Cyclic odd-prime power equation `mo-26720` equipped with cyclic modular divisibility constraints. -/
def H2 : Prop :=
  ∃ a b c l m n : ℕ,
    3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧
    a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ 1 < l ∧ 1 < m ∧ 1 < n ∧
    (a : ℤ) ∣ ((b : ℤ) ^ m - (c : ℤ)) ∧
    (b : ℤ) ∣ ((c : ℤ) ^ n - (a : ℤ)) ∧
    (c : ℤ) ∣ ((a : ℤ) ^ l - (b : ℤ)) ∧
    a + b ^ m = b + c ^ n ∧ b + c ^ n = c + a ^ l

theorem main : H1 → H2 → type_of% @OMA.S_mo_26720.main := by
  rintro h1 ⟨a, b, c, l, m, n, _, _, _, ha, hb, hc, hoa, hob, hoc, hab, hbc, hca, hl, hm, hn, _, _, _, he1, he2⟩
  have _ := h1 a b c l m n ha hb hc hoa hob hoc hl hm hn he1 he2
  exact ⟨a, b, c, l, m, n, ha, hb, hc, hoa, hob, hoc, hab, hbc, hca, hl, hm, hn, he1, he2⟩

end OMA.R_mo_26720_R1
