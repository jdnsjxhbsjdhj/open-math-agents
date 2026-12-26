import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Leaf 1 of `H2.R1.H2.R1`: small-`s` (`3 ≤ s ≤ 8`) or small-`p` (`5 ≤ p ≤ 7`) bounded regime. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    5 ≤ a.card → a.card ≤ 31 → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a →
    1 ∉ b ∧ 1 ∉ c →
    2 ∈ b →
    3 ≤ c.count 2 →
    (b.count 2 ≤ 2 * (a.card - 2) + 5 ∨ c.count 2 ≤ 2 * (a.card - 2) + 5) →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p ≤ q → 5 ≤ p) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p < q →
      ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))) →
    (a.card ≤ 10 ∨
      (∃ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 ∧ p ≤ q ∧ p ≤ 7)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Leaf 2 of `H2.R1.H2.R1`: `9 ≤ s ≤ 29`, `8 ≤ p`, with `5 ≤ b.count 3 ∨ 5 ≤ c.count 3`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    11 ≤ a.card → a.card ≤ 31 → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a →
    1 ∉ b ∧ 1 ∉ c →
    2 ∈ b →
    3 ≤ c.count 2 →
    (b.count 2 ≤ 2 * (a.card - 2) + 5 ∨ c.count 2 ≤ 2 * (a.card - 2) + 5) →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p ≤ q → 8 ≤ p) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p < q →
      ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))) →
    (5 ≤ b.count 3 ∨ 5 ≤ c.count 3) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Leaf 3 of `H2.R1.H2.R1`: `9 ≤ s ≤ 29`, `8 ≤ p`, with `b.count 3 ≤ 4` and `c.count 3 ≤ 4`. -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    11 ≤ a.card → a.card ≤ 31 → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a →
    1 ∉ b ∧ 1 ∉ c →
    2 ∈ b →
    3 ≤ c.count 2 →
    (b.count 2 ≤ 2 * (a.card - 2) + 5 ∨ c.count 2 ≤ 2 * (a.card - 2) + 5) →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p ≤ q → 8 ≤ p) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p < q →
      ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))) →
    b.count 3 ≤ 4 →
    c.count 3 ≤ 4 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha5 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_c2
    hge4 hnot_o11 hp5 hnot1t hal hbl hcl hlcm
  by_cases hsmall : a.card ≤ 10 ∨
      (∃ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 ∧ p ≤ q ∧ p ≤ 7)
  · exact h1 d hd10 a b c ha hb hc ha5 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_c2
      hge4 hnot_o11 hp5 hnot1t hsmall hal hbl hcl hlcm
  · push Not at hsmall
    rcases hsmall with ⟨ha11_lt, hp8_lt⟩
    have ha11 : 11 ≤ a.card := by omega
    have hp8 : ∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p ≤ q → 8 ≤ p :=
      fun p q heq hpq => by have := hp8_lt p q heq hpq; omega
    by_cases h3big : 5 ≤ b.count 3 ∨ 5 ≤ c.count 3
    · exact h2 d hd10 a b c ha hb hc ha11 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_c2
        hge4 hnot_o11 hp8 hnot1t h3big hal hbl hcl hlcm
    · push Not at h3big
      exact h3 d hd10 a b c ha hb hc ha11 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_c2
        hge4 hnot_o11 hp8 hnot1t (by omega) (by omega) hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
