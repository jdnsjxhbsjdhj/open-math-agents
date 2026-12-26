import OMAReductions.R_Erdos1160_erdos_1160_R2

namespace OMA.R_Erdos1160_erdos_1160_R2_H2_R1

open Group

/-- In odd order the identity is the only real element.
Conjugation inverting x has square fixing x, hence fixes x by odd order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) →
    ∀ x y : G, y * x * y⁻¹ = x⁻¹ → x = 1
theorem real_identity : H1 := by
  intro G _ _ ho x y h
  obtain ⟨k, hk⟩ := ho
  have power (z : G) : (z ^ 2) ^ k * z = 1 := by
    rw [← pow_mul, ← pow_succ, ← hk, pow_card_eq_one']
  have hi : y * x⁻¹ * y⁻¹ = x := by
    simpa [mul_assoc] using congrArg Inv.inv h
  have hc : Commute (y ^ 2) x := by
    apply mul_right_cancel (b := (y ^ 2)⁻¹)
    rw [mul_assoc x, mul_inv_cancel, mul_one, pow_two, mul_inv_rev]
    calc
      _ = y * (y * x * y⁻¹) * y⁻¹ := by simp only [mul_assoc]
      _ = x := by rw [h, hi]
  have he := (hc.pow_left k).eq
  have hp : (y ^ 2) ^ k = y⁻¹ := eq_inv_of_mul_eq_one_left (power y)
  rw [hp] at he
  have hx : x = x⁻¹ := by
    calc
      x = y * (y⁻¹ * x) := (mul_inv_cancel_left y x).symm
      _ = x⁻¹ := by rw [he, ← mul_assoc, h]
  have hs : x ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hx
  simpa [hs] using power x


/-- A finite minimal nonabelian simple group has a nonidentity real element. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    (∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H) →
    ∃ x y : G, x ≠ 1 ∧ y * x * y⁻¹ = x⁻¹

theorem solve (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      Odd (Nat.card G) → Group.IsSolvable G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn ho
    have proper : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H := by
      intro H hH
      have lt : Nat.card H < Nat.card G :=
        lt_of_not_ge (fun h => hH (Subgroup.eq_top_of_le_card H h))
      exact ih _ (lt.trans_eq hn) H rfl (Odd.of_dvd_nat ho H.card_subgroup_dvd_card)
    by_cases hc : ∀ a b : G, a * b = b * a
    · exact Group.isSolvable_of_comm hc
    push Not at hc
    obtain ⟨a, b, hab⟩ := hc
    let : Nontrivial G := ⟨a * b, b * a, hab⟩
    by_contra bad
    have : IsSimpleGroup G := by
      refine { eq_bot_or_eq_top_of_normal := ?_ }
      intro N hN
      by_cases ht : N = ⊤
      · exact Or.inr ht
      left
      by_contra hb
      have lt : Nat.card (G ⧸ N) < Nat.card G := by
        conv_rhs => rw [N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hb)
      exact bad ((isSolvable_iff_subgroup_quotient N).mpr
        ⟨proper N ht, ih _ (lt.trans_eq hn) (G ⧸ N) rfl
          (Odd.of_dvd_nat ho N.card_quotient_dvd_card)⟩)
    obtain ⟨x, y, hx, hy⟩ := h₂ G ⟨a, b, hab⟩ proper
    exact hx (h₁ G ho x y hy)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R2.H2 := by
  intro h₁ h₂ G ho
  exact solve h₁ h₂ _ G rfl ho

end OMA.R_Erdos1160_erdos_1160_R2_H2_R1
