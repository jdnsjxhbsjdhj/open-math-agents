import OMAReductions.R_mo_495190_R1

-- Reduction mo-495190.R1.H2.R1 of step mo-495190.R1.H2
-- Credit: @cngilliland

namespace OMA.R_mo_495190_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  (¬ ∃ t : ℕ, (2*p).totient = 2^(t+1)) →
  ∃ q : ℕ, q.Prime ∧ q < 2*p ∧ orderOf (q : ZMod (2*p)) = (2*p).totient

def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ q : ℕ, q.Prime ∧ q < 2*p^2 ∧ orderOf (q : ZMod (2*p^2)) = (2*p^2).totient

open Subgroup

theorem lift_generator_of_card_dvd_pow {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] [IsCyclic G] (f : G →* H) (x : G) (j : ℕ)
    (hcard : Nat.card G ∣ Nat.card H ^ j)
    (hx : orderOf (f x) = Nat.card H) : orderOf x = Nat.card G := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  have htop : zpowers g = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hg]
  have hm : x ∈ zpowers g := by simp [htop]
  obtain ⟨a, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hm
  have hgen : orderOf (f g) = Nat.card H := by
    apply Nat.dvd_antisymm (orderOf_dvd_natCard _)
    rw [← hx, map_pow]
    exact orderOf_pow_dvd _
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hcop : (Nat.card H).Coprime a := by
    change Nat.gcd (Nat.card H) a = 1
    rw [map_pow, orderOf_pow, hgen] at hx
    by_contra h
    have dpos : 0 < Nat.gcd (Nat.card H) a := Nat.gcd_pos_of_pos_left _ hpos
    have dgt : 1 < Nat.gcd (Nat.card H) a := by omega
    exact (Nat.ne_of_lt (Nat.div_lt_self hpos dgt)) hx
  have hcopG : (Nat.card G).Coprime a :=
    ((hcop.symm.pow_right j).coprime_dvd_right hcard).symm
  rw [orderOf_pow, hg, hcopG.gcd_eq_one, Nat.div_one]


theorem lift_mod_twice_prime_power {p k q : ℕ} (hp : p.Prime) (ho : Odd p)
    (hk : 2 ≤ k) (hq : q.Coprime (2 * p))
    (hx : orderOf (q : ZMod (2 * p ^ 2)) = (2 * p ^ 2).totient) :
    orderOf (q : ZMod (2 * p ^ k)) = (2 * p ^ k).totient := by
  have : NeZero (2 * p ^ k) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ hp.ne_zero)⟩
  have : NeZero (2 * p ^ 2) := ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero _ hp.ne_zero)⟩
  have : IsCyclic (ZMod (2*p^k))ˣ :=
    (ZMod.isCyclic_units_two_mul_iff_of_odd _ (ho.pow)).mpr
      (ZMod.isCyclic_units_of_prime_pow p hp (by intro h; subst p; exact (by decide : ¬ Odd (2 : ℕ)) ho) k)
  have hd : 2*p^2 ∣ 2*p^k := mul_dvd_mul_left 2 (pow_dvd_pow _ hk)
  have hc : q.Coprime (2*p^k) := by
    rcases Nat.coprime_mul_iff_right.mp hq with ⟨h₂, hp'⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨h₂, hp'.pow_right _⟩
  let u := ZMod.unitOfCoprime q hc
  let f := ZMod.unitsMap hd
  have hf : ((f u : (ZMod (2*p^2))ˣ) : ZMod (2*p^2)) = (q : ZMod (2*p^2)) := by
    change ZMod.castHom hd _ ((u : (ZMod (2*p^k))ˣ) : ZMod (2*p^k)) = _
    rw [ZMod.coe_unitOfCoprime, map_natCast]
  have hc₁ : Nat.card (ZMod (2*p^k))ˣ = (2*p^k).totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have hc₂ : Nat.card (ZMod (2*p^2))ˣ = (2*p^2).totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have ht : Nat.card (ZMod (2*p^k))ˣ ∣ (Nat.card (ZMod (2*p^2))ˣ)^k := by
    rw [hc₁,hc₂, Nat.totient_two_mul_of_odd (ho.pow),Nat.totient_two_mul_of_odd (ho.pow),
      Nat.totient_prime_pow hp (by omega : 0 < k),Nat.totient_prime_pow_succ hp 1,pow_one,mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le _ _)) (dvd_pow_self _ (by omega))
  have hunit : orderOf (f u) = Nat.card (ZMod (2*p^2))ˣ := by
    rw [← orderOf_injective _ Units.coeHom_injective (f u), Units.coeHom_apply, hf, hx, hc₂]
  have hlift := lift_generator_of_card_dvd_pow f u k ht hunit
  rwa [← orderOf_injective _ Units.coeHom_injective u, Units.coeHom_apply,
    ZMod.coe_unitOfCoprime,hc₁] at hlift



theorem square_case_suffices_for_higher_powers {p k : ℕ}
    (hp : p.Prime) (ho : Odd p) (hk : 2 ≤ k)
    (h₂ : ∃ q : ℕ, q.Prime ∧ q < 2*p^2 ∧
      orderOf (q : ZMod (2*p^2)) = (2*p^2).totient) :
    ∃ q : ℕ, q.Prime ∧ q < 2*p^k ∧
      orderOf (q : ZMod (2*p^k)) = (2*p^k).totient := by
  obtain ⟨q, hq, hlt, horder⟩ := h₂
  have ht : (2*p^2).totient ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.mul_pos (by decide) (pow_pos hp.pos _))).ne'
  have hu : IsUnit (q : ZMod (2*p^2)) := by
    apply (isUnit_pow_iff ht).mp
    rw [← horder, pow_orderOf_eq_one]
    exact isUnit_one
  have hcop : q.Coprime (2*p) :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right
      (mul_dvd_mul_left 2 (by simpa only [pow_one] using
        (pow_dvd_pow p (by decide : 1 ≤ 2))))
  have hmono : 2*p^2 ≤ 2*p^k :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos hk)
  exact ⟨q, hq, hlt.trans_le hmono, lift_mod_twice_prime_power hp ho hk hcop horder⟩

theorem primeRoot_transport {m n : ℕ} (e : m = n)
    (h : ∃ q : ℕ, q.Prime ∧ q < m ∧ orderOf (q : ZMod m) = m.totient) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n.totient := by
  subst n
  exact h

theorem main : H1 → H2 → OMA.R_mo_495190_R1.H2 := by
  intro h₁ h₂
  intro p k hp ho hk hpow
  by_cases h : k = 1
  · subst k
    exact primeRoot_transport (m := 2*p) (n := 2*p^1) (by rw [pow_one])
      (h₁ p hp ho (by simpa only [pow_one] using hpow))
  · exact square_case_suffices_for_higher_powers hp ho (by omega) (h₂ p hp ho)

end OMA.R_mo_495190_R1_H2_R1
