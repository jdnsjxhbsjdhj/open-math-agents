import FormalConjectures.Wikipedia.WieferichMirimanoffPrime

-- Reduction WieferichMirimanoffPrime.isMirimanoffPrime_iff.R2 of Can a prime $p$ satisfy $2^{p-1} \equiv 1 \pmod{p^2}$ and $3^{p-1} \equiv 1 \pmod{p^2}$? — isMirimanoffPrime iff
-- Credit: @Ethant35
/-
Split repeated prime factors of Φₙ(3) at the smallest possible unramified
prime n+1. Every larger unramified prime factor is at least 2n+1.
The concentration argument works for any nonzero base and any prime power.
For base three the two exceptional orders are 5 and 1006002 (see OEIS A306450).
Both are verified here, as is the converse from failed tests to a new prime.
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2

open Polynomial Finset

/-- The boundary p = n + 1, where 3 would generate the nonzero residues. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 1006002 → (n + 1).Prime →
    ¬ ((n : ℤ) + 1) ^ 2 ∣ eval 3 (cyclotomic n ℤ)

/-- Repeated larger prime divisors of the same sequence of integer values. -/
def H2 : Prop :=
  ∀ n p : ℕ, 5 < n → p.Prime → 2 * n < p →
    ¬ (p : ℤ) ^ 2 ∣ eval 3 (cyclotomic n ℤ)

lemma order_from_factor {a p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hlt : n < p)
    (hd : (p : ℤ) ∣ eval (a : ℤ) (cyclotomic n ℤ)) :
    n = orderOf (a : ZMod p) ∧ n ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) (Nat.not_dvd_of_pos_of_lt hn hlt)
  have hr : IsRoot (cyclotomic n (ZMod p)) (a : ZMod p) := by
    rw [IsRoot.def]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      (cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom (ZMod p))).trans h
  have hprim := isRoot_cyclotomic_iff.mp hr
  refine ⟨hprim.eq_orderOf, ?_⟩
  rw [hprim.eq_orderOf]
  apply ZMod.orderOf_dvd_card_sub_one
  intro hz
  have hh := hprim.pow_eq_one
  rw [hz, zero_pow hn.ne'] at hh
  exact zero_ne_one hh

lemma factorization_at (a m : ℕ) (hm : 0 < m) :
    ∏ d ∈ m.divisors, eval (a : ℤ) (cyclotomic d ℤ) = (a : ℤ) ^ m - 1 := by
  rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hm, eval_sub, eval_pow, eval_X, eval_one]

/-- The entire p-part lies in one cyclotomic value, even with multiplicities. -/
theorem concentrate {p a : ℕ} (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ (a : ℤ) ^ (p - 1) - 1 ↔
    (p : ℤ) ^ k ∣ eval (a : ℤ) (cyclotomic (orderOf (a : ZMod p)) ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos := Nat.sub_pos_of_lt hp.one_lt
  let n := orderOf (a : ZMod p)
  let F := fun d => eval (a : ℤ) (cyclotomic d ℤ)
  have hn : n ∈ (p - 1).divisors :=
    Nat.mem_divisors.mpr ⟨ZMod.orderOf_dvd_card_sub_one ha, hpos.ne'⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have rest : ¬ (p : ℤ) ∣ ∏ d ∈ (p - 1).divisors.erase n, F d := by
    apply hpi.not_dvd_finsetProd
    intro d hd hdiv
    obtain ⟨hne, hd'⟩ := mem_erase.mp hd
    have hle := Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd')
    exact hne (order_from_factor hp (Nat.pos_of_mem_divisors hd') (by omega) hdiv).1
  rw [← factorization_at a (p - 1) hpos, ← mul_prod_erase _ F hn]
  exact ⟨hpi.pow_dvd_of_dvd_mul_right k rest, fun h => dvd_mul_of_dvd_left h _⟩

theorem mirimanoff_iff_factor {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    IsMirimanoffPrime p ↔
      (p : ℤ) ^ 2 ∣ eval 3 (cyclotomic (orderOf (3 : ZMod p)) ℤ) := by
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases Nat.prime_three.eq_one_or_self_of_dvd p hd with h | h
    · exact hp.ne_one h
    · exact hne h
  have hh := concentrate hp h3 2
  norm_num only [Nat.cast_ofNat] at hh
  rw [← hh]
  have hiff : IsMirimanoffPrime p ↔ p ^ 2 ∣ 3 ^ (p - 1) - 1 :=
    ⟨fun h => h.sq_dvd_pow_sub_one, fun h => ⟨hp, h⟩⟩
  rw [hiff, ← Int.natCast_dvd_natCast, Int.natCast_sub (Nat.one_le_pow _ _ (by decide : 0 < (3 : ℕ)))]
  push_cast
  rfl

lemma small_index {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hsmall : n ≤ 5) (hlt : n < p)
    (hd : (p : ℤ) ^ 2 ∣ eval 3 (cyclotomic n ℤ)) : p = 11 := by
  have hd' : (p : ℤ) ^ 2 ∣ (3 : ℤ) ^ n - 1 := by
    apply hd.trans
    simpa only [eval_sub, eval_pow, eval_X, eval_one] using
      (eval_dvd (x := (3 : ℤ)) (cyclotomic.dvd_X_pow_sub_one n ℤ))
  have hlow := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hn
  have hupp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hsmall
  have hdvd : p ^ 2 ∣ 3 ^ n - 1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_sub (by omega : 1 ≤ 3 ^ n)]
    push_cast
    exact hd'
  have hbound := Nat.le_of_dvd (by omega : 0 < 3 ^ n - 1) hdvd
  have hplt : p < 16 := by
    have : p ^ 2 ≤ 242 := by omega
    nlinarith
  have cases : ∀ i : Fin 6, ∀ r : Fin 16, 0 < i.val → i.val < r.val → r.val.Prime →
      r.val ^ 2 ∣ 3 ^ i.val - 1 → r.val = 11 := by decide +kernel
  exact cases ⟨n, by omega⟩ ⟨p, hplt⟩ hn hlt hp hdvd

/-- A concrete check on the exception at the boundary. -/
lemma order_large : orderOf (3 : ZMod 1006003) = 1006002 := by
  have translate (k : ℕ) : (3 : ZMod 1006003) ^ k = 1 ↔ 3 ^ k ≡ 1 [MOD 1006003] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    norm_num
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [translate]
    decide +kernel
  intro r hr hd
  rw [show 1006002 = 2 * 3 ^ 2 * 55889 by decide, hr.dvd_mul, hr.dvd_mul] at hd
  have hl : r = 2 ∨ r = 3 ∨ r = 55889 := by
    rcases hd with (hr2 | hr3) | hr5
    · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r hr2).resolve_left hr.ne_one)
    · exact Or.inr (Or.inl ((Nat.prime_three.eq_one_or_self_of_dvd r
        (hr.dvd_of_dvd_pow hr3)).resolve_left hr.ne_one))
    · have hprime : Nat.Prime 55889 := by norm_num
      exact Or.inr (Or.inr ((hprime.eq_one_or_self_of_dvd r hr5).resolve_left hr.ne_one))
  rcases hl with rfl | rfl | rfl <;> rw [Ne, translate] <;> decide +kernel

/-- A failure of either test would give a new Mirimanoff prime. -/
theorem new_prime_of_repeated_factor {p n : ℕ} (hp : p.Prime) (hn : 5 < n) (hlt : n < p)
    (hexc : n = 1006002 → p ≠ n + 1) (hd : (p : ℤ) ^ 2 ∣ eval 3 (cyclotomic n ℤ)) :
    IsMirimanoffPrime p ∧ p ≠ 11 ∧ p ≠ 1006003 := by
  have hd1 : (p : ℤ) ∣ eval ((3 : ℕ) : ℤ) (cyclotomic n ℤ) := by
    norm_num only [Nat.cast_ofNat]
    exact (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hd
  have ho := (order_from_factor hp (by omega) hlt hd1).1
  norm_num only [Nat.cast_ofNat] at ho
  refine ⟨(mirimanoff_iff_factor hp (by omega)).mpr (ho ▸ hd), ?_, ?_⟩
  · intro he
    subst p
    have h11 : orderOf (3 : ZMod 11) = 5 := by
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      apply orderOf_eq_prime <;> decide
    omega
  · intro he
    subst p
    rw [order_large] at ho
    exact hexc ho (by omega)

theorem main : H1 → H2 → type_of% @WieferichMirimanoffPrime.isMirimanoffPrime_iff := by
  intro hboundary hlarge p
  constructor
  · intro h
    have hp := h.prime
    have hne : p ≠ 3 := by
      intro he
      subst p
      exact (by decide : ¬ IsMirimanoffPrime 3) h
    have hd := (mirimanoff_iff_factor hp hne).mp h
    let n := orderOf (3 : ZMod p)
    let : Fact p.Prime := ⟨hp⟩
    have h3 : (3 : ZMod p) ≠ 0 := by
      have : ¬ p ∣ 3 := fun hf =>
        hne ((Nat.prime_three.eq_one_or_self_of_dvd _ hf).resolve_left hp.ne_one)
      simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp this
    have hpos := Nat.sub_pos_of_lt hp.one_lt
    have hdiv : n ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h3
    have hn : 0 < n := Nat.pos_of_dvd_of_pos hdiv hpos
    have hnlt : n < p := by have := Nat.le_of_dvd hpos hdiv; omega
    change (p : ℤ) ^ 2 ∣ eval 3 (cyclotomic n ℤ) at hd
    by_cases hs : n ≤ 5
    · exact Or.inl (small_index hp hn hs hnlt hd)
    by_cases hprop : 2 * n < p
    · exact (hlarge n p (by omega) hp hprop hd).elim
    have he := Nat.eq_of_dvd_of_lt_two_mul hpos.ne' hdiv (by omega)
    have hp1 : p = n + 1 := by omega
    by_cases hex : n = 1006002
    · exact Or.inr (by omega)
    exfalso
    apply hboundary n (by omega) hex (hp1 ▸ hp)
    rw [hp1, Nat.cast_add, Nat.cast_one] at hd
    exact hd
  · rintro (rfl | rfl)
    · exact WieferichMirimanoffPrime.isMirimanoffPrime_and_not_isWieferichPrime_11.1
    · exact WieferichMirimanoffPrime.isMirimanoffPrime_and_not_isWieferichPrime_1006003.1

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2
