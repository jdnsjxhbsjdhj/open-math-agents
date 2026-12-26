import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R2

/-- A nine-residue calculation. The powers of two have period six modulo nine. -/
def H1 : Prop :=
  ∀ r : Fin 9, 10 ≤ ((Finset.univ.filter fun i : Fin 13 => r.val ≠ 2 ^ (i.val + 1) % 9)).card

/-- Sieve the remaining shifts after fixing the largest prime square.
Only smaller primes need to be tested, and the cofactor is odd. -/
def H2 : Prop :=
  ∀ (q a : ℕ) (j : Fin 13), q.Prime → 37 ≤ q → q < 2 ^ 25 →
    Odd a → a ≤ 2 ^ 50 / q ^ 2 →
    let n := q ^ 2 * a + 2 ^ (j.val + 1)
    2 ^ 13 < n → n < 2 ^ 50 → ¬ 3 ∣ n → j ∈ (Finset.univ.filter fun i : Fin 13 => (n % 9) ≠ 2 ^ (i.val + 1) % 9) →
    ∃ i ∈ ((Finset.univ.filter fun i : Fin 13 => (n % 9) ≠ 2 ^ (i.val + 1) % 9)).erase j,
      ∀ b : ℕ, b.Prime → 3 < b → b < q → ¬ b ^ 2 ∣ n - 2 ^ (i.val + 1)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1.H2 := by
  intro hcount sieve n hn hlo hhi hthree p hinj hp
  let s := (Finset.univ.filter fun i : Fin 13 => (n % 9) ≠ 2 ^ (i.val + 1) % 9)
  have hc : 10 ≤ s.card := hcount ⟨_, Nat.mod_lt n (by decide : 0 < 9)⟩
  have active (i : Fin 13) (hi : i ∈ s) : ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
    have hle : 2 ^ (i.val + 1) ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : i.val + 1 ≤ 13)).trans hlo.le
    intro hd
    apply (Finset.mem_filter.mp hi).2
    have hz : (n - 2 ^ (i.val + 1)) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    calc
      n % 9 = (n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1)) % 9 := by rw [Nat.sub_add_cancel hle]
      _ = _ := by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod]
  have inj : Set.InjOn p ↑s := fun i hi k hk => hinj (active i hi) (active k hk)
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image p (Finset.card_pos.mp (by omega))
  obtain ⟨prime, -, upper, hd⟩ := hp j (active j hj)
  have lower : 37 ≤ p j := by
    by_contra! h
    have sub : s.image p ⊆ (Finset.range 37).filter (fun b => b.Prime ∧ 3 < b) := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hpr, hgt, -⟩ := hp i (active i hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hmax i hi).trans_lt h), hpr, hgt⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj] at bound
    have small : ((Finset.range 37).filter (fun b => b.Prime ∧ 3 < b)).card = 9 := by decide
    omega
  obtain ⟨a, ha⟩ := hd
  have hle : 2 ^ (j.val + 1) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : j.val + 1 ≤ 13)).trans hlo.le
  have eq : p j ^ 2 * a + 2 ^ (j.val + 1) = n := by rw [← ha, Nat.sub_add_cancel hle]
  have odd : Odd a := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro he
    apply Nat.not_even_iff_odd.mpr hn
    rw [even_iff_two_dvd, ← eq]
    exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_pow_self 2 (Nat.succ_ne_zero _))
  have bound : a ≤ 2 ^ 50 / p j ^ 2 := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm, ← ha]
    exact (Nat.sub_le _ _).trans hhi.le
  have test := sieve (p j) a j prime lower upper odd bound
  dsimp only at test
  rw [eq] at test
  obtain ⟨i, hi, free⟩ := test hlo hhi hthree hj
  obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
  obtain ⟨pr, gt, -, div⟩ := hp i (active i his)
  exact free (p i) pr gt (lt_of_le_of_ne (hmax i his) (fun e => hne (inj his hj e))) div

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R2
