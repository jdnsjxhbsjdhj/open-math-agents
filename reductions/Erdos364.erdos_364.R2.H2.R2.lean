import OMAReductions.R_Erdos364_erdos_364_R2

namespace OMA.R_Erdos364_erdos_364_R2_H2_R2

open OMA.R_Erdos364_erdos_364_R2

/-- Separate the even part of each exponent from a possible triple. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Powerful n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

theorem decomposition : H1 := by
  unfold H1
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0, 1, by decide⟩
  | prime_pow p k hp =>
    intro h
    by_cases hk : k = 1
    · rw [hk, pow_one] at h
      have hd := h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hp.ne_zero⟩)
      have hl := Nat.le_of_dvd hp.pos hd
      nlinarith [hp.two_le]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨p ^ t, 1, by rw [ht, pow_add]; ring⟩
    · refine ⟨p ^ (t - 1), p, ?_⟩
      have he : k = (t - 1) * 2 + 3 := by omega
      rw [he, pow_add, pow_mul]
  | coprime x y hx hy hc ix iy =>
    intro h
    obtain ⟨u, v⟩ := (full_mul_iff_of_coprime (by omega) (by omega) hc).mp h
    obtain ⟨a,b,rfl⟩ := ix u
    obtain ⟨c,d,rfl⟩ := iy v
    exact ⟨a*c,b*d,by ring⟩

/-- A restricted family of quartic Pell equations with a cube coefficient. -/
def H2 : Prop :=
  ∀ m x y : ℕ, 2 ∣ m → 15 ≤ y → y % 8 = 7 →
    m ^ 4 ≠ x ^ 2 * y ^ 3 + 1

lemma odd_sq_mod (a : ℕ) (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

lemma cube_residue (a b : ℕ) (ho : a ^ 2 * b ^ 3 % 2 = 1) :
    a ^ 2 * b ^ 3 % 8 = b % 8 := by
  rw [Nat.mul_mod, Nat.pow_mod, Nat.pow_mod b] at ho
  have ha : a % 2 = 1 := by
    by_contra hn
    rw [show a % 2 = 0 by omega] at ho
    simp at ho
  have hb : b % 2 = 1 := by
    by_contra hn
    rw [show b % 2 = 0 by omega] at ho
    simp at ho
  rw [show b ^ 3 = b ^ 2 * b by ring, Nat.mul_mod, odd_sq_mod a ha,
    Nat.mul_mod (b ^ 2), odd_sq_mod b hb]
  simp

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_R2.H2 := by
  intro split quartic n m hr hs _ triple
  obtain ⟨hl, hm, hu⟩ := triple
  have he := middle_even_of_full_triple hl hu
  rw [hs] at he
  have hme := Nat.prime_two.dvd_of_dvd_pow he
  obtain ⟨a,b,hb⟩ := split n hl
  obtain ⟨c,d,hd⟩ := split (n+2) hu
  have hn : 4 ∣ n+1 := four_dvd_middle_of_full_triple hl hm hu
  have rb := cube_residue a b (by omega)
  have rd := cube_residue c d (by omega)
  have hmpos : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega] at hs
  have hd1 : d ≠ 1 := by
    intro e
    rw [e, one_pow, mul_one] at hd
    have lt : m < c := by
      by_contra! h
      nlinarith
    nlinarith
  have bounds : 3 ≤ b ∧ 5 ≤ d := by omega
  have eq : m ^ 4 = (a*c) ^ 2 * (b*d) ^ 3 + 1 := by
    calc
      m ^ 4 = (n+1)^2 := by rw [hs]; ring
      _ = n * (n+2) + 1 := by ring
      _ = _ := by rw [hd, hb]; ring
  apply quartic m (a*c) (b*d) hme (by nlinarith [bounds.1,bounds.2]) _ eq
  rw [Nat.mul_mod]
  have cases : (b % 8 = 3 ∧ d % 8 = 5) ∨ (b % 8 = 7 ∧ d % 8 = 1) := by omega
  rcases cases with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> decide

end OMA.R_Erdos364_erdos_364_R2_H2_R2
