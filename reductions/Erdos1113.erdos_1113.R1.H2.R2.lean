import OMAReductions.R_Erdos1113_erdos_1113_R1

namespace OMA.R_Erdos1113_erdos_1113_R1_H2_R2

/-- A numerical seed, verifiable by the Euclidean algorithm. -/
def H1 : Prop := Nat.Coprime ((44745755 ^ 4 * 4 * 16 ^ 1 : ℕ) + 1) (16 ^ 60 - 1)

lemma numericalSeed : H1 := by unfold H1; decide

/-- At some surviving residue the new common prime divisors of
16^(m*q)-1 and A(u)^q-(-1)^q number fewer than q, where A(u) = 44745755^4 * 4 * 16^u. -/
def H2 : Prop := ∀ m q : ℕ, 0 < m → 60 ∣ m → q.Prime →
  (∃ v : ℕ, (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ m = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ v : ℕ) : ZMod p) ≠ -1)) →
  ∃ u : ℕ, (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ m = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ u : ℕ) : ZMod p) ≠ -1) ∧ ∃ S : Finset ℕ, S.card < q ∧
    ∀ p : ℕ, p.Prime → orderOf ((16 : ZMod p) ^ m) = q →
      ((44745755 ^ 4 * 4 * 16 ^ u : ℕ) : ZMod p) ^ q = (-1) ^ q → p ∈ S

lemma seed (h : H1) : (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ 60 = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ 1 : ℕ) : ZMod p) ≠ -1) := by
  intro p hp he ha
  apply (Nat.Prime.not_coprime_iff_dvd).mpr ⟨p, hp, ?_, ?_⟩ h
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ha, neg_add_cancel]
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by decide : 1 ≤ 16 ^ 60)]
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact sub_eq_zero.mpr he

lemma liftStep (h : H2) (m q : ℕ) (hm : 0 < m) (hd : 60 ∣ m) (hq : q.Prime)
    (hv : ∃ v : ℕ, (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ m = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ v : ℕ) : ZMod p) ≠ -1)) : ∃ v : ℕ, (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ (m * q) = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ v : ℕ) : ZMod p) ≠ -1) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu, S, hs, cover⟩ := h m q hm hd hq hv
  by_contra hn
  have bad (i : Fin q) : ∃ p : ℕ, p.Prime ∧ ((16 : ZMod p) ^ m) ^ q = 1 ∧
      ((44745755 ^ 4 * 4 * 16 ^ u : ℕ) : ZMod p) * ((16 : ZMod p) ^ m) ^ i.val = -1 := by
    have hh : ¬ (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ (m*q) = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ (u + m*i.val) : ℕ) : ZMod p) ≠ -1) := fun hc => hn ⟨_, hc⟩
    push Not at hh
    obtain ⟨p, hp, he, ha⟩ := hh
    refine ⟨p, hp, by rwa [← pow_mul], ?_⟩
    simpa only [pow_add, pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_assoc] using ha
  choose f hf using bad
  have ord (i : Fin q) : orderOf ((16 : ZMod (f i)) ^ m) = q := by
    obtain ⟨hp, he, ha⟩ := hf i
    refine orderOf_eq_prime he fun e => hu _ hp e ?_
    simpa only [e, one_pow, mul_one] using ha
  have mem (i : Fin q) : f i ∈ S := by
    obtain ⟨hp, he, ha⟩ := hf i
    apply cover _ hp (ord i)
    rw [← ha, mul_pow, ← pow_mul, Nat.mul_comm i.val, pow_mul, he, one_pow, mul_one]
  have inj : Function.Injective (fun i : Fin q => (⟨f i, mem i⟩ : S)) := by
    intro i j hij
    have e : f i = f j := congrArg Subtype.val hij
    have hi := (hf i).2.2
    rw [e] at hi
    haveI : Fact (f j).Prime := ⟨(hf j).1⟩
    have nz : ((44745755 ^ 4 * 4 * 16 ^ u : ℕ) : ZMod (f j)) ≠ 0 := by
      intro z
      rw [z, zero_mul] at hi
      exact (neg_ne_zero.mpr one_ne_zero) hi.symm
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := (16 : ZMod (f j)) ^ m)
    · rw [ord j]; exact i.isLt
    · rw [ord j]; exact j.isLt
    · exact mul_left_cancel₀ nz (hi.trans (hf j).2.2.symm)
  exact hs.not_ge (by simpa using Fintype.card_le_of_injective _ inj)

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_R1.H2 := by
  intro h₁ h₂ B
  have allM : ∀ n : ℕ, 0 < n → ∃ u : ℕ, (∀ p : ℕ, p.Prime → (16 : ZMod p) ^ (60*n) = 1 →
      ((44745755 ^ 4 * 4 * 16 ^ u : ℕ) : ZMod p) ≠ -1) := by
    refine induction_on_primes (by simp) (by intro _; rw [Nat.mul_one]; exact ⟨1, seed h₁⟩) ?_
    intro q a hq ih hpos
    have ha : 0 < a := Nat.pos_of_mul_pos_left hpos
    rw [Nat.mul_comm q, ← Nat.mul_assoc]
    exact liftStep h₂ _ q (by positivity) (dvd_mul_right _ _) hq (ih ha)
  obtain ⟨u, hu⟩ := allM _ (Nat.factorial_pos B)
  refine ⟨u, ?_⟩
  intro p hp hb hd
  haveI : Fact p.Prime := ⟨hp⟩
  have eq : 44745755 ^ 4 * 2 ^ (4*u+2) = (44745755 ^ 4 * 4 * 16 ^ u : ℕ) := by
    rw [pow_add, pow_mul]
    ring
  rw [eq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one] at hd
  have ha := eq_neg_of_add_eq_zero_left hd
  have nz : (16 : ZMod p) ≠ 0 := by
    intro z
    have z4 : (4 : ZMod p) = 0 := by
      apply sq_eq_zero_iff.mp
      norm_num
      exact z
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, z4, mul_zero, zero_mul] at ha
    exact (neg_ne_zero.mpr one_ne_zero) ha.symm
  apply hu p hp _ ha
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < p-1 by have := hp.two_le; omega)
    (show p-1 ≤ B by omega)
  rw [hk, Nat.mul_comm 60, pow_mul, pow_mul, ZMod.pow_card_sub_one_eq_one nz,
    one_pow, one_pow]

end OMA.R_Erdos1113_erdos_1113_R1_H2_R2
