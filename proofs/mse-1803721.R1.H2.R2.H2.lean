import OMAReductions.R_mse_1803721_R1_H2_R2

-- Step mse-1803721.R1.H2.R2.H2: hypothesis H2 of reduction mse-1803721.R1.H2.R2
-- Credit: @survexman
-- H2 := ∀ p m : ℕ, p.Prime → 128 ≤ p → p < 2048 → Odd m →   ¬ p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1

/-!
Proof. For odd `m` put `r = m % (p - 1)`, which is odd. By Fermat `x ^ m ≡ x ^ r [MOD p]`
for `x = 2, 3`, and `a ≡ b [MOD p]` gives `a ^ p ≡ b ^ p [MOD p ^ 2]`
(`dvd_sub_pow_of_dvd_sub`). Hence `3 ^ (p m) + 2 ^ (p m) + 1` is congruent modulo `p ^ 2` to
`(3 ^ r % p) ^ p + (2 ^ r % p) ^ p + 1`, and modulo `p` to `3 ^ r + 2 ^ r + 1`. A kernel
certificate checks, for every prime `128 ≤ p < 2048` and every odd `r < p - 1`, that either
`p ∤ 3 ^ r + 2 ^ r + 1` or the lifted value is nonzero modulo `p ^ 2` (172 such pairs need the
second test). Composite `p` in the range are skipped by a small divisor `≤ 46`.
-/

namespace M18H2

/-- Odd residues `r = 2k+1`, `k < K`: either `p ∤ 3^r+2^r+1`, or the `p`-th power lift is nonzero mod `p^2`. -/
def goodAux (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    ((3 ^ (2 * k + 1) + 2 ^ (2 * k + 1) + 1) % p != 0 ||
      ((3 ^ (2 * k + 1) % p) ^ p + (2 ^ (2 * k + 1) % p) ^ p + 1) % (p * p) != 0) && goodAux p k

/-- Some `2 ≤ d ≤ D` with `d < p` divides `p`. -/
def smallDiv (p : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => (2 ≤ d + 1 && d + 1 < p && p % (d + 1) == 0) || smallDiv p d

def allGood (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (smallDiv (lo + n) 46 || goodAux (lo + n) ((lo + n - 1) / 2)) && allGood lo n

theorem goodAux_spec (p : ℕ) : ∀ K, goodAux p K = true → ∀ k < K,
    (3 ^ (2 * k + 1) + 2 ^ (2 * k + 1) + 1) % p ≠ 0 ∨
      ((3 ^ (2 * k + 1) % p) ^ p + (2 ^ (2 * k + 1) % p) ^ p + 1) % (p * p) ≠ 0 := by
  intro K
  induction K with
  | zero => intro _ k hk; omega
  | succ K ih =>
    intro h k hk
    simp only [goodAux, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

theorem smallDiv_spec (p : ℕ) : ∀ D, smallDiv p D = true → ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ p := by
  intro D
  induction D with
  | zero => intro h; simp [smallDiv] at h
  | succ D ih =>
    intro h
    simp only [smallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨D + 1, h1, h2, Nat.dvd_of_mod_eq_zero h3⟩
    · exact ih h

theorem allGood_spec (lo : ℕ) : ∀ N, allGood lo N = true → ∀ n < N,
    smallDiv (lo + n) 46 = true ∨ goodAux (lo + n) ((lo + n - 1) / 2) = true := by
  intro N
  induction N with
  | zero => intro _ n hn; omega
  | succ N ih =>
    intro h n hn
    simp only [allGood, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
    · exact ih h.2 n hn
    · exact h.1

theorem allGood_cert : allGood 128 1920 = true := by decide +kernel

/-- `a ≡ b [MOD p]` lifts to `a ^ p ≡ b ^ p [MOD p ^ 2]`. -/
theorem pow_lift (p a b : ℕ) (h : a ≡ b [MOD p]) : a ^ p ≡ b ^ p [MOD p ^ 2] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := (b : ℤ)) (b := (a : ℤ)) h 1
  simpa using this

theorem h2_core : ∀ p m : ℕ, p.Prime → 128 ≤ p → p < 2048 → Odd m →
    ¬ p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1 := by
  intro p m hp h1 h2 hm hdvd
  have := Fact.mk hp
  have hcert := allGood_spec 128 1920 allGood_cert (p - 128) (by omega)
  rw [show 128 + (p - 128) = p by omega] at hcert
  have hgood : goodAux p ((p - 1) / 2) = true := by
    rcases hcert with h | h
    · obtain ⟨d, hd2, hdp, hdd⟩ := smallDiv_spec p 46 h
      exact absurd ((Nat.Prime.eq_one_or_self_of_dvd hp d hdd)) (by omega)
    · exact h
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  set r := m % (p - 1) with hr
  have hp1 : 0 < p - 1 := by omega
  have hrodd : r % 2 = 1 := by
    obtain ⟨t, ht⟩ := hpodd
    obtain ⟨s, hs⟩ := hm
    have : (p - 1) = 2 * t := by omega
    rw [hr, this]
    have := Nat.mod_mod_of_dvd m (show 2 ∣ 2 * t from dvd_mul_right 2 t)
    omega
  set k := r / 2 with hk
  have hrk : r = 2 * k + 1 := by omega
  have hkl : k < (p - 1) / 2 := by
    have : r < p - 1 := Nat.mod_lt _ hp1
    omega
  have hc := goodAux_spec p _ hgood k hkl
  rw [← hrk] at hc
  -- Fermat: x^m ≡ x^r mod p for x coprime to p
  have hferm : ∀ x : ℕ, ¬ p ∣ x → x ^ m ≡ x ^ r [MOD p] := by
    intro x hx
    rw [← ZMod.natCast_eq_natCast_iff]
    have hx0 : (x : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hm' : m = (p - 1) * (m / (p - 1)) + r := (Nat.div_add_mod m (p - 1)).symm
    push_cast
    rw [hm', pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow, one_mul]
  have h3 : 3 ^ m ≡ 3 ^ r % p [MOD p] :=
    (hferm 3 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)).trans
      (Nat.mod_modEq _ _).symm
  have h2' : 2 ^ m ≡ 2 ^ r % p [MOD p] :=
    (hferm 2 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)).trans
      (Nat.mod_modEq _ _).symm
  have hA : 3 ^ (p * m) + 2 ^ (p * m) + 1 ≡
      (3 ^ r % p) ^ p + (2 ^ r % p) ^ p + 1 [MOD p ^ 2] := by
    rw [mul_comm p m, pow_mul, pow_mul]
    exact ((pow_lift p _ _ h3).add (pow_lift p _ _ h2')).add_right 1
  have hX : ((3 ^ r % p) ^ p + (2 ^ r % p) ^ p + 1) % (p * p) = 0 := by
    rw [← pow_two]
    exact (hA.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  rcases hc with hc | hc
  · apply hc
    have hXp : p ∣ (3 ^ r % p) ^ p + (2 ^ r % p) ^ p + 1 :=
      (dvd_mul_right p p).trans (Nat.dvd_of_mod_eq_zero hX)
    rw [← Nat.dvd_iff_mod_eq_zero]
    have hZ : ((((3 ^ r % p) ^ p + (2 ^ r % p) ^ p + 1 : ℕ)) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hXp
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hZ ⊢
    rw [ZMod.pow_card, ZMod.pow_card] at hZ
    simpa [ZMod.natCast_mod] using hZ
  · exact hc hX

end M18H2

theorem OMA.solution : OMA.R_mse_1803721_R1_H2_R2.H2 := by
  unfold OMA.R_mse_1803721_R1_H2_R2.H2
  exact M18H2.h2_core
