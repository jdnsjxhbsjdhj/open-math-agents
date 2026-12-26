import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
import Mathlib

-- Step Erdos242.erdos_242.variants.schinzel_generalization.R2.H2: hypothesis H2 of reduction Erdos242.erdos_242.variants.schinzel_generalization.R2
-- Credit: @xup5
-- Proof: for every a >= 1 and prime q. If q | a, descend a = q b (a / q^(k+1) = b / q^k).
-- Otherwise pick a prime l (Dirichlet + CRT) with a | l + 1 and q a non-residue mod l (quadratic reciprocity),
-- so l | q^m + 1 with m = l / 2 (Euler). With K = phi(a) (m + 1), a | q^K + l, and
-- a / q^K = 1/x + 1/(q^(K-m) x c) + 1/(q^K x c) where q^K + l = a x and q^m + 1 = l c.

namespace OMA.Erdos242SchinzelR2H2

theorem oblath2 {a q i m r : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hm : 1 ≤ m)
    (hr : r ∣ q ^ m + 1) (har : a ∣ q ^ (m + i) + r) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (q ^ (m + i) : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨c, hc⟩ := hr
  obtain ⟨x, hx⟩ := har
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, zero_mul] at hc
      exact absurd hc (Nat.succ_ne_zero _)
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc
      exact absurd hc (Nat.succ_ne_zero _)
    · exact h
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, mul_zero] at hx
      exact absurd hx (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hr0 (Nat.le_add_left r _)))
    · exact h
  have hqi : 2 ≤ q ^ i := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : q ^ i < q ^ (m + i) := by
    apply Nat.pow_lt_pow_right <;> omega
  have hxc : 0 < x * c := Nat.mul_pos hx0 hc0
  have h1 : x < q ^ i * x * c := by
    have e1 : 2 * x ≤ q ^ i * x := Nat.mul_le_mul_right x hqi
    have e2 : q ^ i * x ≤ q ^ i * x * c := Nat.le_mul_of_pos_right _ hc0
    linarith
  have h2 : q ^ i * x * c < q ^ (m + i) * x * c := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hlt hxc
  refine ⟨x, q ^ i * x * c, q ^ (m + i) * x * c, hx0, h1, h2, ?_⟩
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hx0' : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hc0' : (c : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hxQ : (q : ℚ) ^ (m + i) + r = a * x := by exact_mod_cast hx
  have hcQ : (q : ℚ) ^ m + 1 = r * c := by exact_mod_cast hc
  have key : (a : ℚ) * x * c = (q : ℚ) ^ (m + i) * c + (q : ℚ) ^ m + 1 := by
    linear_combination (c : ℚ) * hxQ.symm - hcQ
  have hxc' : ((x : ℚ) * c) ≠ 0 := mul_ne_zero hx0' hc0'
  push_cast
  calc (a : ℚ) / (q : ℚ) ^ (m + i) = a * (x * c) / ((q : ℚ) ^ (m + i) * (x * c)) :=
        (mul_div_mul_right _ _ hxc').symm
    _ = ((q : ℚ) ^ (m + i) * c + (q : ℚ) ^ m + 1) / ((q : ℚ) ^ (m + i) * (x * c)) := by
        rw [← key]; ring
    _ = 1 / (x : ℚ) + 1 / ((q : ℚ) ^ i * x * c) + 1 / ((q : ℚ) ^ (m + i) * x * c) := by
        rw [pow_add]; field_simp <;> ring

/-- Dirichlet in two coprime moduli at once. -/
theorem dirichlet_crt {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n)
    (u : ZMod m) (v : ZMod n) (hu : IsUnit u) (hv : IsUnit v) (N : ℕ) :
    ∃ l : ℕ, N < l ∧ l.Prime ∧ (l : ZMod m) = u ∧ (l : ZMod n) = v := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero hm hn⟩
  let e := ZMod.chineseRemainder hmn
  have hc : IsUnit (e.symm (u, v)) := (Prod.isUnit_iff.mpr ⟨hu, hv⟩).map e.symm
  obtain ⟨l, hlN, hlp, hl⟩ := Nat.forall_exists_prime_gt_and_eq_mod hc N
  have h2 : e (l : ZMod (m * n)) = (u, v) := by rw [hl]; exact e.apply_symm_apply _
  have h3 : e (l : ZMod (m * n)) = ((l : ZMod m), (l : ZMod n)) := by
    rw [map_natCast]
    first | rfl | (ext <;> simp)
  rw [h3] at h2
  exact ⟨l, hlN, hlp, (Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩

/-- A prime l with a ∣ l + 1 and q a quadratic non-residue mod l, so l ∣ q ^ (l / 2) + 1. -/
theorem good_prime {a q : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hqa : ¬ q ∣ a) :
    ∃ l : ℕ, 2 < l ∧ l.Prime ∧ a ∣ l + 1 ∧ l ∣ q ^ (l / 2) + 1 := by
  haveI := Fact.mk hq
  -- step 1: a prime l > max q 2 with a ∣ l + 1 and legendreSym l q = -1
  have key : ∃ l : ℕ, 2 < l ∧ q < l ∧ l.Prime ∧ a ∣ l + 1 ∧
      ∀ hl : Fact l.Prime, @legendreSym l hl (q : ℤ) = -1 := by
    by_cases hq2 : q = 2
    · subst hq2
      have hcop : Nat.Coprime 8 a := by
        have h1 : Nat.Coprime 2 a := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hqa
        simpa using Nat.Coprime.pow_left 3 h1
      obtain ⟨l, hlN, hlp, hl8, hla⟩ := dirichlet_crt (by norm_num) (by omega) hcop
        ((3 : ℕ) : ZMod 8) (-1 : ZMod a) ((ZMod.isUnit_iff_coprime 3 8).mpr (by norm_num))
        isUnit_one.neg 2
      have hmod8 : l % 8 = 3 := by
        have := (ZMod.natCast_eq_natCast_iff' l 3 8).mp hl8
        simpa using this
      have hdvd : a ∣ l + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hla]; ring
      refine ⟨l, hlN, by omega, hlp, hdvd, fun hl => ?_⟩
      have hl2 : l ≠ 2 := by omega
      have := @legendreSym.at_two l hl hl2
      have hodd : l % 2 = 1 := by omega
      push_cast
      rw [this, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hodd, hmod8]
    · have hqodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hq2
      have hcop : Nat.Coprime (4 * a) q := by
        apply Nat.Coprime.mul
        · have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
          simpa using Nat.Coprime.pow_left 2 h2q
        · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa)
      have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
      have h4' : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4' with h4 | h4
      · -- q = 1 mod 4: l = non-residue mod q
        obtain ⟨n0, hn0⟩ := FiniteField.exists_nonsquare hchar
        have hn0z : n0 ≠ 0 := by rintro rfl; exact hn0 ⟨0, by ring⟩
        obtain ⟨l, hlN, hlp, hl4, hlq⟩ := dirichlet_crt (by omega) hq.ne_zero hcop
          (-1 : ZMod (4 * a)) n0 isUnit_one.neg (isUnit_iff_ne_zero.mpr hn0z) q
        have h4a : 4 * a ∣ l + 1 := by
          rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hl4]; ring
        have hl43 : l % 4 = 3 := by
          have : 4 ∣ l + 1 := dvd_trans (Dvd.intro a rfl) h4a
          omega
        refine ⟨l, by omega, hlN, hlp, dvd_trans (Dvd.intro_left 4 rfl) h4a, fun hl => ?_⟩
        have hlq2 : l ≠ 2 := by omega
        rw [@legendreSym.quadratic_reciprocity_one_mod_four q l _ hl h4 hlq2]
        rw [legendreSym.eq_neg_one_iff']
        rw [hlq]; exact hn0
      · -- q = 3 mod 4: l = 1 mod q
        obtain ⟨l, hlN, hlp, hl4, hlq⟩ := dirichlet_crt (by omega) hq.ne_zero hcop
          (-1 : ZMod (4 * a)) (1 : ZMod q) isUnit_one.neg isUnit_one q
        have h4a : 4 * a ∣ l + 1 := by
          rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hl4]; ring
        have hl43 : l % 4 = 3 := by
          have : 4 ∣ l + 1 := dvd_trans (Dvd.intro a rfl) h4a
          omega
        refine ⟨l, by omega, hlN, hlp, dvd_trans (Dvd.intro_left 4 rfl) h4a, fun hl => ?_⟩
        rw [@legendreSym.quadratic_reciprocity_three_mod_four q l _ hl h4 hl43]
        have h1 : legendreSym q (l : ℤ) = 1 := by
          rw [legendreSym.eq_one_iff' q (by rw [hlq]; exact one_ne_zero)]
          rw [hlq]; exact ⟨1, by ring⟩
        rw [h1]
  obtain ⟨l, hl2, hql, hlp, hal, hleg⟩ := key
  haveI hlf := Fact.mk hlp
  have he := legendreSym.eq_pow l (q : ℤ)
  rw [hleg hlf] at he
  refine ⟨l, hl2, hlp, hal, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have : ((q : ℤ) : ZMod l) = (q : ZMod l) := Int.cast_natCast q
  rw [this] at he
  rw [← he]
  simp

/-- Every numerator a ≥ 1 not divisible by q. -/
theorem coprime_case {a q : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hqa : ¬ q ∣ a) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (q ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨l, hl2, hlp, hal, hlq⟩ := good_prime ha hq hqa
  have hq2 := hq.two_le
  set m := l / 2 with hm_def
  have hm : 1 ≤ m := by omega
  have hφ : 1 ≤ Nat.totient a := by
    first | exact Nat.totient_pos.mpr (by omega) | exact Nat.totient_pos (by omega)
  set K := Nat.totient a * (m + 1) with hK
  have hKm : m + 1 ≤ K := by
    calc m + 1 = 1 * (m + 1) := (one_mul _).symm
      _ ≤ Nat.totient a * (m + 1) := Nat.mul_le_mul_right _ hφ
  have hcopqa : Nat.Coprime q a := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqa
  have hpow : q ^ K ≡ 1 [MOD a] := by
    have h1 := Nat.ModEq.pow_totient hcopqa
    rw [hK, pow_mul]
    simpa using h1.pow (m + 1)
  have hdiv : a ∣ q ^ (m + (K - m)) + l := by
    have hKeq : m + (K - m) = K := by omega
    rw [hKeq]
    have h2 : q ^ K + l ≡ 1 + l [MOD a] := Nat.ModEq.add_right l hpow
    have h3 : 1 + l ≡ 0 [MOD a] := by
      rw [add_comm]; exact (Nat.modEq_zero_iff_dvd).mpr hal
    exact (Nat.modEq_zero_iff_dvd).mp (h2.trans h3)
  exact ⟨m + (K - m), by omega, oblath2 hq2 (by omega) hm hlq hdiv⟩

theorem all_numerators : ∀ a q : ℕ, 1 ≤ a → q.Prime → ∃ k : ℕ, 1 ≤ k ∧
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (q ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  intro a
  induction' a using Nat.strong_induction_on with a ih
  intro q ha hq
  have hq2 := hq.two_le
  by_cases hqa : q ∣ a
  · obtain ⟨b, rfl⟩ := hqa
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, mul_zero] at ha; omega
      · exact h
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hblt : b < q * b := by nlinarith
    obtain ⟨k, hk, x, y, z, hx, hxy, hyz, heq⟩ := ih b hblt q hb0 hq
    refine ⟨k + 1, by omega, x, y, z, hx, hxy, hyz, ?_⟩
    rw [← heq]
    push_cast
    rw [pow_succ]
    field_simp <;> ring
  · exact coprime_case ha hq hqa

end OMA.Erdos242SchinzelR2H2

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H2 := by
  intro a q ha hq
  exact OMA.Erdos242SchinzelR2H2.all_numerators a q (by omega) hq
