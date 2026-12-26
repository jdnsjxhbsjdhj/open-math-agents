import OMAReductions.R_oeis_a359494_R1

/-!
A359494, reduction by @MMexicann. The connection with zeroless 7-smooth
integers is noted by David A. Corneth in https://oeis.org/A359494.
Here the input digit powers are eliminated. We keep the necessary support
condition for 7, whose only nonzero single-digit multiple is itself.
The two bounds below remain conjectural.
-/

namespace OMA.R_oeis_a359494_R1_H1_R1

/-- The branch with no factor of five, including the case of odd units mod ten. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ x y z : ℕ,
    let ds := Nat.digits 10 (2^x * 3^y * 7^z)
    0 ∉ ds → (0 < z → 7 ∈ ds) → x + y + z ≤ B

/-- The branch ending in five. The exponent of five must be positive. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ x y z : ℕ, 0 < x →
    let ds := Nat.digits 10 (5^x * 3^y * 7^z)
    0 ∉ ds → (0 < z → 7 ∈ ds) → x + y + z ≤ B

private lemma digitFactors (d : ℕ) (hd : 0 < d) (hu : d < 10) :
    ∃ a b c r : ℕ, d = 2^a * 3^b * 5^c * 7^r ∧ (0 < r → d = 7) := by
  interval_cases d
  · exact ⟨0, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨0, 0, 1, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨0, 0, 0, 1, by decide⟩
  · exact ⟨3, 0, 0, 0, by decide⟩
  · exact ⟨0, 2, 0, 0, by decide⟩

private lemma normalize (e : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d ∧ d < 10) :
    ∃ a b c r : ℕ, (∏ d ∈ s, d ^ e d) = 2^a * 3^b * 5^c * 7^r ∧
      (0 < r → 7 ∈ s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, 0, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨lo, hi⟩ := hs d (Finset.mem_insert_self _ _)
    obtain ⟨a, b, c, r, h, h7⟩ := digitFactors d lo hi
    obtain ⟨u, v, w, t, hp, ht⟩ := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
    refine ⟨a*e d+u, b*e d+v, c*e d+w, r*e d+t, ?_, ?_⟩
    · rw [Finset.prod_insert hd, hp, show d ^ e d = (2^a * 3^b * 5^c * 7^r) ^ e d
        from congrArg (fun x : ℕ => x ^ e d) h]
      simp only [pow_add, pow_mul, mul_pow]
      ring
    · intro hr
      by_cases hpos : 0 < r
      · exact Finset.mem_insert.mpr (.inl (h7 hpos).symm)
      · rw [show r = 0 by omega, zero_mul, zero_add] at hr
        exact Finset.mem_insert_of_mem (ht hr)

private lemma cap (p x y z B : ℕ) (hp : p ≤ 7) (h : x + y + z ≤ B) :
    p^x * 3^y * 7^z ≤ 7^B := by
  calc
    _ ≤ 7^x * 7^y * 7^z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hp x)
        (Nat.pow_le_pow_left (by decide : 3 ≤ 7) y))
    _ = 7^(x+y+z) := by rw [pow_add, pow_add]
    _ ≤ 7^B := Nat.pow_le_pow_right (by decide) h

theorem main : H1 → H2 → OMA.R_oeis_a359494_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  apply (Set.finite_Iic (7^(B+C) : ℕ)).subset
  intro k hk
  obtain ⟨hk, h0, e, he⟩ := hk
  obtain ⟨a, b, c, r, hp, h7⟩ := normalize e (Nat.digits 10 k).toFinset (by
    intro d hd
    have hm := List.mem_toFinset.mp hd
    exact ⟨Nat.pos_of_ne_zero (fun h => h0 (h ▸ hm)), Nat.digits_lt_base (by decide) hm⟩)
  have heq := he.trans hp
  have hr (h : 0 < r) := List.mem_toFinset.mp (h7 h)
  change k ≤ 7^(B+C)
  by_cases hc : c = 0
  · rw [hc, pow_zero, mul_one] at heq
    have h := hB a b r (heq ▸ h0) (heq ▸ hr)
    rw [heq]
    exact cap _ _ _ _ _ (by decide) (by omega)
  have ha : a = 0 := by
    by_contra ha
    have hd : 10 ∣ k := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
      refine ⟨2^i * 3^b * 5^j * 7^r, ?_⟩
      rw [heq, pow_succ, pow_succ]
      ring
    apply h0
    rw [Nat.digits_of_two_le_of_pos (by decide) hk, Nat.mod_eq_zero_of_dvd hd]
    exact List.mem_cons_self
  rw [ha, pow_zero, one_mul, mul_comm (3^b) (5^c)] at heq
  have h := hC c b r (by omega) (heq ▸ h0) (heq ▸ hr)
  rw [heq]
  exact cap _ _ _ _ _ (by decide) (by omega)

end OMA.R_oeis_a359494_R1_H1_R1
