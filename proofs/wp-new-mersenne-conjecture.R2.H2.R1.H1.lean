import OMAReductions.R_wp_new_mersenne_conjecture_R2_H2_R1

-- Credit: @longvvy

open OMA.S_wp_new_mersenne_conjecture

-- Binary modular exponentiation for Lucas certificates.
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e => ((mpow n a k (e / 2)) ^ 2 * a ^ (e % 2)) % n

private lemma mpow_spec (n a k e : ℕ) (h : e < 2 ^ k) :
    (mpow n a k e : ZMod n) = (a : ZMod n) ^ e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, mpow]
  | succ k ih =>
    rw [pow_succ] at h
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (e / 2) (by omega), ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

private lemma mpow_one (n a e : ℕ) (he : e < 2 ^ 44) :
    (a : ZMod n) ^ e = 1 ↔ mpow n a 44 e % n = 1 % n := by
  rw [← mpow_spec n a 44 e he, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff']

private def Checked (n a m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → (a : ZMod n) ^ ((n - 1) / r) ≠ 1

private lemma doneFactors (n a : ℕ) : Checked n a 1 := by
  intro r hr hd
  exact (hr.ne_one (Nat.eq_one_of_dvd_one hd)).elim

private lemma factorStep {n a : ℕ} (r k m : ℕ) (hr : r.Prime)
    (hb : (n - 1) / r < 2 ^ 44)
    (ht : mpow n a 44 ((n - 1) / r) % n ≠ 1 % n)
    (tail : Checked n a m) : Checked n a (r ^ k * m) := by
  intro d hd h
  rcases hd.dvd_mul.mp h with hl | hl
  · have he := (Nat.prime_dvd_prime_iff_eq hd hr).mp (hd.dvd_of_dvd_pow hl)
    subst d
    exact fun hx => ht ((mpow_one n a _ hb).mp hx)
  · exact tail d hd hl

private lemma certify (n a : ℕ) (hb : n - 1 < 2 ^ 44)
    (ht : mpow n a 44 (n - 1) % n = 1 % n) (hc : Checked n a (n - 1)) : n.Prime :=
  lucas_primality n a ((mpow_one n a _ hb).mpr ht) hc

private lemma prime228479 : Nat.Prime 228479 := by
  refine certify 228479 11 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 114239 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 71 1 1609 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 1609 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime278557 : Nat.Prime 278557 := by
  refine certify 278557 2 (by decide) (by decide +kernel) ?_
  refine factorStep 2 2 69639 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 23213 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 139 1 167 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 167 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime7432339208719 : Nat.Prime 7432339208719 := by
  refine certify 7432339208719 3 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 3716169604359 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 1238723201453 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 101 1 12264586153 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 44029 1 278557 (by norm_num) (by decide) (by decide +kernel) ?_
  refine factorStep 278557 1 1 prime278557 (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime2550183799 : Nat.Prime 2550183799 := by
  refine certify 2550183799 11 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 1275091899 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 425030633 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 83 2 61697 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 103 1 599 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 599 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime104124649 : Nat.Prime 104124649 := by
  refine certify 104124649 7 (by decide) (by decide +kernel) ?_
  refine factorStep 2 3 13015581 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 4338527 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 53 1 81859 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 109 1 751 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 751 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime4506937 : Nat.Prime 4506937 := by
  refine certify 4506937 11 (by decide) (by decide +kernel) ?_
  refine factorStep 2 3 563367 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 187789 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 7 1 26827 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 139 1 193 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 193 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime150287 : Nat.Prime 150287 := by
  refine certify 150287 5 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 75143 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 163 1 461 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 461 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime2349023 : Nat.Prime 2349023 := by
  refine certify 2349023 5 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 1174511 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 13 1 90347 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 167 1 541 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 541 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime3690437 : Nat.Prime 3690437 := by
  refine certify 3690437 2 (by decide) (by decide +kernel) ?_
  refine factorStep 2 2 922609 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 173 1 5333 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 5333 1 1 (by norm_num) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime164504919713 : Nat.Prime 164504919713 := by
  refine certify 164504919713 3 (by decide) (by decide +kernel) ?_
  refine factorStep 2 5 5140778741 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 7 1 734396963 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 199 1 3690437 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3690437 1 1 prime3690437 (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime297371 : Nat.Prime 297371 := by
  refine certify 297371 6 (by decide) (by decide +kernel) ?_
  refine factorStep 2 1 148685 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 5 1 29737 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 131 1 227 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 227 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime1504073 : Nat.Prime 1504073 := by
  refine certify 1504073 3 (by decide) (by decide +kernel) ?_
  refine factorStep 2 3 188009 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 229 1 821 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 821 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime13822297 : Nat.Prime 13822297 := by
  refine certify 13822297 5 (by decide) (by decide +kernel) ?_
  refine factorStep 2 3 1727787 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 3 1 575929 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 269 1 2141 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 2141 1 1 (by norm_num) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private lemma prime1121297 : Nat.Prime 1121297 := by
  refine certify 1121297 3 (by decide) (by decide +kernel) ?_
  refine factorStep 2 4 70081 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 11 1 6371 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 23 1 277 (by decide +kernel) (by decide) (by decide +kernel) ?_
  refine factorStep 277 1 1 (by decide +kernel) (by decide) (by decide +kernel) ?_
  exact doneFactors _ _

private def Witness (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
    q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p

private lemma witness {p : ℕ} (hp : p.Prime) (q : ℕ) (hq : q.Prime)
    (h : 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧ q ^ 2 ≤ 2 ^ p - 1 ∧
      4 ^ p % q = 1 % q ∧ 4 % q ≠ 1 % q) : Witness p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd, hr, hb, he, hn⟩ := h
  refine ⟨q, hq, hd, hr, hb, orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using (ZMod.natCast_eq_natCast_iff' (4 ^ p) 1 q).mpr he
  · simpa using mt (ZMod.natCast_eq_natCast_iff' 4 1 q).mp hn

private lemma cover : ∀ i : Fin 301, let p := i.val
    5 ≤ p → p.Prime → ¬(2 * p + 1).Prime →
    (¬ ∃ k : Fin 9, p = 2 ^ k.val + 1 ∨ p + 1 = 2 ^ k.val ∨
      p = 4 ^ k.val + 3 ∨ p + 3 = 4 ^ k.val) →
    p = 37 ∨ p = 43 ∨ p = 47 ∨ p = 59 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨
      p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 137 ∨ p = 139 ∨
      p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 181 ∨ p = 193 ∨
      p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 241 ∨
      p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨ p = 283 := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R2_H2_R1.H1 := by
  intro p hle hp h5 hf ht
  have casesP := cover ⟨p, Nat.lt_succ_of_le hle⟩ h5 hp ht
    (fun ⟨k, hk⟩ => hf ⟨k.val, hk⟩)
  change p = 37 ∨ p = 43 ∨ p = 47 ∨ p = 59 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨
      p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 137 ∨ p = 139 ∨
      p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 181 ∨ p = 193 ∨
      p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 241 ∨
      p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨ p = 283 at casesP
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness hp 223 (by decide +kernel) (by decide +kernel)
  · exact witness hp 431 (by decide +kernel) (by decide +kernel)
  · exact witness hp 283 (by decide +kernel) (by decide +kernel)
  · exact witness hp 2833 (by norm_num) (by decide +kernel)
  · exact witness hp 228479 prime228479 (by decide +kernel)
  · exact witness hp 439 (by decide +kernel) (by decide +kernel)
  · exact witness hp 2687 (by norm_num) (by decide +kernel)
  · exact witness hp 971 (by decide +kernel) (by decide +kernel)
  · exact witness hp 7432339208719 prime7432339208719 (by decide +kernel)
  · exact witness hp 2550183799 prime2550183799 (by decide +kernel)
  · exact witness hp 643 (by decide +kernel) (by decide +kernel)
  · exact witness hp 104124649 prime104124649 (by decide +kernel)
  · exact witness hp 1097 (by decide +kernel) (by decide +kernel)
  · exact witness hp 4506937 prime4506937 (by decide +kernel)
  · exact witness hp 1193 (by decide +kernel) (by decide +kernel)
  · exact witness hp 18121 (by norm_num) (by decide +kernel)
  · exact witness hp 15073 (by norm_num) (by decide +kernel)
  · exact witness hp 150287 prime150287 (by decide +kernel)
  · exact witness hp 2349023 prime2349023 (by decide +kernel)
  · exact witness hp 1811 (by decide +kernel) (by decide +kernel)
  · exact witness hp 6563 (by norm_num) (by decide +kernel)
  · exact witness hp 7487 (by norm_num) (by decide +kernel)
  · exact witness hp 164504919713 prime164504919713 (by decide +kernel)
  · exact witness hp 4643 (by norm_num) (by decide +kernel)
  · exact witness hp 18287 (by norm_num) (by decide +kernel)
  · exact witness hp 297371 prime297371 (by decide +kernel)
  · exact witness hp 1504073 prime1504073 (by decide +kernel)
  · exact witness hp 2411 (by norm_num) (by decide +kernel)
  · exact witness hp 1579 (by decide +kernel) (by decide +kernel)
  · exact witness hp 13822297 prime13822297 (by decide +kernel)
  · exact witness hp 1627 (by decide +kernel) (by decide +kernel)
  · exact witness hp 1121297 prime1121297 (by decide +kernel)
  · exact witness hp 1699 (by decide +kernel) (by decide +kernel)
