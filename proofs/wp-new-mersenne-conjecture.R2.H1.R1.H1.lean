import OMAReductions.R_wp_new_mersenne_conjecture_R2_H1_R1

-- Credit: @longvvy

-- Repeated squaring with a structural recursion bound.
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % n
  | k + 1, e => ((mpow n a k (e / 2)) ^ 2 * a ^ (e % 2)) % n

private theorem mpow_spec (n a k e : ℕ) : mpow n a k e = a ^ e % n := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [mpow, ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

private theorem test_one (n a k e : ℕ) :
    (a : ZMod n) ^ e = 1 ↔ mpow n a k e = 1 % n := by
  rw [mpow_spec, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]

private theorem factor_mem {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons r l ih =>
    rw [List.prod_cons] at hd
    rw [List.forall_mem_cons] at hl
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((hl.1.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih hl.2 h))

private theorem certify (n a k : ℕ) (l : List ℕ)
    (hp : ∀ r ∈ l, Nat.Prime r) (hf : l.prod = n - 1)
    (ha : mpow n a k (n - 1) = 1 % n)
    (ht : l.all (fun r => mpow n a k ((n - 1) / r) != 1 % n) = true) :
    Nat.Prime n := by
  apply lucas_primality n a ((test_one n a k _).mpr ha)
  intro q hq hd he
  rw [← hf] at hd
  have h := List.all_eq_true.mp ht q (factor_mem hq l hp hd)
  exact (bne_iff_ne.mp h) ((test_one n a k _).mp he)

private theorem composite (n k : ℕ) (hn : 5 < n)
    (h : mpow n 5 k (n - 1) ≠ 1 % n) : ¬Nat.Prime n := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have hnz : ((5 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod n) n]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hn
  exact h ((test_one n 5 k _).mp (ZMod.pow_card_sub_one_eq_one hnz))

private theorem primeAux : Nat.Prime 77158673929 := by
  refine certify _ 11 37 [2,2,2,3,3,3,7,73,699053] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem mer31 : Nat.Prime (2 ^ 31 - 1) := by
  refine certify _ 7 31 [3,2,3,7,11,31,151,331] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem wag31 : Nat.Prime ((2 ^ 31 + 1) / 3) := by
  refine certify _ 5 31 [2,3,7,11,31,151,331] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem mer61 : Nat.Prime (2 ^ 61 - 1) := by
  refine certify _ 37 61 [3,2,3,5,5,7,11,13,31,41,61,151,331,1321] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem wag61 : Nat.Prime ((2 ^ 61 + 1) / 3) := by
  refine certify _ 3 61 [2,3,5,5,7,11,13,31,41,61,151,331,1321] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

private theorem mer127 : Nat.Prime (2 ^ 127 - 1) := by
  refine certify _ 43 127 [3,2,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, primeAux]
  norm_num

private theorem wag127 : Nat.Prime ((2 ^ 127 + 1) / 3) := by
  refine certify _ 3 127 [2,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929] ?_
    (by decide) (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, primeAux]
  norm_num

private theorem cases_p {p : ℕ} (h300 : p ≤ 300) (hp : p.Prime) (h5 : 5 ≤ p)
    (hf : OMA.S_wp_new_mersenne_conjecture.OfMersenneLikeForm p) :
    p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31 ∨ p = 61 ∨
    p = 67 ∨ p = 127 ∨ p = 257 := by
  obtain ⟨k, hk⟩ := hf
  have h : k < 9 := by
    by_contra! hn
    have h2 : 512 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h4 : 262144 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide : 0 < 4) hn
    omega
  have h9 : p ≠ 9 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 9) hp
  have h15 : p ≠ 15 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 15) hp
  have h33 : p ≠ 33 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 33) hp
  have h63 : p ≠ 63 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 63) hp
  have h65 : p ≠ 65 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 65) hp
  have h129 : p ≠ 129 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 129) hp
  have h255 : p ≠ 255 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 255) hp
  have h253 : p ≠ 253 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 253) hp
  have h259 : p ≠ 259 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 259) hp
  interval_cases k <;> norm_num at hk <;> omega

private theorem excludeWitness {p : ℕ} (h5 : 5 ≤ p) (ho : Odd p)
    (hw : ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p)
    (hm : Nat.Prime (2 ^ p - 1)) (hwag : Nat.Prime ((2 ^ p + 1) / 3)) : False := by
  obtain ⟨q, hq, hd, _, hcut, hord⟩ := hw
  let : Fact q.Prime := ⟨hq⟩
  have hq2 := hq.two_le
  have hqlo := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
  have hs : 3 * q ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right q (by omega)
  have hpow := pow_orderOf_eq_one (4 : ZMod q)
  rw [hord, show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num,
    ← pow_mul, Nat.mul_comm 2 p, pow_mul, sq_eq_one_iff] at hpow
  rcases hpow with h | h
  · have hdvd : q ∣ 2 ^ p - 1 := by
      rw [← CharP.cast_eq_zero_iff (ZMod q) q]
      simp [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), h]
    have := hm.eq_one_or_self_of_dvd q hdvd
    omega
  · have hdvd : q ∣ 2 ^ p + 1 := by
      rw [← CharP.cast_eq_zero_iff (ZMod q) q]
      simp [h]
    have h3 : 3 ∣ 2 ^ p + 1 := by
      simpa using ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
    rw [← Nat.div_mul_cancel h3] at hdvd
    rcases hq.dvd_mul.mp hdvd with hw' | h3'
    · have := hwag.eq_one_or_self_of_dvd q hw'
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3'
      omega

private theorem witnesses (p : ℕ) (hm : ¬Nat.Prime (2 ^ p - 1))
    (hw : ¬Nat.Prime ((2 ^ p + 1) / 3)) (h5 : 5 ≤ p)
    (h3 : ¬3 ∣ (2 ^ p + 1) / 3) (hd : 3 ∣ 2 ^ p + 1) :
    (∃ r : ℕ, r.Prime ∧ r ^ 2 ≤ 2 ^ p - 1 ∧ r ∣ 2 ^ p - 1) ∧
    (∃ s : ℕ, s.Prime ∧ s ≠ 3 ∧ s ^ 2 ≤ 2 ^ p - 1 ∧ s ∣ 2 ^ p + 1) := by
  have h : 32 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) h5
  have hs := Nat.minFac_dvd ((2 ^ p + 1) / 3)
  exact ⟨⟨(2 ^ p - 1).minFac, Nat.minFac_prime (by omega), Nat.minFac_sq_le_self (by omega) hm,
    Nat.minFac_dvd _⟩, ⟨((2 ^ p + 1) / 3).minFac, Nat.minFac_prime (by omega), by intro he; rw [he] at hs; exact h3 hs,
    (Nat.minFac_sq_le_self (by omega) hw).trans (by omega),
    hs.trans ⟨3, (Nat.div_mul_cancel hd).symm⟩⟩⟩

theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R2_H1_R1.H1 := by
  intro p h300 hp h5 hf hw
  have ho := hp.odd_of_ne_two (by omega)
  rcases cases_p h300 hp h5 hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excludeWitness h5 ho hw (by norm_num) (by norm_num)).elim
  · exact (excludeWitness h5 ho hw (by norm_num) (by norm_num)).elim
  · exact (excludeWitness h5 ho hw (by norm_num) (by norm_num)).elim
  · exact (excludeWitness h5 ho hw (by norm_num) (by norm_num)).elim
  · exact (excludeWitness h5 ho hw (by norm_num) (by norm_num)).elim
  · exact (excludeWitness h5 ho hw mer31 wag31).elim
  · exact (excludeWitness h5 ho hw mer61 wag61).elim
  · exact witnesses 67 (composite _ 67 (by decide +kernel) (by decide +kernel))
      (composite _ 67 (by decide +kernel) (by decide +kernel)) h5 (by decide +kernel) (by decide +kernel)
  · exact (excludeWitness h5 ho hw mer127 wag127).elim
  · exact witnesses 257 (composite _ 257 (by decide +kernel) (by decide +kernel))
      (composite _ 257 (by decide +kernel) (by decide +kernel)) h5 (by decide +kernel) (by decide +kernel)
