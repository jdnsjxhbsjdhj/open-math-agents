import OMAReductions.R_oeis_a109912_R1

/-!
Non-termination of A109912. Once 16 is reached, the preceding term supplies
two digits of different two-adic valuations, both absent from the current
term. Scale out the smaller power of two, lift a decimal suffix one digit
at a time, then repeat the suffix to absorb the odd factor.
-/

open OMA.S_oeis_a109912

private lemma allDigitsDiv {q x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, q ∣ d) : q ∣ x := by
  have aux : ∀ l : List ℕ, (∀ d ∈ l, q ∣ d) → q ∣ Nat.ofDigits 10 l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro ha
      rw [Nat.ofDigits_cons]
      exact dvd_add (ha a (by simp)) (dvd_mul_of_dvd_right (ih (fun z hz => ha z (by simp [hz]))) _)
  simpa only [Nat.ofDigits_digits] using aux _ h

-- For a multiple of 16 not ending in 0, some digit of its prefix has
-- strictly lower two-adic valuation than its final digit.
private lemma pairDigits (x : ℕ) (h₁ : 16 ∣ x) (h₂ : ¬ 5 ∣ x) :
    ∃ s e o : ℕ, 0 < s*e ∧ s*e < 10 ∧ e % 2 = 0 ∧
      0 < s*o ∧ s*o < 10 ∧ o % 2 = 1 ∧ s*e ∈ Nat.digits 10 x ∧ s*o ∈ Nat.digits 10 x := by
  have hx : 0 < x := by omega
  let a := x % 10
  let q := if a = 8 then 8 else if a = 4 then 4 else 2
  have hq : ¬ q ∣ x / 10 := by
    dsimp [q, a]
    split_ifs <;> omega
  obtain ⟨z, hz, hd⟩ : ∃ z ∈ Nat.digits 10 (x / 10), ¬ q ∣ z := by
    by_contra! h
    exact hq (allDigitsDiv h)
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hz
  have ha : a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 := by dsimp [a]; omega
  have hpair : ∃ s e o : ℕ, s*e = a ∧ s*o = z ∧ e % 2 = 0 ∧ o % 2 = 1 := by
    by_cases h : z % 2 = 1
    · exact ⟨1, a, z, by omega, by omega, by omega, h⟩
    dsimp [q] at hd
    split_ifs at hd
    · by_cases h' : z % 4 = 0
      · exact ⟨4, 2, z/4, by omega, by omega, by decide, by omega⟩
      · exact ⟨2, 4, z/2, by omega, by omega, by decide, by omega⟩
    · exact ⟨2, 2, z/2, by omega, by omega, by decide, by omega⟩
    · omega
  obtain ⟨s, e, o, he, ho, he₂, ho₂⟩ := hpair
  have hz₀ : z ≠ 0 := fun h => hd (h.symm ▸ dvd_zero q)
  refine ⟨s, e, o, by omega, by omega, he₂, by omega, by omega, ho₂, ?_, ?_⟩
  · rw [he, Nat.digits_def' (by decide) hx]
    exact List.mem_cons.mpr (Or.inl rfl)
  · rw [ho, Nat.digits_def' (by decide) hx]
    exact List.mem_cons.mpr (Or.inr hz)

-- Choose the next digit so that the quotient by the current power of two
-- becomes even. The already fixed final digit remains unchanged.
private lemma liftDigit (q j e o : ℕ) (he : e % 2 = 0) (ho : o % 2 = 1) :
    ∃ d : ℕ, (d = e ∨ d = o) ∧ 2 ∣ q + 5^j * d := by
  have aux : 5^j % 2 = 1 := by
    rw [Nat.pow_mod, show 5 % 2 = 1 by decide, one_pow]
    decide
  by_cases h : q % 2 = 0
  · refine ⟨e, Or.inl rfl, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h, aux, he]
  · refine ⟨o, Or.inr rfl, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, aux, ho]
    omega

private lemma blockLift (s e o : ℕ) (he : 0 < s*e) (he' : s*e < 10) (he₂ : e % 2 = 0)
    (ho₀ : 0 < s*o) (ho : s*o < 10) (ho₂ : o % 2 = 1) (k : ℕ) :
    ∃ b : ℕ, 2^(k+1) ∣ b ∧ ∀ t : ℕ,
      ¬ 5 ∣ s*b + 10^(k+1)*t ∧
      ∀ z ∈ Nat.digits 10 (s*b + 10^(k+1)*t), z = s*e ∨ z = s*o ∨ z ∈ Nat.digits 10 t := by
  induction k with
  | zero =>
    refine ⟨e, by simpa using Nat.dvd_of_mod_eq_zero he₂, ?_⟩
    intro t
    simp only [zero_add, pow_one]
    have hse : 2 ∣ s*e := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he₂) _
    refine ⟨by omega, ?_⟩
    rw [Nat.digits_add 10 (by decide) (s*e) t he' (.inl he.ne')]
    simp only [List.mem_cons]
    tauto
  | succ k ih =>
    obtain ⟨b, ⟨q, hq⟩, hb⟩ := ih
    obtain ⟨d, hd, hdiv⟩ := liftDigit q (k+1) e o he₂ ho₂
    have hd₀ : s*d ≠ 0 := by rcases hd with rfl | rfl <;> omega
    have hd₁ : s*d < 10 := by rcases hd with rfl | rfl <;> omega
    refine ⟨b + 10^(k+1)*d, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hdiv
      refine ⟨c, ?_⟩
      calc
        _ = 2^(k+1) * (q + 5^(k+1)*d) := by
          rw [hq, show 10 = 2 * 5 by decide, mul_pow]
          ring
        _ = _ := by rw [hc]; ring
    · intro t
      rw [show s*(b + 10^(k+1)*d) + 10^(k+1+1)*t = s*b + 10^(k+1)*(s*d+10*t) by ring]
      obtain ⟨hn, hm⟩ := hb (s*d+10*t)
      refine ⟨hn, ?_⟩
      rw [Nat.digits_add 10 (by decide) (s*d) t hd₁ (.inl hd₀)] at hm
      intro z hz
      rcases hm z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · rcases hd with rfl | rfl <;> simp
        · exact Or.inr (Or.inr h)

-- A collision of partial sums modulo m yields a nonempty zero sum:
-- subtract the common prefix and cancel a power of the invertible radix.
private lemma vanishGeom (B m : ℕ) (hm : 0 < m) (hc : Nat.Coprime m B) :
    ∃ l : ℕ, 0 < l ∧ m ∣ ∑ j ∈ Finset.range l, B^j := by
  let s (i : ℕ) := ∑ j ∈ Finset.range i, B^j
  let f (i : ℕ) : Fin m := ⟨s i % m, Nat.mod_lt _ hm⟩
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux : ∀ a b : ℕ, a < b → f a = f b →
      ∃ l : ℕ, 0 < l ∧ m ∣ ∑ j ∈ Finset.range l, B^j := by
    intro a b hab he
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    refine ⟨l, by omega, ?_⟩
    have ht : s a ≡ s (a+l) [MOD m] := congrArg Fin.val he
    have heq : s (a+l) = s a + B^a * s l := by
      simp only [s, Finset.sum_range_add, pow_add, Finset.mul_sum]
    rw [heq] at ht
    have hz : B^a * s l ≡ 0 [MOD m] :=
      Nat.ModEq.add_left_cancel' (s a) (by simpa only [add_zero] using ht.symm)
    exact (hc.pow_right a).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp hz)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt h
  · exact aux j i hgt h.symm

private lemma repeatBlock (b B e o : ℕ)
    (hb : ∀ t : ℕ, ¬ 5 ∣ b+B*t ∧
      ∀ z ∈ Nat.digits 10 (b+B*t), z = e ∨ z = o ∨ z ∈ Nat.digits 10 t)
    (l : ℕ) :
    (0 < l → ¬ 5 ∣ b * ∑ j ∈ Finset.range l, B^j) ∧
    ∀ z ∈ Nat.digits 10 (b * ∑ j ∈ Finset.range l, B^j), z = e ∨ z = o := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [geom_sum_succ, show b * (B * (∑ j ∈ Finset.range l, B^j) + 1) =
        b + B * (b * ∑ j ∈ Finset.range l, B^j) by ring]
    obtain ⟨hn, hd⟩ := hb (b * ∑ j ∈ Finset.range l, B^j)
    refine ⟨fun _ => hn, ?_⟩
    intro z hz
    rcases hd z hz with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ih.2 z h


-- Use only digits of x to build the next multiple of y. The suffix
-- handles every factor of two, and repetition handles the odd part.
private lemma continuePair {x y : ℕ} (hx : 16 ∣ x) (hx₅ : ¬ 5 ∣ x)
    (hv : Valid x y) : ∃ m, Valid y m := by
  obtain ⟨s,e,o,he,he',he₂,ho₀,ho,ho₂,memE,memO⟩ := pairDigits x hx hx₅
  have hy := hv.2.1
  obtain ⟨k, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show y ≠ 0 by
    intro h; exact hy (h.symm ▸ dvd_zero 5))
  have hm₀ : 0 < m := by by_contra! h; apply hy; rw [hfac, Nat.eq_zero_of_le_zero h]; simp
  have hm₅ : ¬ 5 ∣ m := fun h => hy (hfac.symm ▸ dvd_mul_of_dvd_right h _)
  have hcop : Nat.Coprime m 10 := by
    rw [show 10 = 2*5 by decide, Nat.coprime_mul_iff_right]
    exact ⟨hm.coprime_two_right, ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hm₅).symm⟩
  obtain ⟨b, hd, hb⟩ := blockLift s e o he he' he₂ ho₀ ho ho₂ k
  obtain ⟨l, hl, hd'⟩ := vanishGeom (10^(k+1)) m hm₀ (hcop.pow_right _)
  obtain ⟨h₅, hz⟩ := repeatBlock (s*b) (10^(k+1)) (s*e) (s*o) hb l
  refine ⟨s*b * ∑ j ∈ Finset.range l, (10^(k+1))^j, ?_, h₅ hl, ?_⟩
  · rw [hfac]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ k)) hd) _) hd'
  · apply Finset.disjoint_left.mpr
    intro z hyz hz'
    apply Finset.disjoint_left.mp hv.2.2 _ hyz
    apply List.mem_toFinset.mpr
    rcases hz z (List.mem_toFinset.mp hz') with rfl | rfl
    · exact memE
    · exact memO

open scoped Classical

private lemma validNext {x : ℕ} (h : ∃ y, Valid x y) :
    Valid x (OMA.S_oeis_a109912.next x) := by
  rw [OMA.S_oeis_a109912.next, dif_pos h]
  exact Nat.find_spec h

-- Whenever doubling is admissible, it is the least admissible multiple.
private lemma firstDouble (x : ℕ) (hx : 0 < x) (h : Valid x (2*x)) :
    OMA.S_oeis_a109912.next x = 2*x := by
  have hex : ∃ y, Valid x y := ⟨_, h⟩
  rw [OMA.S_oeis_a109912.next, dif_pos hex]
  have hv := Nat.find_spec hex
  apply le_antisymm (Nat.find_min' hex h)
  obtain ⟨k, hk⟩ := hv.1
  have hk₂ : 2 ≤ k := by
    by_contra! hlt
    interval_cases k
    · apply hv.2.1
      rw [hk, mul_zero]
      exact dvd_zero _
    · have hmem : x%10 ∈ (Nat.digits 10 x).toFinset := by
        rw [Nat.digits_def' (by decide) hx]
        simp
      apply Finset.disjoint_left.mp hv.2.2 hmem
      rwa [hk, mul_one]
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ hk₂

private lemma starts : a 1 = 2 ∧ a 2 = 4 ∧ a 3 = 8 ∧ a 4 = 16 := by
  have h₁ : a 1 = 2 := by
    rw [a, a]
    exact firstDouble 1 (by decide) (by unfold Valid; decide +kernel)
  have h₂ : a 2 = 4 := by
    rw [a, h₁]
    exact firstDouble 2 (by decide) (by unfold Valid; decide +kernel)
  have h₃ : a 3 = 8 := by
    rw [a, h₂]
    exact firstDouble 4 (by decide) (by unfold Valid; decide +kernel)
  have h₄ : a 4 = 16 := by
    rw [a, h₃]
    exact firstDouble 8 (by decide) (by unfold Valid; decide +kernel)
  exact ⟨h₁, h₂, h₃, h₄⟩

private lemma invariant (i : ℕ) :
    16 ∣ a (4+i) ∧ ¬ 5 ∣ a (4+i) ∧ Valid (a (4+i)) (a (4+i+1)) := by
  induction i with
  | zero =>
    rw [Nat.add_zero]
    change 16 ∣ a 4 ∧ ¬ 5 ∣ a 4 ∧ Valid (a 4) (OMA.S_oeis_a109912.next (a 4))
    rw [starts.2.2.2]
    exact ⟨dvd_refl _, by decide, validNext ⟨32, by unfold Valid; decide +kernel⟩⟩
  | succ i ih =>
    obtain ⟨hx, h₅, hv⟩ := ih
    rw [← Nat.add_assoc 4 i 1]
    refine ⟨dvd_trans hx hv.1, hv.2.1, ?_⟩
    exact validNext (continuePair hx h₅ hv)

theorem OMA.solution : OMA.R_oeis_a109912_R1.H1 := by
  intro n
  by_cases h : 4 ≤ n
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    intro hz
    exact (invariant i).2.1 (hz.symm ▸ dvd_zero 5)
  · interval_cases n
    · simp [a]
    · simp [starts.1]
    · simp [starts.2.1]
    · simp [starts.2.2.1]
