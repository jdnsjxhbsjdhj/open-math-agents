import OMAReductions.R_oeis_a353008_R1

-- Credit: @kumagi
/-!
# A353008 via two Möbius sums

For a cutoff 2^(6L), separate the small divisors d ≤ 2^L from the
remaining ones. The negative total Möbius-logarithm weight counts
prime powers with von Mangoldt weight. Removing squares makes the
contribution from all higher powers negligible on the 2^(3L) scale.
The two estimates below are sufficient, and may be stronger than
the underlying existence statement.

Source: https://oeis.org/A353008. The prescribed power of five is
motivated by the OEIS data and the earlier approaches to R1.H2.
-/

namespace OMA.R_oeis_a353008_R1_H2_R2
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction Topology

/-- Small-divisor main term, expressed via counts of multiples. -/
def H1 : Prop := ∀ n : ℕ, 32 < n → ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
    let S := (range (2^(6*L))).filter fun q : ℕ =>
      5 < q ∧ ¬IsSquare q ∧ IsSquare (5^(n-1)*q - 1)
    c * 2^(3*L) ≤
      -∑ d ∈ Icc (1:ℕ) (2^L), ((moebius d : ℝ) * Real.log d) * ((S.filter fun q => d ∣ q).card : ℝ)

/-- The signed contribution from large divisors has arbitrarily small
upper bounds relative to the square root of the cutoff along a subsequence. -/
def H2 : Prop := ∀ n : ℕ, 32 < n → ∀ ε : ℝ, 0 < ε → ∃ᶠ L : ℕ in atTop,
    let S := (range (2^(6*L))).filter fun q : ℕ =>
      5 < q ∧ ¬IsSquare q ∧ IsSquare (5^(n-1)*q - 1)
    (∑ q ∈ S, ∑ d ∈ q.divisors with 2^L < d, (moebius d : ℝ) * Real.log d) ≤ ε * 2^(3*L)

/-- Lifting x to x+(x²+1) gains a factor of five while preserving x ≡ 2. -/
theorem lift (e : ℕ) : ∃ x : ℕ, x ≡ 2 [MOD 5] ∧ 5^e ∣ x^2+1 := by
  induction e with
  | zero => exact ⟨2, Nat.ModEq.refl _, by simp⟩
  | succ e ih =>
    obtain ⟨x,hx,h⟩ := ih
    have a : x^2 + 1 ≡ 0 [MOD 5] :=
      ((hx.pow 2).add_right 1).trans (by decide)
    have b : 5 ∣ 1 + 2*x + (x^2+1) :=
      Nat.modEq_zero_iff_dvd.mp ((((hx.mul_left 2).add_left 1).add a).trans (by decide))
    refine ⟨x+(x^2+1), (hx.add a).trans (by decide), ?_⟩
    rw [pow_succ, show (x+(x^2+1))^2+1 = (x^2+1)*(1+2*x+(x^2+1)) by ring]
    exact Nat.mul_dvd_mul h b

/-- An unconditional progression inside the cofactor set. The congruence
modulo three forces every cofactor here to be a nonsquare. -/
theorem progression (e : ℕ) : ∃ r : ℕ, ∀ k : ℕ, r ≤ k → k ≡ r [MOD 3*5^e] →
    ∃ q : ℕ, 5 < q ∧ ¬IsSquare q ∧ k^2+1 = 5^e*q := by
  let M := 5^e
  have pos : 0 < M := by unfold M; positivity
  have cop : Nat.Coprime 3 M := (by decide : Nat.Coprime 3 5).pow_right e
  have nonzero : M % 3 ≠ 0 := fun h =>
    (Nat.prime_three.coprime_iff_not_dvd.mp cop) (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨b,hb⟩ : ∃ b : ℕ, b^2+1 ≡ M*2 [MOD 3] := by
    rcases (show M % 3 = 1 ∨ M % 3 = 2 by omega) with a | a
    · exact ⟨1, ((show M ≡ 1 [MOD 3] from a).mul_right 2).symm⟩
    · exact ⟨0, (by decide : 0^2+1 ≡ 2*2 [MOD 3]).trans
        ((show M ≡ 2 [MOD 3] from a).mul_right 2).symm⟩
  obtain ⟨x,_,hx⟩ := lift e
  obtain ⟨y,hy,hx'⟩ := Nat.chineseRemainder cop b x
  refine ⟨y + 3*M*2, ?_⟩
  intro k hk hkr
  have hy' : k ≡ y [MOD 3*M] := hkr.trans
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3*M) 2)).add_left y)
  have kx := (hy'.of_dvd (dvd_mul_left M 3)).trans hx'
  have kb := (hy'.of_dvd (dvd_mul_right 3 M)).trans hy
  obtain ⟨q,hq⟩ := (((kx.pow 2).add_right 1).dvd_iff (dvd_refl M)).mpr hx
  refine ⟨q, ?_, ?_, hq⟩
  · by_contra! h
    have bound := Nat.mul_le_mul_left M h
    nlinarith [show 6*M ≤ k by omega, Nat.le_self_pow (by decide : 2 ≠ 0) k]
  · have modq : q ≡ 2 [MOD 3] := Nat.ModEq.cancel_left_of_coprime cop
      (by rw [← hq]; exact ((kb.pow 2).add_right 1).trans hb)
    rintro ⟨w,rfl⟩
    change w*w % 3 = 2 at modq
    rw [Nat.mul_mod] at modq
    rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with h | h | h <;> rw [h] at modq <;> contradiction

/-- Every full period eventually supplies a distinct admissible cofactor.
This supplies a lower bound for the size of the set in the estimates. -/
theorem many_candidates (e : ℕ) : ∃ r : ℕ, ∀ L T : ℕ, r + 3*5^e*T < 2^(3*L) →
    T ≤ ((range (2^(6*L))).filter fun q : ℕ =>
      5 < q ∧ ¬IsSquare q ∧ IsSquare (5^e*q - 1)).card := by
  obtain ⟨r,hr⟩ := progression e
  let k (i : ℕ) := r + 3*5^e*i
  have all (i : ℕ) := hr (k i) (Nat.le_add_right _ _)
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3*5^e) i)).add_left r)
  choose q hq using all
  have ki : StrictMono k := fun i j hij =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (by positivity)) _
  refine ⟨r, ?_⟩
  intro L T hT
  rw [← card_range T]
  apply card_le_card_of_injOn q
  · intro i hi
    obtain ⟨big,ns,eq⟩ := hq i
    refine mem_filter.mpr ⟨mem_range.mpr ?_, big, ns, ⟨k i, ?_⟩⟩
    · have hk : k i + 1 < 2^(3*L) := lt_of_le_of_lt (ki (mem_range.mp hi)) hT
      have b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hk
      rw [← pow_mul, show 3*L*2 = 6*L by omega] at b
      have le : q i ≤ (k i)^2+1 :=
        (Nat.le_mul_of_pos_left (q i) (by positivity : 0 < 5^e)).trans_eq eq.symm
      nlinarith
    · rw [← eq, Nat.add_sub_cancel, sq]
  · intro i _ j _ h
    apply ki.injective
    have a := (hq i).2.2
    rw [h, ← (hq j).2.2] at a
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) (Nat.add_right_cancel a)

/-- A nonsquare composite prime power lies in a short rectangle of bases
and exponents. This estimate works for any subset of the dyadic interval. -/
theorem count_pp {S : Finset ℕ} {L : ℕ}
    (bound : ∀ q ∈ S, q < 2^(6*L)) (nonsq : ∀ q ∈ S, ¬IsSquare q)
    (noPrime : ∀ q ∈ S, ¬q.Prime) :
    (S.filter IsPrimePow).card ≤ 2^(2*L) * (6*L) := by
  let A := range (2^(2*L)) ×ˢ range (6*L)
  have sub : S.filter IsPrimePow ⊆ A.image (fun a => a.1 ^ a.2) := by
    intro q h
    obtain ⟨hq, pp⟩ := mem_filter.mp h
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff q).mp pp
    have k1 : k ≠ 1 := by
      intro e
      exact noPrime _ hq (by simpa [e] using hp)
    have k2 : k ≠ 2 := by
      intro e
      exact nonsq _ hq ⟨p, by rw [e, sq]⟩
    have l := bound _ hq
    have a : p < 2^(2*L) := by
      apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
      rw [← pow_mul, show 2*L*3 = 6*L by omega]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega)) l
    have b : k < 6*L := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.pow_le_pow_left hp.two_le k) l)
    exact mem_image.mpr ⟨(p,k), mem_product.mpr ⟨mem_range.mpr a, mem_range.mpr b⟩, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [A]))

theorem mass_bound {S : Finset ℕ} {L : ℕ}
    (bound : ∀ q ∈ S, q < 2^(6*L)) (nonsq : ∀ q ∈ S, ¬IsSquare q)
    (noPrime : ∀ q ∈ S, ¬q.Prime) :
    (∑ q ∈ S, Λ q) ≤ 36 * (L : ℝ)^2 * 2^(2*L) := by
  have c := count_pp bound nonsq noPrime
  calc
    _ = ∑ q ∈ S.filter IsPrimePow, Λ q := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro q hq h
      exact vonMangoldt_eq_zero_iff.mpr fun hp => h (mem_filter.mpr ⟨hq,hp⟩)
    _ ≤ ∑ _q ∈ S.filter IsPrimePow, (6*(L:ℝ)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h, pp⟩ := mem_filter.mp hq
      have pos : (0:ℝ) < q := by exact_mod_cast pp.pos
      apply vonMangoldt_le_log.trans
      have le : (q:ℝ) ≤ 2^(6*L) := by exact_mod_cast (bound q h).le
      apply (Real.log_le_log pos le).trans
      rw [Real.log_pow]
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    _ ≤ ((2:ℝ)^(2*L) * (6*L)) * (6*L) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
    _ = _ := by ring

theorem error_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ L : ℕ in atTop,
    36 * (L:ℝ)^2 * 2^(2*L) < ε * 2^(3*L) := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [lim.eventually_lt_const (show 0 < ε / 36 by positivity)] with L hl
  change (L:ℝ)^2 * (1/2)^L < ε / 36 at hl
  rw [one_div, inv_pow, ← div_eq_mul_inv] at hl
  have h := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp hl
  rw [show 3*L = L + 2*L by omega, pow_add, ← mul_assoc ε]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  linarith

theorem small_sum (S : Finset ℕ) (pos : ∀ q ∈ S, q ≠ 0) (B : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 B, w d * ((S.filter fun q => d ∣ q).card : ℝ)) =
      ∑ q ∈ S, ∑ d ∈ q.divisors with d ≤ B, w d := by
  have each (d : ℕ) : w d * ((S.filter fun q => d ∣ q).card : ℝ) =
      ∑ q ∈ S, if d ∣ q then w d else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter]
  have eq : (Icc 1 B).filter (fun d => d ∣ q) = q.divisors.filter (fun d => d ≤ B) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, pos q hq, ne_eq, not_false_eq_true,
      and_true]
    have aux : d ∣ q → 1 ≤ d := fun h => Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero (pos q hq))
    tauto
  rw [eq]

theorem decompose (S : Finset ℕ) (pos : ∀ q ∈ S, q ≠ 0) (B : ℕ) :
    (∑ q ∈ S, Λ q) =
      -(∑ d ∈ Icc (1:ℕ) B, ((moebius d : ℝ) * Real.log d) * ((S.filter fun q => d ∣ q).card : ℝ))
      - ∑ q ∈ S, ∑ d ∈ q.divisors with B < d, (moebius d : ℝ) * Real.log d := by
  rw [small_sum S pos B (fun d => (moebius d : ℝ) * Real.log d), ← sum_neg_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  have e := sum_filter_add_sum_filter_not q.divisors (fun d => d ≤ B)
    (fun d => (moebius d : ℝ) * Real.log d)
  simp only [not_le] at e
  have t := sum_moebius_mul_log_eq (n := q)
  simp only [log_apply] at t
  linarith

theorem witness {n q : ℕ} (hn : 32 < n) (hq : q.Prime) (big : 5 < q)
    (hs : IsSquare (5^(n-1)*q - 1)) : ∃ k : ℕ, OMA.S_oeis_a353008.IsWitness n k := by
  obtain ⟨k, hk⟩ := hs
  have hq' : 5 < 5^(n-1)*q := big.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have eq : k^2 + 1 = 5^(n-1)*q := by rw [sq, ← hk]; omega
  have cop : q.Coprime 5 := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) big)
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    rw [show k = 0 by omega] at eq
    norm_num at eq
    omega
  · rw [eq, (cop.symm.pow_left _).card_divisors_mul,
      Nat.divisors_prime_pow Nat.prime_five, hq.divisors]
    simp [Ne.symm hq.ne_one]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a353008_R1.H2 := by
  intro small large n hn
  obtain ⟨c,hc,low⟩ := small n hn
  have hc' : 0 < c/2 := by positivity
  obtain ⟨L,hi,lo,err⟩ :=
    ((large n hn (c/2) hc').and_eventually (low.and (error_small hc'))).exists
  let S := (range (2^(6*L))).filter fun q : ℕ =>
    5 < q ∧ ¬IsSquare q ∧ IsSquare (5^(n-1)*q - 1)
  have pos : ∀ q ∈ S, q ≠ 0 := fun q h => by
    have := (mem_filter.mp h).2.1
    omega
  have mass : c/2 * 2^(3*L) ≤ ∑ q ∈ S, Λ q := by
    rw [decompose S pos (2^L)]
    dsimp only at lo hi
    unfold S
    linarith only [lo,hi]
  by_contra none
  have np (q : ℕ) (h : q ∈ S) : ¬q.Prime := by
    obtain ⟨_,big,_,hs⟩ := mem_filter.mp h
    exact fun prime => none (witness hn prime big hs)
  have bd : ∀ q ∈ S, q < 2^(6*L) := fun q h => mem_range.mp (mem_filter.mp h).1
  have ns : ∀ q ∈ S, ¬IsSquare q := fun q h => (mem_filter.mp h).2.2.1
  exact (not_lt_of_ge (mass.trans (mass_bound bd ns np))) err


end OMA.R_oeis_a353008_R1_H2_R2
