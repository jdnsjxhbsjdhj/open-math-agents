import OMAReductions.R_Erdos396_erdos_396_R11_H2_R4

/-!
Split at p^D = T. For the finitely many large-prime bands, test the
cofactor q of n-i modulo powers of p. For smaller primes, count exceptions
on the whole progression, independently of the large-prime restrictions.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R4_H2_R1

open Finset

/-- Uniform positive density for any fixed truncation. Only prime factors
above T^(1/D) are constrained. A high cofactor residue also forces
p^(a+1) ≤ 2n, so this includes a simultaneous smoothness condition. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C B₀ : ℕ, 0 < C ∧ ∀ B : ℕ, B₀ ≤ B → ∀ D N : ℕ,
    ∃ T : ℕ, N ≤ T ∧ ∃ S : Finset ℕ, S ⊆ range T ∧ T ≤ C * S.card ∧
      ∀ t ∈ S, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → B < p → T < p ^ D →
        B.factorial ^ ((k + 1) ^ 2) * (t + 1) = p * q + i + 1 →
        ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ 2 * (q % p ^ a)

/-- Small-prime tail estimate for a single shift on a general progression.
At depth d with p^d ≤ T, complete periods modulo p^d allow only
((p+1)/2)^(d-1) low-digit patterns after fixing the first digit.
Grouping by maximal depth gives a geometric tail using prime harmonic sums. -/
def H2 : Prop :=
  ∀ M B L : ℕ, 3 ≤ B → 0 < M → 0 < L →
    (∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M) →
    ∃ D N : ℕ, ∀ T : ℕ, N ≤ T → ∀ i : ℕ, i < B →
      ∃ E : Finset ℕ, L * E.card ≤ T ∧
        ∀ t < T, ∀ p q : ℕ, p.Prime → B < p → p ^ D ≤ T →
          M * (t + 1) = p * q + i + 1 →
          (∀ a : ℕ, 1 ≤ a → p ^ (a + 1) ≤ T → 2 * (q % p ^ a) < p ^ a) →
          t ∈ E

lemma carry {p q i a : ℕ} (hi : 2 * i < p) (ha : p ^ a ≤ 2 * (q % p ^ a)) :
    p ^ (a + 1) ≤ 2 * (p * q + i) ∧ Odd (2 * (p * q + i) / p ^ (a + 1)) := by
  have hp : 0 < p := by omega
  have hr := Nat.mod_lt q (pow_pos hp a)
  have eq := Nat.mod_add_div q (p ^ a)
  have lo : (2 * (q / p ^ a) + 1) * p ^ (a + 1) ≤ 2 * (p * q + i) := by
    rw [pow_succ]
    nlinarith [congrArg (fun x : ℕ => 2 * p * x) eq, Nat.mul_le_mul_left p ha]
  have up : 2 * (p * q + i) < (2 * (q / p ^ a) + 1 + 1) * p ^ (a + 1) := by
    rw [pow_succ]
    nlinarith [congrArg (fun x : ℕ => 2 * p * x) eq, Nat.mul_le_mul_left p
      (show q % p ^ a + 1 ≤ p ^ a from hr)]
  exact ⟨(Nat.le_mul_of_pos_left _ (by omega)).trans lo,
    q / p ^ a, Nat.div_eq_of_lt_le lo up⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R4.H2 := by
  intro dense tail k
  obtain ⟨C, b, hc, hd⟩ := dense k
  let L := 8 * C * (k + 1)
  let B := b + L + 2 * k + 3
  have hl : 0 < L := by unfold L; positivity
  have hb : 3 ≤ B := by unfold B; omega
  have hk : k + 1 ≤ B := by unfold B; omega
  let M := B.factorial ^ ((k + 1) ^ 2)
  have hm : 0 < M := by unfold M; positivity
  have cop : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M := by
    intro p hp hbp h
    exact hbp.not_ge ((hp.dvd_factorial).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨D, N, ht⟩ := tail M B L hb hm hl cop
  obtain ⟨T, hn, S, hs, hsize, good⟩ := hd B (by unfold B; omega) D (N + L ^ 2 * M + L)
  have hlarge : L ^ 2 * M ≤ T := by omega
  have htpos : 0 < T := by omega
  have he : ∀ i : ℕ, ∃ E : Finset ℕ, L * E.card ≤ T ∧
      (i < B → ∀ t < T, ∀ p q : ℕ, p.Prime → B < p → p ^ D ≤ T →
        M * (t + 1) = p * q + i + 1 →
        (∀ a : ℕ, 1 ≤ a → p ^ (a + 1) ≤ T → 2 * (q % p ^ a) < p ^ a) → t ∈ E) := by
    intro i
    by_cases hi : i < B
    · obtain ⟨E, hE, h⟩ := ht T (by omega) i hi
      exact ⟨E, hE, fun _ => h⟩
    · exact ⟨∅, by simp, fun h => (hi h).elim⟩
  choose E hE bad using he
  let U := (range (k + 1)).biUnion E
  have hu : L * U.card ≤ (k + 1) * T := by
    calc
      _ ≤ L * ∑ i ∈ range (k + 1), (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), T := by rw [mul_sum]; exact sum_le_sum fun i _ => hE i
      _ = _ := by simp
  refine ⟨B, hb, hk, T, S \ U, sdiff_subset.trans hs, ?_, ?_⟩
  · have hroot : L * Nat.sqrt (M * T) ≤ T := by
      by_contra! h
      have sq : (L * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
        rw [mul_pow]
        calc
          _ ≤ L ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
          _ = L ^ 2 * M * T := by ring
          _ ≤ _ := by rw [pow_two T]; exact Nat.mul_le_mul_right _ hlarge
      nlinarith
    have hdiv : L * (T / B) ≤ T :=
      (Nat.mul_le_mul_right _ (show L ≤ B by unfold B; omega)).trans (Nat.mul_div_le T B)
    have hcard : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
    by_contra! h
    have hbound : L * S.card ≤ (k + 1) * (3 * T) + (k + 1) * T := by
      calc
        _ ≤ L * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) + U.card) :=
          Nat.mul_le_mul_left _ (hcard.trans (Nat.add_le_add_right h _))
        _ = (k + 1) * (L * (T / B) + L * Nat.sqrt (M * T) + L) + L * U.card := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hu
    unfold L at hbound
    nlinarith [Nat.mul_le_mul_left (k + 1) hsize]
  · intro t htS p hp hbp n i hi hpn
    obtain ⟨hst, hout⟩ := mem_sdiff.mp htS
    obtain ⟨q, hq⟩ := hpn
    have hkn : k + 1 < n := (OMA.R_Erdos396_erdos_396_R11_H2_R4.prog_gt_and_dvd hb hk t).2.1
    have en : n = p * q + i := by omega
    have em : M * (t + 1) = p * q + i + 1 := by change M * (t + 1) - 1 = _ at en; omega
    have ex : ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ 2 * (q % p ^ a) := by
      by_cases h : T < p ^ D
      · exact good t hst i hi p q hp hbp h em
      by_contra! fail
      exact hout (mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi),
        bad i (by omega) t (mem_range.mp (hs hst)) p q hp hbp (by omega) em
          (fun a ha _ => fail a ha)⟩)
    obtain ⟨a, _, ha⟩ := ex
    rw [en]
    exact ⟨a + 1, by omega, carry (by unfold B at hbp; omega) ha⟩

end OMA.R_Erdos396_erdos_396_R11_H2_R4_H2_R1
