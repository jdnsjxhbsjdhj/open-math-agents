import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1

namespace OMA.R_Erdos396_erdos_396_R10_H2_R1_H2_R1

open Finset

/-- Positive upper density of intervals whose large prime divisors each
admit one upper-half residue at a power of exponent at least two.
No multiplicities or small-prime constraints enter this sieve problem. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ S : Finset ℕ, S ⊆ range N ∧ 2 * N < D * S.card ∧
      ∀ n ∈ S, k < n ∧ ∀ p : ℕ, p.Prime → 2 * k < p →
        ∀ j : ℕ, j ≤ k → p ∣ n - j → ∃ i : ℕ, 2 ≤ i ∧ p ^ i ≤ 2 * (n % p ^ i)

/-- Finite-base digit estimate. Choose a long suffix to make small
residues rare. For fixed suffix length, bounded carry counts have density
zero by counting digit strings with few digits strictly above half. -/
def H2 : Prop :=
  ∀ k B D : ℕ, 0 < D → ∃ t L : ℕ, ∀ N : ℕ, L ≤ N →
    ∃ E : Finset ℕ, D * E.card ≤ N ∧ ∀ n ∈ range N, n ∉ E →
      B ^ 2 ≤ n ∧ ∀ p : ℕ, p.Prime → p ≤ B →
        k < n % p ^ t ∧ (k + 1).factorial.factorization p + t ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card

/-- Square-divisor tail estimate, obtainable by summing the counts of
positive multiples of m² up to N over m greater than B and all shifts. -/
def H3 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ B : ℕ, 2 * k ≤ B ∧ ∀ N : ℕ,
    ∃ F : Finset ℕ, D * F.card ≤ N ∧ ∀ n ∈ range N, k < n → n ∉ F →
      ∀ p : ℕ, B < p → ∀ j : ℕ, j ≤ k → ¬ p ^ 2 ∣ n - j

lemma residue_le {n p i t : ℕ} (h : t ≤ i) : n % p ^ t ≤ n % p ^ i := by
  calc
    _ = n % p ^ i % p ^ t := (Nat.mod_mod_of_dvd n (pow_dvd_pow p h)).symm
    _ ≤ _ := Nat.mod_le _ _

lemma count_bound {n p k t : ℕ} (h : k < n % p ^ t) :
    ((Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i ≤ k)).card ≤ t := by
  apply le_trans (b := (range t).card) _ (card_range t).le
  apply card_le_card
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun he =>
    (not_lt_of_ge (mem_filter.mp hi).2) (h.trans_le (residue_le he)))

lemma shift_dvd (n q : ℕ) : q ∣ n - n % q := by
  exact ⟨n / q, by have := Nat.mod_add_div n q; omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R10_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨D, hd, dense⟩ := h1 k hk
  obtain ⟨B, hb, tail⟩ := h3 k D hd
  obtain ⟨t, L, digits⟩ := h2 k B D hd
  obtain ⟨N, hn, S, hs, hsize, good⟩ := dense L
  obtain ⟨E, he, de⟩ := digits N hn
  obtain ⟨F, hf, df⟩ := tail N
  have hsub : ¬ S ⊆ E ∪ F := by
    intro h
    have hle := Nat.mul_le_mul_left D ((card_le_card h).trans (card_union_le E F))
    rw [Nat.mul_add] at hle
    omega
  obtain ⟨n, hns, hnout⟩ := not_subset.mp hsub
  obtain ⟨hkn, hit⟩ := good n hns
  rw [mem_union, not_or] at hnout
  obtain ⟨hbig, small⟩ := de n (hs hns) hnout.1
  have large := df n (hs hns) hkn hnout.2
  refine ⟨n, hkn, ?_, ?_, ?_⟩
  · intro p hp _ hpk
    obtain ⟨hr, hc⟩ := small p hp (by omega)
    apply le_trans _ hc
    apply Nat.add_le_add_left
    apply le_trans _ (count_bound hr)
    apply card_le_card
    intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, Nat.le_of_lt_succ (hm.trans_le (Nat.mod_le _ _))⟩
  · intro p hp _ _
    change _ ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card
    by_cases hpb : p ≤ B
    · obtain ⟨hr, hc⟩ := small p hp hpb
      exact (count_bound hr).trans ((Nat.le_add_left _ _).trans hc)
    have hr : k < n % p ^ 2 := lt_of_not_ge fun h =>
      large p (by omega) _ h (shift_dvd _ _)
    by_cases hrem : k < n % p ^ 1
    · have hempty : (Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i ≤ k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi, hm⟩ := mem_filter.mp hi
        exact (not_lt_of_ge hm) (hrem.trans_le (residue_le (mem_Ico.mp hi).1))
      rw [hempty, card_empty]
      exact Nat.zero_le _
    rw [pow_one] at hrem
    obtain ⟨i, hi, hc⟩ := hit p hp (by omega) _ (le_of_not_gt hrem) (shift_dvd _ _)
    have hlog := Nat.le_log_of_pow_le hp.one_lt
      (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    have hpos : 0 < ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩⟩
    apply le_trans _ hpos
    apply card_le_one.mpr
    intro a ha b hb'
    have one : ∀ x : ℕ, x ∈ Ico 1 (Nat.log p n + 1) → n % p ^ x ≤ k → x = 1 := by
      intro x hx hm
      have := (mem_Ico.mp hx).1
      have : ¬ 2 ≤ x := fun h => (not_lt_of_ge hm) (hr.trans_le (residue_le h))
      omega
    rw [one a (mem_filter.mp ha).1 (mem_filter.mp ha).2,
        one b (mem_filter.mp hb').1 (mem_filter.mp hb').2]
  · intro p hp hsq j hj hdv
    by_cases hpb : p ≤ B
    · have := Nat.pow_le_pow_left hpb 2
      omega
    obtain ⟨i, hi, hc⟩ := hit p hp (by omega) j hj hdv
    exact (not_le_of_gt hsq) ((Nat.pow_le_pow_right hp.pos hi).trans
      (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))))

end OMA.R_Erdos396_erdos_396_R10_H2_R1_H2_R1
