import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1

/-! A counting reduction for consecutive primes using a fixed primorial gap. -/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1

open Finset

/-- Local admissibility of the primorial pattern. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
    ∀ q : ℕ, Nat.Prime q → ∃ a : ℕ, ∀ i < k, ¬ q ∣ a + i * d

/-- An admissible pattern beats every constant times X / log^(k+1) X
along a subsequence of X = 2^n. No condition is imposed on the gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
    (∀ q : ℕ, Nat.Prime q → ∃ a : ℕ, ∀ i < k, ¬ q ∣ a + i * d) →
    ∀ B L : ℕ, ∃ n : ℕ, L ≤ n ∧
      B * 2^n < ((Icc n (2^n)).filter fun p =>
        ∀ i ∈ range k, Nat.Prime (p + i * d)).card * n^(k+1)

/-- Upper-bound sieve estimate for one additional distinct shift,
uniform over the finitely many possible interior offsets. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
    ∃ C L : ℕ, ∀ n : ℕ, L ≤ n → ∀ t < k * d, ¬ d ∣ t →
      ((Icc n (2^n)).filter fun p =>
        (∀ i ∈ range k, Nat.Prime (p + i * d)) ∧ Nat.Prime (p + t)).card *
          n^(k+1) ≤ C * 2^n

lemma admissible : H1 := by
  intro k _ d q hq
  by_cases h : q ∣ d
  · refine ⟨1, fun i _ hd => hq.not_dvd_one ?_⟩
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h i)).mp hd
  · have hlarge : k < q := by
      by_contra! hl
      exact h (dvd_prod_of_mem (fun x : ℕ => x)
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos, hl⟩, hq⟩))
    refine ⟨d, fun i hi hd => ?_⟩
    rw [add_comm, ← Nat.succ_mul] at hd
    exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))
      ((hq.dvd_mul.mp hd).resolve_right h)

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1.H2 := by
  intro h₁ h₂ h₃ k hk N
  let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
  obtain ⟨C,L,hC⟩ := h₃ k hk
  obtain ⟨n,hn,hcount⟩ := h₂ k hk (h₁ k hk) (k*d*C) (L+N+k+1)
  let A := (Icc n (2^n)).filter fun p => ∀ i ∈ range k, Nat.Prime (p+i*d)
  let T := (range (k*d)).filter fun t => ¬ d ∣ t
  let F := fun t : ℕ => A.filter fun p => Nat.Prime (p+t)
  have bound : (T.biUnion F).card * n^(k+1) ≤ k*d*C*2^n := by
    calc
      _ ≤ (∑ t ∈ T, (F t).card) * n^(k+1) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t ∈ T, (F t).card * n^(k+1) := sum_mul ..
      _ ≤ ∑ _t ∈ T, C * 2^n := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht',hnd⟩ := mem_filter.mp ht
        simp only [F,A,filter_filter]
        exact hC n (by omega) t (mem_range.mp ht') hnd
      _ = T.card * (C * 2^n) := by simp
      _ ≤ k*d * (C * 2^n) := Nat.mul_le_mul_right _ (by
        exact (card_filter_le _ _).trans (card_range _).le)
      _ = _ := by ring
  have hnsub : ¬ A ⊆ T.biUnion F := by
    intro hs
    exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (card_le_card hs)).trans bound)) hcount
  obtain ⟨p,hp,hout⟩ := Set.not_subset.mp hnsub
  obtain ⟨hp',hppr⟩ := mem_filter.mp hp
  have hnp := (mem_Icc.mp hp').1
  refine ⟨p,1,by omega,by omega,by decide,?_⟩
  simp only [one_mul]
  refine ⟨fun i hi => hppr i (mem_range.mpr hi), ?_⟩
  intro i hi r hl hu hr
  change p + i*d < r at hl
  change r < p + (i+1)*d at hu
  have ht : i*d < r-p := by omega
  have ht' : r-p < (i+1)*d := by omega
  apply hout
  apply mem_biUnion.mpr
  refine ⟨r-p, mem_filter.mpr ⟨mem_range.mpr
    (ht'.trans_le (Nat.mul_le_mul_right d (by omega))), ?_⟩,
    mem_filter.mpr ⟨hp, by rwa [Nat.add_sub_of_le (by omega : p ≤ r)]⟩⟩
  rintro ⟨j,hj⟩
  rw [mul_comm] at hj
  rcases le_or_gt j i with h|h
  · exact ht.not_ge (hj.le.trans (Nat.mul_le_mul_right d h))
  · exact ht'.not_ge ((Nat.mul_le_mul_right d h).trans hj.ge)

end OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1
