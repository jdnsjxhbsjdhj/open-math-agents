import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting `2521 ≤ p5 ≤ 5147` (`p4 = 47, ω(b) = 7`) into three equal bands

Reduction `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

private lemma omega7_decompose {b : ℕ} (hcard : b.primeFactors.card = 7) :
    ∃ p0 p1 p2 p3 p4 p5 p6 : ℕ,
      p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p0.Prime ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p0 ∣ b ∧ p1 ∣ b ∧ p2 ∣ b ∧ p3 ∣ b ∧ p4 ∣ b ∧ p5 ∣ b ∧ p6 ∣ b ∧
      b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
    have h56 : p5 < p6 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ b.primeFactors := by
      intro q
      have hs : q ∈ b.primeFactors ↔ q ∈ [p0, p1, p2, p3, p4, p5, p6] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ b := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h0 := hpr p0 (by simp); have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    have h6 := hpr p6 (by simp)
    exact ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
      h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma g_3361_3371 {q : ℕ} (hq : q.Prime) : q ≤ 3361 ∨ 3371 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4231_4241 {q : ℕ} (hq : q.Prime) : q ≤ 4231 ∨ 4241 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

/-- Subcase `p4 = 47, 2521 ≤ p5 ≤ 3361` in `ω(b) = 7`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → ¬ 17 ∣ b → 19 ∣ b →
    (∀ p : ℕ, p.Prime → 19 < p → p ∣ b → 47 ≤ p) →
    47 ∣ b →
    (∀ p : ℕ, p.Prime → 47 < p → p ∣ b → 2521 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 47 < p ∧ p ∣ b ∧ p ≤ 3361) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Subcase `p4 = 47, 3371 ≤ p5 ≤ 4231` in `ω(b) = 7`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → ¬ 17 ∣ b → 19 ∣ b →
    (∀ p : ℕ, p.Prime → 19 < p → p ∣ b → 47 ≤ p) →
    47 ∣ b →
    (∀ p : ℕ, p.Prime → 47 < p → p ∣ b → 3371 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 47 < p ∧ p ∣ b ∧ p ≤ 4231) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Subcase `p4 = 47, 4241 ≤ p5 ≤ 5147` in `ω(b) = 7`. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → ¬ 17 ∣ b → 19 ∣ b →
    (∀ p : ℕ, p.Prime → 19 < p → p ∣ b → 47 ≤ p) →
    47 ∣ b →
    (∀ p : ℕ, p.Prime → 47 < p → p ∣ b → 4241 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 47 < p ∧ p ∣ b ∧ p ≤ 5147) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19d hge47 h47d hge5 hle5
    hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
    hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega7_decompose hc7
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ b → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have h7d : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have hge7 : ∀ p : ℕ, p.Prime → p ∣ b → 7 ≤ p := by
    intro p hp hd; by_contra hlt; push Not at hlt
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd (Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)) (by decide)
    · exact h3b hd
    · exact absurd hp (by norm_num)
    · exact h5b hd
    · exact absurd hp (by norm_num)
  have hp0_eq : p0 = 7 := by
    have hm : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p0 ≤ 7 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h01, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge7 p0 hp0 h0d)
  subst hp0_eq
  have hp1_eq : p1 = 11 := by
    have hm : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p1 ≤ 11 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    have hp1_o := hodd_p hp1 h1d
    have hge11 : 11 ≤ p1 := by
      by_contra hlt; push Not at hlt
      interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num) | linarith only [h01]
    exact le_antisymm hle hge11
  subst hp1_eq
  have hp2_eq : p2 = 13 := by
    have hm : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p2 ≤ 13 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
    have hp2_o := hodd_p hp2 h2d
    have hge13 : 13 ≤ p2 := by
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> first | exact absurd hp2_o (by decide) | linarith only [h12]
    exact le_antisymm hle hge13
  subst hp2_eq
  have hp3_eq : p3 = 19 := by
    have hm : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p3 ≤ 19 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h34, h45, h56]
    have hp3_o := hodd_p hp3 h3d
    have hge19 : 19 ≤ p3 := by
      by_contra hlt; push Not at hlt
      interval_cases p3 <;> first | exact h17n h3d | exact absurd hp3_o (by decide) | exact absurd hp3 (by norm_num) | linarith only [h23]
    exact le_antisymm hle hge19
  subst hp3_eq
  have hp4_eq : p4 = 47 := by
    have hm : 47 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h47d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p4 ≤ 47 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h45, h56]
    exact le_antisymm hle (hge47 p4 hp4 h34 h4d)
  subst hp4_eq
  have hge_of5 : ∀ {k : ℕ}, k ≤ p5 → ∀ p : ℕ, p.Prime → 47 < p → p ∣ b → k ≤ p := by
    intro k hk p hp h47p hpd
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hpd, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h | h
    · exfalso; linarith only [h, h47p]
    · exfalso; linarith only [h, h47p]
    · exfalso; linarith only [h, h47p]
    · exfalso; linarith only [h, h47p]
    · exfalso; linarith only [h, h47p]
    · linarith only [h, hk]
    · linarith only [h, hk, h56]
  have hp5_lo : 2521 ≤ p5 := hge5 p5 hp5 h45 h5d
  have hp5_hi : p5 ≤ 5147 := by
    obtain ⟨q, hqp, h47q, hqd, hqhi⟩ := hle5
    have hm := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; linarith only [h47q]
    · exfalso; linarith only [h47q]
    · exfalso; linarith only [h47q]
    · exfalso; linarith only [h47q]
    · exfalso; linarith only [h47q]
    · exact hqhi
    · linarith only [h56, hqhi]
  by_cases h5_3361 : p5 ≤ 3361
  · exact h1 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19d hge47 h47d (hge_of5 hp5_lo)
      ⟨p5, hp5, h45, h5d, h5_3361⟩ hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
      hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
  · have hp5_3371 : 3371 ≤ p5 := (g_3361_3371 hp5).resolve_left h5_3361
    by_cases h5_4231 : p5 ≤ 4231
    · exact h2 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19d hge47 h47d (hge_of5 hp5_3371)
        ⟨p5, hp5, h45, h5d, h5_4231⟩ hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
    · have hp5_4241 : 4241 ≤ p5 := (g_4231_4241 hp5).resolve_left h5_4231
      exact h3 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19d hge47 h47d (hge_of5 hp5_4241)
        ⟨p5, hp5, h45, h5d, hp5_hi⟩ hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
