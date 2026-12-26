import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Dyadic packing of non-large-witnessed squarefree gaps into smoothly-covered
squarefree-free intervals.

Each gap n in dyadic scale k without a large prime-square witness supplies
(2^k + 1) / 2 disjoint starting points v = s n + i whose interior offsets
j in (0, 2^k / 2) all fall strictly inside (s n, s (n+1)), hence are
non-squarefree and divisible by p^2 for a prime p < (2^(k+1))^m * (log2 p + 1).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H2

open Erdos145 Finset Classical

lemma next_le_of_squarefree {n z : ℕ} (h : s n < z) (hs : Squarefree z) :
    s (n + 1) ≤ z := by
  obtain ⟨i, hi⟩ :=
    (Nat.subset_range_nth (p := Squarefree)) (show z ∈ Set.ofPred Squarefree from hs)
  change s i = z at hi
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  rw [← hi] at h ⊢
  exact mono.monotone (show n + 1 ≤ i from mono.lt_iff_lt.mp h)

lemma next_le_double (n : ℕ) : s (n + 1) ≤ 2 * s n := by
  have h : Squarefree (s n) := Nat.nth_mem_of_infinite Nat.squarefree_infinite n
  obtain ⟨p, hp, hn, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) h.ne_zero
  exact (next_le_of_squarefree hn hp.squarefree).trans hu

lemma exists_prime_sq_dvd_of_not_squarefree {z : ℕ} (hz : z ≠ 0) (hns : ¬ Squarefree z) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ z := by
  rw [Squarefree] at hns
  push Not at hns
  obtain ⟨d, hdvd, hnu⟩ := hns
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp only [mul_zero, zero_dvd_iff] at hdvd
    exact hz hdvd
  have hd1 : d ≠ 1 := by
    intro h1
    subst h1
    exact hnu isUnit_one
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  refine ⟨p, hp, ?_⟩
  have hpp : p ^ 2 ∣ d * d := by
    rw [sq]
    exact mul_dvd_mul hpd hpd
  exact dvd_trans hpp hdvd

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H2

open Erdos145 Finset Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1.H2 := by
  intro m _hm x _hx k
  let W := 2 ^ k
  let h := (W + 1) / 2
  let large (n : ℕ) : Prop :=
    ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
  let G := (A x).filter (fun n => ¬ large n ∧ Nat.log 2 (s (n + 1) - s n) = k)
  let B := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (W / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
  suffices hmain : W * G.card ≤ 2 * B.card by
    dsimp only
    convert hmain using 2
    congr 1
    ext v
    simp only [B, W, mem_filter]
  have mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  have gap {n} (hn : n ∈ G) : W ≤ s (n + 1) - s n := by
    have he := (mem_filter.mp hn).2.2
    have hp := Nat.sub_pos_of_lt (mono (Nat.lt_succ_self n))
    simpa only [he] using Nat.pow_log_le_self 2 hp.ne'
  have gap_lt {n} (hn : n ∈ G) : s (n + 1) - s n < 2 ^ (k + 1) := by
    have he := (mem_filter.mp hn).2.2
    simpa only [he] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s (n + 1) - s n)
  have bound {n} (hn : n ∈ G) : s n ≤ ⌊x⌋₊ :=
    (mem_Icc.mp (mem_preimage.mp (mem_filter.mp hn).1)).2
  have endpos {n i} (hn : n ∈ G) (hi : i < h) : s n + i < s (n + 1) := by
    have hg := gap hn
    have hW : 0 < W := pow_pos (by decide) _
    dsimp [h] at hi
    omega
  let f (u : ℕ × ℕ) := s u.1 + u.2
  have maps : Set.MapsTo f (G ×ˢ range h : Finset _) B := by
    rintro ⟨n, i⟩ hu
    obtain ⟨hn, hi⟩ := mem_product.mp hu
    change n ∈ G at hn
    change i ∈ range h at hi
    have hi' := mem_range.mp hi
    have e := endpos hn hi'
    have ub := bound hn
    have dub := OMA.P_Erdos145_erdos_145_R3_H2_R1_H2.next_le_double n
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp [f]; omega), ?_⟩
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ioo.mp hj
    have hg := gap hn
    have hlt := gap_lt hn
    have hnotL : ¬ large n := (mem_filter.mp hn).2.1
    have hlow : s n < s n + i + j := by omega
    have hhigh : s n + i + j < s (n + 1) := by
      change i < (W + 1) / 2 at hi'
      omega
    have hnsq : ¬ Squarefree (s n + i + j) := by
      intro hsq
      have := OMA.P_Erdos145_erdos_145_R3_H2_R1_H2.next_le_of_squarefree hlow hsq
      omega
    obtain ⟨p, hp, hpdvd⟩ :=
      OMA.P_Erdos145_erdos_145_R3_H2_R1_H2.exists_prime_sq_dvd_of_not_squarefree (by omega) hnsq
    obtain ⟨q, hq⟩ := hpdvd
    have hplt : p < (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) := by
      by_contra hge
      push Not at hge
      exact hnotL ⟨p, q, hp, by omega, by omega, hge⟩
    have hpow : (s (n + 1) - s n) ^ m ≤ (2 ^ (k + 1)) ^ m := Nat.pow_le_pow_left hlt.le m
    have hmul :
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1) :=
      Nat.mul_le_mul_right _ hpow
    exact ⟨p, hp, ⟨q, hq⟩, lt_of_lt_of_le hplt hmul⟩
  have inj : Set.InjOn f (G ×ˢ range h : Finset _) := by
    rintro ⟨n, i⟩ hn ⟨t, j⟩ ht he
    obtain ⟨hn, hi⟩ := mem_product.mp hn
    obtain ⟨ht, hj⟩ := mem_product.mp ht
    change n ∈ G at hn
    change t ∈ G at ht
    change i ∈ range h at hi
    change j ∈ range h at hj
    dsimp [f] at he
    have ei := endpos hn (mem_range.mp hi)
    have ej := endpos ht (mem_range.mp hj)
    have nt : n = t := by
      rcases lt_trichotomy n t with hlt | heq | hgt
      · have := mono.monotone (show n + 1 ≤ t from hlt)
        omega
      · exact heq
      · have := mono.monotone (show t + 1 ≤ n from hgt)
        omega
    subst t
    exact Prod.ext rfl (by omega)
  have hc := card_le_card_of_injOn f maps inj
  simp only [card_product, card_range] at hc
  have hw : W ≤ 2 * h := by dsimp [h]; omega
  calc
    W * G.card ≤ (2 * h) * G.card := Nat.mul_le_mul_right _ hw
    _ = 2 * (G.card * h) := by ring
    _ ≤ 2 * B.card := Nat.mul_le_mul_left _ hc
