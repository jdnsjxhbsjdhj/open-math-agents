import OMAReductions.R_oeis_a084758_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a084758

private def prefixOK (n x m : ℕ) : Prop :=
  a n = x ∧ ∀ j : ℕ, m.testBit j = true ↔ j = 0 ∨
    ∃ i < n, a (i+1) - a i = 2*j

private def blocked (x m b : ℕ) : Prop :=
  ∀ j : ℕ, b.testBit j = true → m.testBit j = true ∨ ¬ Nat.Prime (x+2*j)

private lemma startMask (x m : ℕ) : blocked x m m := fun _ h => Or.inl h

private lemma addMask {x m b : ℕ} (h : blocked x m b) (j p : ℕ)
    (hd : p ∣ x+2*j) (hp : p ≠ 1) (hn : p ≠ x+2*j) :
    blocked x m (b ||| 2^j) := by
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact h _ hi
  · exact Or.inr (Nat.not_prime_of_dvd_of_ne hd hp hn)

private lemma firstGap : prefixOK 1 3 1 := by
  have h0 : a 0 = 2 := by rw [a]
  have h1 : a 1 = 3 := by
    rw [a, h0]
    have hm : 3 ∈ {p : ℕ | p.Prime ∧ 2 < p ∧ ∀ i < 0, p - 2 ≠ a (i+1) - a i} :=
      ⟨by decide, by decide, by simp⟩
    exact le_antisymm (Nat.sInf_le hm) (Nat.sInf_mem ⟨3, hm⟩).2.1
  refine ⟨h1, fun j => ?_⟩
  rw [show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · exact fun h => Or.inl h.symm
  · rintro (h | ⟨i, hi, he⟩)
    · exact h.symm
    · have : i = 0 := by omega
      subst i
      change a 1 - a 0 = 2*j at he
      rw [h0, h1] at he
      omega

private lemma advance {n x m b : ℕ} (h : prefixOK n x m) (k : ℕ)
    (odd : x % 2 = 1) (lo : 3 ≤ x) (pos : 0 < k)
    (fresh : m.testBit k = false) (hp : Nat.Prime (x+2*k))
    (hb : blocked x m b) (full : b ||| (2^k-1) = b) :
    prefixOK (n+1) (x+2*k) (m ||| 2^k) := by
  have hn : a (n+1) = x+2*k := by
    rw [a, h.1]
    let S := {p : ℕ | p.Prime ∧ x < p ∧ ∀ i < n, p - x ≠ a (i+1) - a i}
    have good : x+2*k ∈ S := by
      refine ⟨hp, by omega, fun i hi he => ?_⟩
      have hh := (h.2 k).mpr (Or.inr ⟨i, hi, by omega⟩)
      simp [fresh] at hh
    refine le_antisymm (Nat.sInf_le good) ?_
    obtain ⟨pr, lt, diff⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, good⟩)
    have ho := pr.eq_two_or_odd
    let j := (sInf S - x) / 2
    change x + 2*k ≤ sInf S
    have hj : sInf S = x+2*j := by unfold j; omega
    by_contra small
    have hjk : j < k := by omega
    have bit : b.testBit j = true := by
      conv => lhs; rw [← full]
      simp [Nat.testBit_or, Nat.testBit_two_pow_sub_one, hjk]
    rcases hb j bit with hu | hc
    · rcases (h.2 j).mp hu with hz | ⟨i, hi, he⟩
      · omega
      · exact diff i hi (by omega)
    · exact hc (hj ▸ pr)
  refine ⟨hn, fun j => ?_⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, h.2]
  constructor
  · rintro ((hz | ⟨i, hi, he⟩) | hk)
    · exact Or.inl hz
    · exact Or.inr ⟨i, by omega, he⟩
    · exact Or.inr ⟨n, by omega, by rw [hn,h.1]; omega⟩
  · rintro (hz | ⟨i, hi, he⟩)
    · exact Or.inl (Or.inl hz)
    · by_cases hi' : i < n
      · exact Or.inl (Or.inr ⟨i,hi',he⟩)
      · have : i = n := by omega
        subst i
        rw [hn,h.1] at he
        right
        omega

private lemma seq2 : prefixOK 2 5 3 :=
  advance firstGap 1 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 3 1) (by decide)
private lemma seq3 : prefixOK 3 11 11 :=
  advance seq2 3 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 5 3) 2 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq4 : prefixOK 4 19 27 :=
  advance seq3 4 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 11 11) 2 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq5 : prefixOK 5 23 31 :=
  advance seq4 2 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 19 27) (by decide)
private lemma seq6 : prefixOK 6 37 159 :=
  advance seq5 7 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 23 31) 5 3 (by decide) (by decide) (by decide)) 6 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq7 : prefixOK 7 47 191 :=
  advance seq6 5 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 37 159) (by decide)
private lemma seq8 : prefixOK 8 59 255 :=
  advance seq7 6 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 47 191) (by decide)
private lemma seq9 : prefixOK 9 79 1279 :=
  advance seq8 10 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 59 255) 8 3 (by decide) (by decide) (by decide)) 9 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq10 : prefixOK 10 97 1791 :=
  advance seq9 9 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 79 1279) 8 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq11 : prefixOK 11 113 2047 :=
  advance seq10 8 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 97 1791) (by decide)
private lemma seq12 : prefixOK 12 137 6143 :=
  advance seq11 12 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 113 2047) 11 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq13 : prefixOK 13 163 14335 :=
  advance seq12 13 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 137 6143) 11 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq14 : prefixOK 14 191 30719 :=
  advance seq13 14 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 163 14335) 11 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq15 : prefixOK 15 223 96255 :=
  advance seq14 16 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 191 30719) 11 3 (by decide) (by decide) (by decide)) 15 13 (by decide) (by decide) (by decide)) (by decide)
private lemma seq16 : prefixOK 16 257 227327 :=
  advance seq15 17 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 223 96255) 11 5 (by decide) (by decide) (by decide)) 15 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq17 : prefixOK 17 293 489471 :=
  advance seq16 18 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 257 227327) 11 3 (by decide) (by decide) (by decide)) 15 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq18 : prefixOK 18 331 1013759 :=
  advance seq17 19 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 293 489471) 11 3 (by decide) (by decide) (by decide)) 15 17 (by decide) (by decide) (by decide)) (by decide)
private lemma seq19 : prefixOK 19 353 1015807 :=
  advance seq18 11 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 331 1013759) (by decide)
private lemma seq20 : prefixOK 20 383 1048575 :=
  advance seq19 15 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 353 1015807) (by decide)
private lemma seq21 : prefixOK 21 431 17825791 :=
  advance seq20 24 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 383 1048575) 20 3 (by decide) (by decide) (by decide)) 21 5 (by decide) (by decide) (by decide)) 22 7 (by decide) (by decide) (by decide)) 23 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq22 : prefixOK 22 487 286261247 :=
  advance seq21 28 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 431 17825791) 20 3 (by decide) (by decide) (by decide)) 21 11 (by decide) (by decide) (by decide)) 22 5 (by decide) (by decide) (by decide)) 23 3 (by decide) (by decide) (by decide)) 25 13 (by decide) (by decide) (by decide)) 26 3 (by decide) (by decide) (by decide)) 27 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq23 : prefixOK 23 541 420478975 :=
  advance seq22 27 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 487 286261247) 20 17 (by decide) (by decide) (by decide)) 21 23 (by decide) (by decide) (by decide)) 22 3 (by decide) (by decide) (by decide)) 23 13 (by decide) (by decide) (by decide)) 25 3 (by decide) (by decide) (by decide)) 26 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq24 : prefixOK 24 587 428867583 :=
  advance seq23 23 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 541 420478975) 20 7 (by decide) (by decide) (by decide)) 21 11 (by decide) (by decide) (by decide)) 22 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq25 : prefixOK 25 631 433061887 :=
  advance seq24 22 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 587 428867583) 20 3 (by decide) (by decide) (by decide)) 21 17 (by decide) (by decide) (by decide)) (by decide)
private lemma seq26 : prefixOK 26 673 435159039 :=
  advance seq25 21 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 631 433061887) 20 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq27 : prefixOK 27 733 1508900863 :=
  advance seq26 30 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 673 435159039) 20 23 (by decide) (by decide) (by decide)) 25 3 (by decide) (by decide) (by decide)) 26 5 (by decide) (by decide) (by decide)) 29 17 (by decide) (by decide) (by decide)) (by decide)
private lemma seq28 : prefixOK 28 773 1509949439 :=
  advance seq27 20 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 733 1508900863) (by decide)
private lemma seq29 : prefixOK 29 823 1543503871 :=
  advance seq28 25 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 773 1509949439) (by decide)
private lemma seq30 : prefixOK 30 881 2080374783 :=
  advance seq29 29 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 823 1543503871) 26 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq31 : prefixOK 31 947 10670309375 :=
  advance seq30 33 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 881 2080374783) 26 3 (by decide) (by decide) (by decide)) 31 23 (by decide) (by decide) (by decide)) 32 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq32 : prefixOK 32 1009 12817793023 :=
  advance seq31 31 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 947 10670309375) 26 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq33 : prefixOK 33 1061 12884901887 :=
  advance seq32 26 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 1009 12817793023) (by decide)
private lemma seq34 : prefixOK 34 1129 30064771071 :=
  advance seq33 34 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 1061 12884901887) 32 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq35 : prefixOK 35 1193 34359738367 :=
  advance seq34 32 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 1129 30064771071) (by decide)
private lemma seq36 : prefixOK 36 1277 4432406249471 :=
  advance seq35 42 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1193 34359738367) 35 3 (by decide) (by decide) (by decide)) 36 5 (by decide) (by decide) (by decide)) 37 7 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 39 31 (by decide) (by decide) (by decide)) 40 19 (by decide) (by decide) (by decide)) 41 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq37 : prefixOK 37 1367 39616778338303 :=
  advance seq36 45 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1277 4432406249471) 35 3 (by decide) (by decide) (by decide)) 36 19 (by decide) (by decide) (by decide)) 37 7 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 39 5 (by decide) (by decide) (by decide)) 40 23 (by decide) (by decide) (by decide)) 41 3 (by decide) (by decide) (by decide)) 43 29 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq38 : prefixOK 38 1439 39685497815039 :=
  advance seq37 36 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 1367 39616778338303) 35 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq39 : prefixOK 39 1531 110054241992703 :=
  advance seq38 46 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1439 39685497815039) 35 3 (by decide) (by decide) (by decide)) 37 17 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 39 37 (by decide) (by decide) (by decide)) 40 7 (by decide) (by decide) (by decide)) 41 3 (by decide) (by decide) (by decide)) 43 5 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq40 : prefixOK 40 1601 110088601731071 :=
  advance seq39 35 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 1531 110054241992703) (by decide)
private lemma seq41 : prefixOK 41 1697 391563578441727 :=
  advance seq40 48 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1601 110088601731071) 37 5 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 39 23 (by decide) (by decide) (by decide)) 40 41 (by decide) (by decide) (by decide)) 41 3 (by decide) (by decide) (by decide)) 43 7 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) 47 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq42 : prefixOK 42 1777 392663090069503 :=
  advance seq41 40 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 1697 391563578441727) 37 7 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 39 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq43 : prefixOK 43 1871 533400578424831 :=
  advance seq42 47 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1777 392663090069503) 37 3 (by decide) (by decide) (by decide)) 38 17 (by decide) (by decide) (by decide)) 39 5 (by decide) (by decide) (by decide)) 41 11 (by decide) (by decide) (by decide)) 43 3 (by decide) (by decide) (by decide)) 44 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq44 : prefixOK 44 1949 533950334238719 :=
  advance seq43 39 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 1871 533400578424831) 37 5 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq45 : prefixOK 45 2053 5037549961609215 :=
  advance seq44 52 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 1949 533950334238719) 37 7 (by decide) (by decide) (by decide)) 38 3 (by decide) (by decide) (by decide)) 41 3 (by decide) (by decide) (by decide)) 43 5 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) 49 23 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) 51 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq46 : prefixOK 46 2129 5037824839516159 :=
  advance seq45 38 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 2053 5037549961609215) 37 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq47 : prefixOK 47 2203 5037962278469631 :=
  advance seq46 37 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 2129 5037824839516159) (by decide)
private lemma seq48 : prefixOK 48 2309 14045161533210623 :=
  advance seq47 53 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 2203 5037962278469631) 41 5 (by decide) (by decide) (by decide)) 43 3 (by decide) (by decide) (by decide)) 44 29 (by decide) (by decide) (by decide)) 49 3 (by decide) (by decide) (by decide)) 50 7 (by decide) (by decide) (by decide)) 51 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq49 : prefixOK 49 2411 16296961346895871 :=
  advance seq48 51 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 2309 14045161533210623) 41 3 (by decide) (by decide) (by decide)) 43 5 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) 49 29 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq50 : prefixOK 50 2521 52325758365859839 :=
  advance seq49 55 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 2411 16296961346895871) 41 3 (by decide) (by decide) (by decide)) 43 11 (by decide) (by decide) (by decide)) 44 3 (by decide) (by decide) (by decide)) 49 13 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) 54 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq51 : prefixOK 51 2609 52343350551904255 :=
  advance seq50 44 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 2521 52325758365859839) 41 19 (by decide) (by decide) (by decide)) 43 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq52 : prefixOK 52 2707 52906300505325567 :=
  advance seq51 49 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 2609 52343350551904255) 41 3 (by decide) (by decide) (by decide)) 43 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq53 : prefixOK 53 2789 52908499528581119 :=
  advance seq52 41 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 2707 52906300505325567) (by decide)
private lemma seq54 : prefixOK 54 2897 70922898038063103 :=
  advance seq53 54 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 2789 52908499528581119) 43 5 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq55 : prefixOK 55 3011 215038086113918975 :=
  advance seq54 57 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 2897 70922898038063103) 43 19 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) 56 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq56 : prefixOK 56 3137 9438410122968694783 :=
  advance seq55 63 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 3011 215038086113918975) 43 19 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) 56 3 (by decide) (by decide) (by decide)) 58 53 (by decide) (by decide) (by decide)) 59 3 (by decide) (by decide) (by decide)) 60 31 (by decide) (by decide) (by decide)) 61 13 (by decide) (by decide) (by decide)) 62 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq57 : prefixOK 57 3253 9726640499120406527 :=
  advance seq56 58 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 3137 9438410122968694783) 43 11 (by decide) (by decide) (by decide)) 50 3 (by decide) (by decide) (by decide)) 56 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq58 : prefixOK 58 3371 10303101251423830015 :=
  advance seq57 59 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 3253 9726640499120406527) 43 3 (by decide) (by decide) (by decide)) 50 7 (by decide) (by decide) (by decide)) 56 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq59 : prefixOK 59 3457 10303110047516852223 :=
  advance seq58 43 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 3371 10303101251423830015) (by decide)
private lemma seq60 : prefixOK 60 3557 10304235947423694847 :=
  advance seq59 50 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 3457 10303110047516852223) (by decide)
private lemma seq61 : prefixOK 61 3677 11457157452030541823 :=
  advance seq60 60 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 3557 10304235947423694847) 56 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq62 : prefixOK 62 3821 4733823640321675755519 :=
  advance seq61 72 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 3677 11457157452030541823) 56 3 (by decide) (by decide) (by decide)) 61 29 (by decide) (by decide) (by decide)) 62 3 (by decide) (by decide) (by decide)) 64 5 (by decide) (by decide) (by decide)) 65 3 (by decide) (by decide) (by decide)) 66 13 (by decide) (by decide) (by decide)) 67 37 (by decide) (by decide) (by decide)) 68 3 (by decide) (by decide) (by decide)) 69 5 (by decide) (by decide) (by decide)) 70 11 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq63 : prefixOK 63 3943 4736129483330889449471 :=
  advance seq62 61 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 3821 4733823640321675755519) 56 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq64 : prefixOK 64 4073 4773022971478308552703 :=
  advance seq63 65 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 3943 4736129483330889449471) 56 5 (by decide) (by decide) (by decide)) 62 7 (by decide) (by decide) (by decide)) 64 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq65 : prefixOK 65 4201 4791469715552018104319 :=
  advance seq64 64 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 4073 4773022971478308552703) 56 3 (by decide) (by decide) (by decide)) 62 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq66 : prefixOK 66 4337 5086617620731370930175 :=
  advance seq65 68 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 4201 4791469715552018104319) 56 19 (by decide) (by decide) (by decide)) 62 5 (by decide) (by decide) (by decide)) 66 7 (by decide) (by decide) (by decide)) 67 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq67 : prefixOK 67 4483 14531350586470661357567 :=
  advance seq66 73 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 4337 5086617620731370930175) 56 3 (by decide) (by decide) (by decide)) 62 3 (by decide) (by decide) (by decide)) 66 41 (by decide) (by decide) (by decide)) 67 17 (by decide) (by decide) (by decide)) 69 5 (by decide) (by decide) (by decide)) 70 11 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq68 : prefixOK 68 4621 15121646396829367009279 :=
  advance seq67 69 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 4483 14531350586470661357567) 56 5 (by decide) (by decide) (by decide)) 62 17 (by decide) (by decide) (by decide)) 66 5 (by decide) (by decide) (by decide)) 67 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq69 : prefixOK 69 4733 15121718454423404937215 :=
  advance seq68 56 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 4621 15121646396829367009279) (by decide)
private lemma seq70 : prefixOK 70 4889 317353173358080698613759 :=
  advance seq69 78 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 4733 15121718454423404937215) 62 3 (by decide) (by decide) (by decide)) 66 5 (by decide) (by decide) (by decide)) 67 31 (by decide) (by decide) (by decide)) 70 11 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) 74 3 (by decide) (by decide) (by decide)) 75 19 (by decide) (by decide) (by decide)) 76 5 (by decide) (by decide) (by decide)) 77 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq71 : prefixOK 71 5021 317426960334375536820223 :=
  advance seq70 66 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 4889 317353173358080698613759) 62 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq72 : prefixOK 72 5171 355205892197332698529791 :=
  advance seq71 75 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 5021 317426960334375536820223) 62 3 (by decide) (by decide) (by decide)) 67 5 (by decide) (by decide) (by decide)) 70 13 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) 74 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq73 : prefixOK 73 5323 430763755923247021948927 :=
  advance seq72 76 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 5171 355205892197332698529791) 62 3 (by decide) (by decide) (by decide)) 67 5 (by decide) (by decide) (by decide)) 70 47 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) 74 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq74 : prefixOK 74 5471 449653221854725602803711 :=
  advance seq73 74 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 5323 430763755923247021948927) 62 13 (by decide) (by decide) (by decide)) 67 3 (by decide) (by decide) (by decide)) 70 3 (by decide) (by decide) (by decide)) 71 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq75 : prefixOK 75 5639 19792466335688792398102527 :=
  advance seq74 84 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 5471 449653221854725602803711) 62 3 (by decide) (by decide) (by decide)) 67 5 (by decide) (by decide) (by decide)) 70 31 (by decide) (by decide) (by decide)) 71 3 (by decide) (by decide) (by decide)) 77 3 (by decide) (by decide) (by decide)) 79 13 (by decide) (by decide) (by decide)) 80 3 (by decide) (by decide) (by decide)) 81 43 (by decide) (by decide) (by decide)) 82 5 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq76 : prefixOK 76 5779 19793646927309509809405951 :=
  advance seq75 70 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 5639 19792466335688792398102527) 62 3 (by decide) (by decide) (by decide)) 67 23 (by decide) (by decide) (by decide)) (by decide)
private lemma seq77 : prefixOK 77 5903 19793651538995528236793855 :=
  advance seq76 62 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 5779 19793646927309509809405951) (by decide)
private lemma seq78 : prefixOK 78 6037 19793799112948117913206783 :=
  advance seq77 67 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 5903 19793651538995528236793855) (by decide)
private lemma seq79 : prefixOK 79 6197 21002724932562747087912959 :=
  advance seq78 80 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 6037 19793799112948117913206783) 71 37 (by decide) (by decide) (by decide)) 77 41 (by decide) (by decide) (by decide)) 79 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq80 : prefixOK 80 6359 23420576571792005437325311 :=
  advance seq79 81 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 6197 21002724932562747087912959) 71 3 (by decide) (by decide) (by decide)) 77 3 (by decide) (by decide) (by decide)) 79 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq81 : prefixOK 81 6529 62106202799460139027922943 :=
  advance seq80 85 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 6359 23420576571792005437325311) 71 3 (by decide) (by decide) (by decide)) 77 3 (by decide) (by decide) (by decide)) 79 7 (by decide) (by decide) (by decide)) 82 11 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq82 : prefixOK 82 6701 139477455254796406209118207 :=
  advance seq81 86 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 6529 62106202799460139027922943) 71 7 (by decide) (by decide) (by decide)) 77 41 (by decide) (by decide) (by decide)) 79 3 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) 83 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq83 : prefixOK 83 6883 2615357533825556956007366655 :=
  advance seq82 91 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 6701 139477455254796406209118207) 71 3 (by decide) (by decide) (by decide)) 77 3 (by decide) (by decide) (by decide)) 79 19 (by decide) (by decide) (by decide)) 82 5 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) 87 5 (by decide) (by decide) (by decide)) 88 13 (by decide) (by decide) (by decide)) 89 3 (by decide) (by decide) (by decide)) 90 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq84 : prefixOK 84 7057 2770100038736229490369757183 :=
  advance seq83 87 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 6883 2615357533825556956007366655) 71 5 (by decide) (by decide) (by decide)) 77 31 (by decide) (by decide) (by decide)) 79 3 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) 83 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq85 : prefixOK 85 7211 2770251154463681319016595455 :=
  advance seq84 77 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 7057 2770100038736229490369757183) 71 23 (by decide) (by decide) (by decide)) (by decide)
private lemma seq86 : prefixOK 86 7369 2770855617373488633603948543 :=
  advance seq85 79 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 7211 2770251154463681319016595455) 71 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq87 : prefixOK 87 7547 3389825637016178771053510655 :=
  advance seq86 89 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 7369 2770855617373488633603948543) 71 7 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) 83 5 (by decide) (by decide) (by decide)) 88 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq88 : prefixOK 88 7723 3699310646837523839778291711 :=
  advance seq87 88 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 7547 3389825637016178771053510655) 71 3 (by decide) (by decide) (by decide)) 82 11 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq89 : prefixOK 89 7907 8651070803979044939374788607 :=
  advance seq88 92 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 7723 3699310646837523839778291711) 71 5 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) 83 7 (by decide) (by decide) (by decide)) 90 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq90 : prefixOK 90 8087 9889010843264425214273912831 :=
  advance seq89 90 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 7907 8651070803979044939374788607) 71 3 (by decide) (by decide) (by decide)) 82 7 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq91 : prefixOK 91 8273 19792531157547467413466906623 :=
  advance seq90 93 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 8087 9889010843264425214273912831) 71 3 (by decide) (by decide) (by decide)) 82 37 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq92 : prefixOK 92 8461 39599571786113551811852894207 :=
  advance seq91 94 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 8273 19792531157547467413466906623) 71 3 (by decide) (by decide) (by decide)) 82 11 (by decide) (by decide) (by decide)) 83 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq93 : prefixOK 93 8627 39609243192670468845250543615 :=
  advance seq92 83 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 8461 39599571786113551811852894207) 71 7 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq94 : prefixOK 94 8819 118837405706934806438794493951 :=
  advance seq93 96 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 8627 39609243192670468845250543615) 71 3 (by decide) (by decide) (by decide)) 82 59 (by decide) (by decide) (by decide)) 95 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq95 : prefixOK 95 9013 277293730735463481625882394623 :=
  advance seq94 97 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 8819 118837405706934806438794493951) 71 3 (by decide) (by decide) (by decide)) 82 13 (by decide) (by decide) (by decide)) 95 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq96 : prefixOK 96 9203 316907811992595650422654369791 :=
  advance seq95 95 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 9013 277293730735463481625882394623) 71 5 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq97 : prefixOK 97 9403 1584558412220825051919357575167 :=
  advance seq96 100 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 9203 316907811992595650422654369791) 71 3 (by decide) (by decide) (by decide)) 82 17 (by decide) (by decide) (by decide)) 98 3 (by decide) (by decide) (by decide)) 99 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq98 : prefixOK 98 9601 2218383712334939752667709177855 :=
  advance seq97 99 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 9403 1584558412220825051919357575167) 71 5 (by decide) (by decide) (by decide)) 82 3 (by decide) (by decide) (by decide)) 98 29 (by decide) (by decide) (by decide)) (by decide)
private lemma seq99 : prefixOK 99 9743 2218383714696122994102531784703 :=
  advance seq98 71 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 9601 2218383712334939752667709177855) (by decide)
private lemma seq100 : prefixOK 100 9907 2218388550399401452619230609407 :=
  advance seq99 82 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 9743 2218383714696122994102531784703) (by decide)
private lemma seq101 : prefixOK 101 10103 2535301200456458802993406410751 :=
  advance seq100 98 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 9907 2218388550399401452619230609407) (by decide)
private lemma seq102 : prefixOK 102 10313 43100120407759799650887908982783 :=
  advance seq101 105 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 10103 2535301200456458802993406410751) 101 3 (by decide) (by decide) (by decide)) 102 11 (by decide) (by decide) (by decide)) 103 13 (by decide) (by decide) (by decide)) 104 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq103 : prefixOK 103 10529 367618674066186526434043929559039 :=
  advance seq102 108 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 10313 43100120407759799650887908982783) 101 3 (by decide) (by decide) (by decide)) 102 13 (by decide) (by decide) (by decide)) 103 67 (by decide) (by decide) (by decide)) 104 3 (by decide) (by decide) (by decide)) 106 5 (by decide) (by decide) (by decide)) 107 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq104 : prefixOK 104 10733 372689276467099444040030742380543 :=
  advance seq103 102 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 10529 367618674066186526434043929559039) 101 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq105 : prefixOK 105 10939 382830481268925279252004368023551 :=
  advance seq104 103 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 10733 372689276467099444040030742380543) 101 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq106 : prefixOK 106 11159 1680904695902632186384628450328575 :=
  advance seq105 110 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 10939 382830481268925279252004368023551) 101 13 (by decide) (by decide) (by decide)) 104 71 (by decide) (by decide) (by decide)) 106 3 (by decide) (by decide) (by decide)) 107 19 (by decide) (by decide) (by decide)) 109 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq107 : prefixOK 107 11383 6873201554437459814915124779548671 :=
  advance seq106 112 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 11159 1680904695902632186384628450328575) 101 3 (by decide) (by decide) (by decide)) 104 3 (by decide) (by decide) (by decide)) 106 83 (by decide) (by decide) (by decide)) 107 3 (by decide) (by decide) (by decide)) 109 31 (by decide) (by decide) (by decide)) 111 19 (by decide) (by decide) (by decide)) (by decide)
private lemma seq108 : prefixOK 108 11597 7035460831266673178306702789836799 :=
  advance seq107 107 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 11383 6873201554437459814915124779548671) 101 5 (by decide) (by decide) (by decide)) 104 67 (by decide) (by decide) (by decide)) 106 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq109 : prefixOK 109 11827 48573835699545294206550673423597567 :=
  advance seq108 115 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 11597 7035460831266673178306702789836799) 101 3 (by decide) (by decide) (by decide)) 104 3 (by decide) (by decide) (by decide)) 106 7 (by decide) (by decide) (by decide)) 109 5 (by decide) (by decide) (by decide)) 111 53 (by decide) (by decide) (by decide)) 113 3 (by decide) (by decide) (by decide)) 114 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq110 : prefixOK 110 12049 51169984128812708020815921588207615 :=
  advance seq109 111 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 11827 48573835699545294206550673423597567) 101 23 (by decide) (by decide) (by decide)) 104 5 (by decide) (by decide) (by decide)) 106 3 (by decide) (by decide) (by decide)) 109 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq111 : prefixOK 111 12251 51172519430013164479618914994618367 :=
  advance seq110 101 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 12049 51169984128812708020815921588207615) (by decide)
private lemma seq112 : prefixOK 112 12479 71941706864152474993740900311498751 :=
  advance seq111 114 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 12251 51172519430013164479618914994618367) 104 3 (by decide) (by decide) (by decide)) 106 11 (by decide) (by decide) (by decide)) 109 37 (by decide) (by decide) (by decide)) 113 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq113 : prefixOK 113 12697 72590743971469328447307212352651263 :=
  advance seq112 109 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 12479 71941706864152474993740900311498751) 104 3 (by decide) (by decide) (by decide)) 106 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq114 : prefixOK 114 12923 82975337688538983704368205011091455 :=
  advance seq113 113 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 12697 72590743971469328447307212352651263) 104 5 (by decide) (by decide) (by decide)) 106 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq115 : prefixOK 115 13159 415282336634767951930319970081177599 :=
  advance seq114 118 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 12923 82975337688538983704368205011091455) 104 3 (by decide) (by decide) (by decide)) 106 5 (by decide) (by decide) (by decide)) 116 3 (by decide) (by decide) (by decide)) 117 59 (by decide) (by decide) (by decide)) (by decide)
private lemma seq116 : prefixOK 116 13367 415302619044371603600743917332463615 :=
  advance seq115 104 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 13159 415282336634767951930319970081177599) (by decide)
private lemma seq117 : prefixOK 117 13613 11049126585323698586831200399575220223 :=
  advance seq116 123 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 13367 415302619044371603600743917332463615) 106 37 (by decide) (by decide) (by decide)) 116 3 (by decide) (by decide) (by decide)) 117 7 (by decide) (by decide) (by decide)) 119 3 (by decide) (by decide) (by decide)) 120 11 (by decide) (by decide) (by decide)) 121 31 (by decide) (by decide) (by decide)) 122 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq118 : prefixOK 118 13873 1372178594269077552440329630126648066047 :=
  advance seq117 130 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 13613 11049126585323698586831200399575220223) 106 5 (by decide) (by decide) (by decide)) 116 3 (by decide) (by decide) (by decide)) 117 61 (by decide) (by decide) (by decide)) 119 3 (by decide) (by decide) (by decide)) 120 7 (by decide) (by decide) (by decide)) 121 5 (by decide) (by decide) (by decide)) 122 3 (by decide) (by decide) (by decide)) 124 83 (by decide) (by decide) (by decide)) 125 3 (by decide) (by decide) (by decide)) 126 5 (by decide) (by decide) (by decide)) 127 7 (by decide) (by decide) (by decide)) 128 3 (by decide) (by decide) (by decide)) 129 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq119 : prefixOK 119 14107 1372344747768550666924442606009183109119 :=
  advance seq118 117 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 13873 1372178594269077552440329630126648066047) 106 3 (by decide) (by decide) (by decide)) 116 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq120 : prefixOK 120 14347 1373673975764335582797346413069463453695 :=
  advance seq119 120 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 14107 1372344747768550666924442606009183109119) 106 3 (by decide) (by decide) (by decide)) 116 13 (by decide) (by decide) (by decide)) 119 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq121 : prefixOK 121 14591 1378990887747475246288961641310584831999 :=
  advance seq120 122 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 14347 1373673975764335582797346413069463453695) 106 3 (by decide) (by decide) (by decide)) 116 61 (by decide) (by decide) (by decide)) 119 5 (by decide) (by decide) (by decide)) 121 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq122 : prefixOK 122 14843 1464061479477709862154805293168526884863 :=
  advance seq121 126 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 14591 1378990887747475246288961641310584831999) 106 113 (by decide) (by decide) (by decide)) 116 3 (by decide) (by decide) (by decide)) 119 3 (by decide) (by decide) (by decide)) 121 7 (by decide) (by decide) (by decide)) 124 11 (by decide) (by decide) (by decide)) 125 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq123 : prefixOK 123 15091 1485329127410268516121266206133012398079 :=
  advance seq122 124 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 14843 1464061479477709862154805293168526884863) 106 5 (by decide) (by decide) (by decide)) 116 3 (by decide) (by decide) (by decide)) 119 3 (by decide) (by decide) (by decide)) 121 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq124 : prefixOK 124 15329 1485993741408160974057718109663152570367 :=
  advance seq123 119 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 15091 1485329127410268516121266206133012398079) 106 3 (by decide) (by decide) (by decide)) 116 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq125 : prefixOK 125 15541 1485993822537799388664399805452157714431 :=
  advance seq124 106 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 15329 1485993741408160974057718109663152570367) (by decide)
private lemma seq126 : prefixOK 126 15773 1486076899287535945906456293393425235967 :=
  advance seq125 116 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 15541 1485993822537799388664399805452157714431) (by decide)
private lemma seq127 : prefixOK 127 16057 5576672376531943321329836024455483801731071 :=
  advance seq126 142 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 15773 1486076899287535945906456293393425235967) 121 5 (by decide) (by decide) (by decide)) 125 3 (by decide) (by decide) (by decide)) 127 11 (by decide) (by decide) (by decide)) 128 3 (by decide) (by decide) (by decide)) 129 17 (by decide) (by decide) (by decide)) 131 3 (by decide) (by decide) (by decide)) 132 7 (by decide) (by decide) (by decide)) 133 43 (by decide) (by decide) (by decide)) 134 3 (by decide) (by decide) (by decide)) 135 61 (by decide) (by decide) (by decide)) 136 5 (by decide) (by decide) (by decide)) 137 3 (by decide) (by decide) (by decide)) 138 11 (by decide) (by decide) (by decide)) 139 7 (by decide) (by decide) (by decide)) 140 3 (by decide) (by decide) (by decide)) 141 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq128 : prefixOK 128 16319 5579394635467310829037543021314937947422719 :=
  advance seq127 131 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 16057 5576672376531943321329836024455483801731071) 121 3 (by decide) (by decide) (by decide)) 125 23 (by decide) (by decide) (by decide)) 127 3 (by decide) (by decide) (by decide)) 128 11 (by decide) (by decide) (by decide)) 129 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq129 : prefixOK 129 16561 5579397293923302398869288828929058508111871 :=
  advance seq128 121 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 16319 5579394635467310829037543021314937947422719) (by decide)
private lemma seq130 : prefixOK 130 16811 5579439829219167516177221750754987479138303 :=
  advance seq129 125 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 16561 5579397293923302398869288828929058508111871) (by decide)
private lemma seq131 : prefixOK 131 17077 5590328864960637547008049738192804061904895 :=
  advance seq130 133 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 16811 5579439829219167516177221750754987479138303) 127 5 (by decide) (by decide) (by decide)) 128 3 (by decide) (by decide) (by decide)) 129 13 (by decide) (by decide) (by decide)) 132 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq132 : prefixOK 132 17333 5590669147327558485471513112800235830116351 :=
  advance seq131 128 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 17077 5590328864960637547008049738192804061904895) 127 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq133 : prefixOK 133 17597 5596113665198293500886927106519144121499647 :=
  advance seq132 132 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 17333 5590669147327558485471513112800235830116351) 127 43 (by decide) (by decide) (by decide)) 129 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq134 : prefixOK 134 17851 5596283806381753970118658793822860005605375 :=
  advance seq133 127 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 17597 5596113665198293500886927106519144121499647) (by decide)
private lemma seq135 : prefixOK 135 18119 5618061877864694031780314768698493171138559 :=
  advance seq134 134 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 17851 5596283806381753970118658793822860005605375) 129 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq136 : prefixOK 136 18397 6314960165318776004953305964718754468200447 :=
  advance seq135 139 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 18119 5618061877864694031780314768698493171138559) 129 17 (by decide) (by decide) (by decide)) 135 7 (by decide) (by decide) (by decide)) 136 53 (by decide) (by decide) (by decide)) 137 3 (by decide) (by decide) (by decide)) 138 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq137 : prefixOK 137 18671 6489184737182296498246553763723819792465919 :=
  advance seq136 137 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 18397 6314960165318776004953305964718754468200447) 129 5 (by decide) (by decide) (by decide)) 135 11 (by decide) (by decide) (by decide)) 136 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq138 : prefixOK 138 18947 6837633880909337484833049361733950440996863 :=
  advance seq137 138 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 18671 6489184737182296498246553763723819792465919) 129 23 (by decide) (by decide) (by decide)) 135 13 (by decide) (by decide) (by decide)) 136 19 (by decide) (by decide) (by decide)) (by decide)
private lemma seq139 : prefixOK 139 19219 6924746166841097731479673261236483103129599 :=
  advance seq138 136 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 18947 6837633880909337484833049361733950440996863) 129 5 (by decide) (by decide) (by decide)) 135 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq140 : prefixOK 140 19477 6925426731574939608406600010451346639552511 :=
  advance seq139 129 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 19219 6924746166841097731479673261236483103129599) (by decide)
private lemma seq141 : prefixOK 141 19759 9713019881391267501098564794532391827800063 :=
  advance seq140 141 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 19477 6925426731574939608406600010451346639552511) 135 7 (by decide) (by decide) (by decide)) 140 23 (by decide) (by decide) (by decide)) (by decide)
private lemma seq142 : prefixOK 142 20029 9756576024357147624421876744283658158866431 :=
  advance seq141 135 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 19759 9713019881391267501098564794532391827800063) (by decide)
private lemma seq143 : prefixOK 143 20323 188162537612602132756707622925470550206709759 :=
  advance seq142 147 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 20029 9756576024357147624421876744283658158866431) 140 23 (by decide) (by decide) (by decide)) 143 5 (by decide) (by decide) (by decide)) 144 11 (by decide) (by decide) (by decide)) 145 3 (by decide) (by decide) (by decide)) 146 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq144 : prefixOK 144 20611 210463282811132755898243341198118911712690175 :=
  advance seq143 144 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 20323 188162537612602132756707622925470550206709759) 140 11 (by decide) (by decide) (by decide)) 143 37 (by decide) (by decide) (by decide)) (by decide)
private lemma seq145 : prefixOK 145 20897 221613655410398067469011200334443092465680383 :=
  advance seq144 143 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 20611 210463282811132755898243341198118911712690175) 140 13 (by decide) (by decide) (by decide)) (by decide)
private lemma seq146 : prefixOK 146 21187 266215145807459313752082636879739815477641215 :=
  advance seq145 145 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 20897 221613655410398067469011200334443092465680383) 140 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq147 : prefixOK 147 21467 267608942382367477698428619271780338071764991 :=
  advance seq146 140 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 21187 266215145807459313752082636879739815477641215) (by decide)
private lemma seq148 : prefixOK 148 21767 1694856635088327358756714588721275474454511615 :=
  advance seq147 150 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 21467 267608942382367477698428619271780338071764991) 146 3 (by decide) (by decide) (by decide)) 148 7 (by decide) (by decide) (by decide)) 149 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq149 : prefixOK 149 22063 2051668558264817329021286081083649258550198271 :=
  advance seq148 148 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 21767 1694856635088327358756714588721275474454511615) 146 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq150 : prefixOK 150 22367 7760659329088656853254429958881629804081184767 :=
  advance seq149 152 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 22063 2051668558264817329021286081083649258550198271) 146 5 (by decide) (by decide) (by decide)) 149 59 (by decide) (by decide) (by decide)) 151 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq151 : prefixOK 151 22669 10615154714500576615371001897780620076846678015 :=
  advance seq150 151 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 22367 7760659329088656853254429958881629804081184767) 146 3 (by decide) (by decide) (by decide)) 149 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq152 : prefixOK 152 22961 10704357695294699107937144770871213522870599679 :=
  advance seq151 146 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 22669 10615154714500576615371001897780620076846678015) (by decide)
private lemma seq153 : prefixOK 153 23269 33540320778590057204869720282063135704994545663 :=
  advance seq152 154 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 22961 10704357695294699107937144770871213522870599679) 149 3 (by decide) (by decide) (by decide)) 153 53 (by decide) (by decide) (by decide)) (by decide)
private lemma seq154 : prefixOK 154 23567 34253944624943037145398863266787883273185918975 :=
  advance seq153 149 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 23269 33540320778590057204869720282063135704994545663) (by decide)
private lemma seq155 : prefixOK 155 23873 45671926166590716193865151022383844364247891967 :=
  advance seq154 153 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 23567 34253944624943037145398863266787883273185918975) (by decide)
private lemma seq156 : prefixOK 156 24197 5891678475490202389008604481887515922987978063871 :=
  advance seq155 162 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 23873 45671926166590716193865151022383844364247891967) 155 3 (by decide) (by decide) (by decide)) 156 5 (by decide) (by decide) (by decide)) 157 19 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) 159 17 (by decide) (by decide) (by decide)) 160 13 (by decide) (by decide) (by decide)) 161 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq157 : prefixOK 157 24509 5983022327823383821396334783932283611716473847807 :=
  advance seq156 156 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 24197 5891678475490202389008604481887515922987978063871) 155 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq158 : prefixOK 158 24841 99519127117001170586432164077774396869696156598271 :=
  advance seq157 166 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 24509 5983022327823383821396334783932283611716473847807) 155 3 (by decide) (by decide) (by decide)) 157 103 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) 159 11 (by decide) (by decide) (by decide)) 160 7 (by decide) (by decide) (by decide)) 161 3 (by decide) (by decide) (by decide)) 163 5 (by decide) (by decide) (by decide)) 164 3 (by decide) (by decide) (by decide)) 165 59 (by decide) (by decide) (by decide)) (by decide)
private lemma seq159 : prefixOK 159 25163 102442130391662976422839533743206962909008021684223 :=
  advance seq158 161 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 24841 99519127117001170586432164077774396869696156598271) 155 7 (by decide) (by decide) (by decide)) 157 3 (by decide) (by decide) (by decide)) 158 11 (by decide) (by decide) (by decide)) 159 139 (by decide) (by decide) (by decide)) 160 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq160 : prefixOK 160 25523 1532597982996280521334769866684052390581648130205286399 :=
  advance seq159 180 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 25163 102442130391662976422839533743206962909008021684223) 155 3 (by decide) (by decide) (by decide)) 157 73 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) 159 83 (by decide) (by decide) (by decide)) 160 17 (by decide) (by decide) (by decide)) 163 71 (by decide) (by decide) (by decide)) 164 3 (by decide) (by decide) (by decide)) 165 13 (by decide) (by decide) (by decide)) 167 3 (by decide) (by decide) (by decide)) 168 43 (by decide) (by decide) (by decide)) 169 7 (by decide) (by decide) (by decide)) 170 3 (by decide) (by decide) (by decide)) 171 5 (by decide) (by decide) (by decide)) 172 23 (by decide) (by decide) (by decide)) 173 3 (by decide) (by decide) (by decide)) 174 97 (by decide) (by decide) (by decide)) 175 31 (by decide) (by decide) (by decide)) 176 3 (by decide) (by decide) (by decide)) 177 17 (by decide) (by decide) (by decide)) 178 13 (by decide) (by decide) (by decide)) 179 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq161 : prefixOK 161 25841 1532598713747099186786228968526468748723157958171557887 :=
  advance seq160 159 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 25523 1532597982996280521334769866684052390581648130205286399) 155 3 (by decide) (by decide) (by decide)) 157 7 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq162 : prefixOK 162 26161 1532600175248736517689147172211301465006177614104100863 :=
  advance seq161 160 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (startMask 25841 1532598713747099186786228968526468748723157958171557887) 155 3 (by decide) (by decide) (by decide)) 157 5 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq163 : prefixOK 163 26489 1532623559274933812135838431168624925534492109024788479 :=
  advance seq162 164 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 26161 1532600175248736517689147172211301465006177614104100863) 155 103 (by decide) (by decide) (by decide)) 157 3 (by decide) (by decide) (by decide)) 158 11 (by decide) (by decide) (by decide)) 163 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq164 : prefixOK 164 26833 1538609869981441190488800724243430820783002808720818175 :=
  advance seq163 172 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 26489 1532623559274933812135838431168624925534492109024788479) 155 3 (by decide) (by decide) (by decide)) 157 7 (by decide) (by decide) (by decide)) 158 3 (by decide) (by decide) (by decide)) 163 5 (by decide) (by decide) (by decide)) 165 13 (by decide) (by decide) (by decide)) 167 3 (by decide) (by decide) (by decide)) 168 5 (by decide) (by decide) (by decide)) 169 139 (by decide) (by decide) (by decide)) 170 3 (by decide) (by decide) (by decide)) 171 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq165 : prefixOK 165 27143 1538609915653367357079516918108581843166847172968710143 :=
  advance seq164 155 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 26833 1538609869981441190488800724243430820783002808720818175) (by decide)
private lemma seq166 : prefixOK 166 27457 1538610098341072023442381693569185932702224629960278015 :=
  advance seq165 157 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 27143 1538609915653367357079516918108581843166847172968710143) (by decide)
private lemma seq167 : prefixOK 167 27773 1538610463716481356168111244490394111772979543943413759 :=
  advance seq166 158 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 27457 1538610098341072023442381693569185932702224629960278015) (by decide)
private lemma seq168 : prefixOK 168 28099 1538622155729580003391456873969055842037136791403757567 :=
  advance seq167 163 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 27773 1538610463716481356168111244490394111772979543943413759) (by decide)
private lemma seq169 : prefixOK 169 28429 1538668923781974592284839391883702763093765781245132799 :=
  advance seq168 165 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 28099 1538622155729580003391456873969055842037136791403757567) (by decide)
private lemma seq170 : prefixOK 170 28771 1541662079135228281461320538421105710718021131093147647 :=
  advance seq169 171 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 28429 1538668923781974592284839391883702763093765781245132799) 167 7 (by decide) (by decide) (by decide)) 168 5 (by decide) (by decide) (by decide)) 169 3 (by decide) (by decide) (by decide)) 170 13 (by decide) (by decide) (by decide)) (by decide)
private lemma seq171 : prefixOK 171 29123 1637443050439346335108717227618000034694192326229622783 :=
  advance seq170 176 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 28771 1541662079135228281461320538421105710718021131093147647) 167 5 (by decide) (by decide) (by decide)) 168 13 (by decide) (by decide) (by decide)) 169 3 (by decide) (by decide) (by decide)) 170 43 (by decide) (by decide) (by decide)) 173 11 (by decide) (by decide) (by decide)) 174 37 (by decide) (by decide) (by decide)) 175 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq172 : prefixOK 172 29473 1685333536091405361932415572216447196682277923797860351 :=
  advance seq171 175 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (startMask 29123 1637443050439346335108717227618000034694192326229622783) 167 3 (by decide) (by decide) (by decide)) 168 89 (by decide) (by decide) (by decide)) 169 17 (by decide) (by decide) (by decide)) 170 3 (by decide) (by decide) (by decide)) 173 3 (by decide) (by decide) (by decide)) 174 13 (by decide) (by decide) (by decide)) (by decide)
private lemma seq173 : prefixOK 173 29819 1697306157504420118638340158366058987179299323189919743 :=
  advance seq172 173 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (startMask 29473 1685333536091405361932415572216447196682277923797860351) 167 41 (by decide) (by decide) (by decide)) 168 13 (by decide) (by decide) (by decide)) 169 3 (by decide) (by decide) (by decide)) 170 7 (by decide) (by decide) (by decide)) (by decide)
private lemma seq174 : prefixOK 174 30181 4762297239236197835355034212666677354416777567557124095 :=
  advance seq173 181 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (addMask (addMask (addMask (startMask 29819 1697306157504420118638340158366058987179299323189919743) 167 3 (by decide) (by decide) (by decide)) 168 5 (by decide) (by decide) (by decide)) 169 53 (by decide) (by decide) (by decide)) 170 3 (by decide) (by decide) (by decide)) 174 97 (by decide) (by decide) (by decide)) 177 11 (by decide) (by decide) (by decide)) 178 5 (by decide) (by decide) (by decide)) 179 3 (by decide) (by decide) (by decide)) (by decide)
private lemma seq175 : prefixOK 175 30517 4762671383655354546502094355983852722869809486288125951 :=
  advance seq174 168 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (startMask 30181 4762297239236197835355034212666677354416777567557124095) 167 5 (by decide) (by decide) (by decide)) (by decide)
private lemma seq176 : prefixOK 176 30851 4762858455864932902075624427642440407096325445653626879 :=
  advance seq175 167 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 30517 4762671383655354546502094355983852722869809486288125951) (by decide)
private lemma seq177 : prefixOK 177 31189 4763606744703246324369744714276791144002389283115630591 :=
  advance seq176 169 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 30851 4762858455864932902075624427642440407096325445653626879) (by decide)
private lemma seq178 : prefixOK 178 31543 4955168687311482431664538092670579791954731673388580863 :=
  advance seq177 177 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (startMask 31189 4763606744703246324369744714276791144002389283115630591) 170 41 (by decide) (by decide) (by decide)) 174 11 (by decide) (by decide) (by decide)) (by decide)
private lemma seq179 : prefixOK 179 31883 4956665264988109276252778665939281265766859348312588287 :=
  advance seq178 170 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (startMask 31543 4955168687311482431664538092670579791954731673388580863) (by decide)
private lemma seq180 : prefixOK 180 32251 29476593918842331009986331100344228203666685303250223103 :=
  advance seq179 184 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (addMask (addMask (addMask (addMask (addMask (startMask 31883 4956665264988109276252778665939281265766859348312588287) 174 167 (by decide) (by decide) (by decide)) 178 103 (by decide) (by decide) (by decide)) 179 3 (by decide) (by decide) (by decide)) 182 3 (by decide) (by decide) (by decide)) 183 7 (by decide) (by decide) (by decide)) (by decide)

private lemma laterPrime (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 150) :
    ∃ n : ℕ, 155 ≤ n ∧ Nat.Prime (a n + (q+q)) := by
  interval_cases q
  · exact ⟨176, by decide, by rw [seq176.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨163, by decide, by rw [seq163.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨175, by decide, by rw [seq175.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨166, by decide, by rw [seq166.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨160, by decide, by rw [seq160.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨168, by decide, by rw [seq168.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨163, by decide, by rw [seq163.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨161, by decide, by rw [seq161.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨160, by decide, by rw [seq160.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨161, by decide, by rw [seq161.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨165, by decide, by rw [seq165.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨160, by decide, by rw [seq160.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨160, by decide, by rw [seq160.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨166, by decide, by rw [seq166.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨163, by decide, by rw [seq163.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨171, by decide, by rw [seq171.1]; norm_num⟩
  · exact ⟨174, by decide, by rw [seq174.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨179, by decide, by rw [seq179.1]; norm_num⟩
  · exact ⟨168, by decide, by rw [seq168.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨161, by decide, by rw [seq161.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨168, by decide, by rw [seq168.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨168, by decide, by rw [seq168.1]; norm_num⟩
  · exact ⟨168, by decide, by rw [seq168.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨161, by decide, by rw [seq161.1]; norm_num⟩
  · exact ⟨169, by decide, by rw [seq169.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨164, by decide, by rw [seq164.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨166, by decide, by rw [seq166.1]; norm_num⟩
  · exact ⟨156, by decide, by rw [seq156.1]; norm_num⟩
  · exact ⟨158, by decide, by rw [seq158.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩
  · exact ⟨166, by decide, by rw [seq166.1]; norm_num⟩
  · exact ⟨159, by decide, by rw [seq159.1]; norm_num⟩
  · exact ⟨155, by decide, by rw [seq155.1]; norm_num⟩
  · exact ⟨162, by decide, by rw [seq162.1]; norm_num⟩
  · exact ⟨157, by decide, by rw [seq157.1]; norm_num⟩

theorem OMA.solution : OMA.R_oeis_a084758_R1_H2_R1.H1 := by
  intro e he hu hev
  obtain ⟨q, rfl⟩ := hev
  obtain ⟨k, hk, hp⟩ := laterPrime q (by omega) (by omega)
  let s := (Finset.range 155).filter (fun i => 1 ≤ i ∧ a (i+1) - a i < q+q)
  refine ⟨155, by decide, insert k s, ?_, ?_⟩
  · have hks : k ∉ s := fun h => (Nat.not_lt_of_le hk)
        (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have sub : Finset.range (q-1) ⊆ s.image (fun i => (a (i+1)-a i)/2-1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have bit : (2^151-1 : ℕ).testBit (j+1) = true := by
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
        omega
      have bits : (45671926166590716193865151022383844364247891967 : ℕ).testBit (j+1) = true := by
        conv => lhs; rw [← show (45671926166590716193865151022383844364247891967 : ℕ) ||| (2^151-1) = 45671926166590716193865151022383844364247891967 by decide]
        rw [Nat.testBit_or, bit, Bool.or_true]
      rcases (seq155.2 (j+1)).mp bits with hz | ⟨i, hi, hg⟩
      · omega
      have hpos : 1 ≤ i := by
        by_contra h
        have : i = 0 := by omega
        subst i
        change a 1 - a 0 = 2*(j+1) at hg
        rw [firstGap.1, show a 0 = 2 by rw [a]] at hg
        omega
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, hpos, by omega⟩, by omega⟩
    have hh := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_range] at hh
    rw [Finset.card_insert_of_notMem hks]
    omega
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact ⟨by omega, Or.inr ⟨hk,hp⟩⟩
    obtain ⟨hr, hpos, hlt⟩ := Finset.mem_filter.mp hs
    exact ⟨hpos, Or.inl ⟨Finset.mem_range.mp hr,hlt⟩⟩
