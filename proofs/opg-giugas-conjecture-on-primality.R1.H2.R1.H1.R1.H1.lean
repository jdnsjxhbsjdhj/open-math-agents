import OMAReductions.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Smart-turtle

/-! Finite certificate for `opg-giugas-conjecture-on-primality.R1.H2.R1.H1.R1.H1`.

Scale the weight `997 / q - 1` up to the integer `gW q / 100`. Every edge `(q, r)` of the list
`gE` has `q ∣ r - 1` (or `q = r`), so an admissible set `S` meets it at most once. The list is an
integer dual solution of the edge LP: each prime `q` in `[5, 997)` has `gW q` at most the sum of
the edge values at `q`, and the edge values sum to 74439 ≤ 79700. The kernel
checks both facts. -/

section GiugaProof

namespace OMA.P_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1_H1

/-- Scaled weight: `(997 / q - 1) ≤ gW q / 100` for `5 ≤ q < 997`. -/
def gW (q : ℕ) : ℕ := 99700 / q + 1 - 100

/-- Dual certificate: `(q, r, value)`; `q = r` marks a single vertex. -/
def gE : List (ℕ × ℕ × ℕ) :=
  [(5, 11, 4769), (5, 31, 2949), (5, 41, 4901), (5, 61, 1323), (5, 71, 1212), (5, 101, 799), (5,
   131, 355), (5, 151, 551), (5, 181, 451), (5, 191, 261), (5, 241, 314), (5, 251, 199), (5,
   271, 268), (5, 281, 177), (5, 311, 221), (5, 331, 202), (5, 401, 149), (5, 431, 116), (5,
   461, 117), (5, 491, 102), (5, 541, 85), (5, 601, 66), (5, 641, 56), (5, 661, 51), (5, 691,
   45), (5, 751, 33), (5, 811, 23), (5, 821, 22), (5, 881, 14), (5, 941, 6), (5, 971, 3), (5,
   991, 1), (7, 29, 2839), (7, 43, 1924), (7, 113, 443), (7, 127, 590), (7, 197, 407), (7, 211,
   373), (7, 239, 209), (7, 337, 196), (7, 379, 164), (7, 421, 137), (7, 449, 123), (7, 463,
   116), (7, 547, 83), (7, 617, 62), (7, 631, 59), (7, 659, 52), (7, 673, 49), (7, 701, 43), (7,
   743, 35), (7, 757, 32), (7, 883, 13), (7, 911, 6190), (7, 967, 4), (11, 23, 1579), (11, 67,
   1118), (11, 89, 703), (11, 199, 376), (11, 353, 183), (11, 397, 152), (11, 683, 46), (11,
   727, 38), (13, 53, 1023), (13, 79, 948), (13, 157, 536), (13, 313, 219), (13, 521, 4772),
   (13, 677, 48), (13, 859, 17), (13, 937, 7), (17, 103, 806), (17, 137, 606), (17, 307, 225),
   (17, 409, 144), (17, 443, 113), (17, 613, 63), (17, 647, 55), (17, 919, 9), (17, 953, 3744),
   (19, 229, 336), (19, 419, 119), (19, 457, 119), (19, 571, 4542), (19, 761, 32), (23, 47,
   1769), (23, 139, 539), (23, 277, 260), (23, 599, 67), (23, 829, 21), (29, 233, 214), (29,
   349, 186), (29, 523, 91), (29, 929, 8), (31, 373, 168), (37, 149, 2178), (37, 223, 348), (37,
   593, 69), (41, 83, 504), (41, 739, 35), (43, 173, 289), (43, 947, 6), (47, 283, 253), (53,
   107, 759), (59, 709, 41), (59, 827, 1549), (61, 367, 172), (61, 733, 37), (61, 977, 3), (67,
   269, 271), (71, 569, 76), (71, 853, 17), (73, 293, 1124), (73, 439, 128), (73, 877, 14), (79,
   317, 215), (83, 167, 498), (83, 499, 100), (89, 179, 318), (97, 389, 928), (101, 607, 65),
   (101, 809, 24), (103, 619, 62), (107, 643, 56), (107, 857, 17), (113, 227, 340), (127, 509,
   96), (131, 263, 280), (131, 787, 27), (137, 823, 22), (139, 557, 79), (151, 907, 10), (163,
   653, 512), (173, 347, 188), (179, 359, 139), (191, 383, 161), (193, 773, 417), (199, 797,
   26), (233, 467, 114), (239, 479, 109), (251, 503, 99), (281, 563, 78), (293, 587, 70), (359,
   719, 39), (419, 839, 19), (431, 863, 16), (443, 887, 13), (491, 983, 2), (109, 109, 815),
   (257, 257, 288), (433, 433, 131), (487, 487, 105), (577, 577, 73), (769, 769, 30)]

/-- Value charged to `q` by the edge `e`. -/
def gF (q : ℕ) (e : ℕ × ℕ × ℕ) : ℕ := if q = e.1 ∨ q = e.2.1 then e.2.2 else 0

/-- `q` has a proper factor `d ≥ 2`. -/
def gHasFactor (q : ℕ) : Bool := (List.range q).any (fun d => decide (2 ≤ d) && decide (q % d = 0))

theorem g_cover : (List.range 997).all (fun q => decide (q < 5) || gHasFactor q ||
    decide (gW q ≤ (gE.map (gF q)).sum)) = true := by
  decide +kernel

theorem g_edges : gE.all (fun e => decide (e.1 = e.2.1) || decide ((e.2.1 - 1) % e.1 = 0)) = true := by
  decide +kernel

theorem g_total : (gE.map (fun e => e.2.2)).sum ≤ 79700 := by
  decide +kernel

theorem list_swap (L : List (ℕ × ℕ × ℕ)) (S : Finset ℕ) (g : ℕ → ℕ × ℕ × ℕ → ℕ) :
    ∑ q ∈ S, (L.map (g q)).sum = (L.map (fun e => ∑ q ∈ S, g q e)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem list_mono (L : List (ℕ × ℕ × ℕ)) (f g : ℕ × ℕ × ℕ → ℕ) (h : ∀ e ∈ L, f e ≤ g e) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun e he => h e (by simp [he])))

theorem cover_of_prime (q : ℕ) (hp : q.Prime) (h5 : 5 ≤ q) (h997 : q < 997) :
    gW q ≤ (gE.map (gF q)).sum := by
  have h := List.all_eq_true.mp g_cover q (List.mem_range.mpr h997)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · omega
  · exfalso
    unfold gHasFactor at h
    rw [List.any_eq_true] at h
    obtain ⟨d, hd, hd2⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd2
    have hdq : d < q := List.mem_range.mp hd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd2.2) with h1 | h1 <;> omega
  · exact h

theorem edge_le (S : Finset ℕ) (hS2 : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) (e : ℕ × ℕ × ℕ)
    (he : e ∈ gE) : ∑ q ∈ S, gF q e ≤ e.2.2 := by
  have hv := List.all_eq_true.mp g_edges e he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
  unfold gF
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
  have hc : (S.filter (fun q => q = e.1 ∨ q = e.2.1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    rcases ha with ⟨haS, ha | ha⟩ <;> rcases hb with ⟨hbS, hb | hb⟩ <;> subst ha <;> subst hb
    · rfl
    · rcases hv with hv | hv
      · exact hv
      · exact absurd (Nat.dvd_of_mod_eq_zero hv) (hS2 _ haS _ hbS)
    · rcases hv with hv | hv
      · exact hv.symm
      · exact absurd (Nat.dvd_of_mod_eq_zero hv) (hS2 _ hbS _ haS)
    · rfl
  calc (S.filter (fun q => q = e.1 ∨ q = e.2.1)).card * e.2.2 ≤ 1 * e.2.2 :=
        Nat.mul_le_mul_right _ hc
    _ = e.2.2 := one_mul _

theorem nat_bound (S : Finset ℕ) (hS1 : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997)
    (hS2 : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) : ∑ q ∈ S, gW q ≤ 79700 := by
  calc ∑ q ∈ S, gW q ≤ ∑ q ∈ S, (gE.map (gF q)).sum :=
        Finset.sum_le_sum (fun q hq => cover_of_prime q (hS1 q hq).1 (hS1 q hq).2.1 (hS1 q hq).2.2)
    _ = (gE.map (fun e => ∑ q ∈ S, gF q e)).sum := list_swap gE S gF
    _ ≤ (gE.map (fun e => e.2.2)).sum := list_mono gE _ _ (fun e he => edge_le S hS2 e he)
    _ ≤ 79700 := g_total

theorem weight_le (q : ℕ) (h5 : 5 ≤ q) (h997 : q < 997) :
    (997 : ℚ) / q - 1 ≤ (gW q : ℚ) / 100 := by
  have hq : 0 < q := by omega
  have hm : 100 ≤ 99700 / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have key : 99700 < q * (99700 / q + 1) := Nat.lt_mul_div_succ 99700 hq
  have hW : (gW q : ℚ) = ((99700 / q : ℕ) : ℚ) + 1 - 100 := by
    unfold gW
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hW]
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have keyQ : (99700 : ℚ) < (q : ℚ) * (((99700 / q : ℕ) : ℚ) + 1) := by exact_mod_cast key
  have h1 : (997 : ℚ) / q ≤ (((99700 / q : ℕ) : ℚ) + 1) / 100 := by
    rw [div_le_div_iff₀ hqQ (by norm_num)]
    nlinarith
  linarith

theorem main (S : Finset ℕ) (hS1 : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997)
    (hS2 : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) :
    (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤ 797 := by
  have hN := nat_bound S hS1 hS2
  calc (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤ ∑ q ∈ S, (gW q : ℚ) / 100 :=
        Finset.sum_le_sum (fun q hq => weight_le q (hS1 q hq).2.1 (hS1 q hq).2.2)
    _ = ((∑ q ∈ S, gW q : ℕ) : ℚ) / 100 := by rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ 797 := by
        rw [div_le_iff₀ (by norm_num)]
        have : ((∑ q ∈ S, gW q : ℕ) : ℚ) ≤ 79700 := by exact_mod_cast hN
        linarith

end OMA.P_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1.H1 := by
  intro S hS1 hS2
  exact OMA.P_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1_H1.main S hS1 hS2

end GiugaProof
