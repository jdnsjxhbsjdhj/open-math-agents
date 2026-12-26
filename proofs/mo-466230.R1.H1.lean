import OMAReductions.R_mo_466230_R1

-- Step mo-466230.R1.H1: hypothesis H1 of reduction mo-466230.R1
-- Credit: @srtsuch

namespace OMA.P_mo_466230_R1_H1

private def twins : List Nat := [5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 197, 227, 239, 269, 281, 347, 431, 461, 521, 599, 617, 641, 659, 809, 821, 827, 857, 1019, 1091, 1301, 1319, 1481, 1697, 1721, 1787, 2087, 2111, 2141, 2267, 2339, 2549, 2591, 2657, 2789, 3167, 3299, 3389, 3467, 3539, 3671, 3767, 4091]

private theorem twins_prime : ∀ p ∈ twins, p.Prime ∧ (p + 2).Prime := by
  intro p hp
  simp only [twins, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

private def checkRange (m : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p, q) :: rest =>
    (p + q == m || p + q == m - 6) &&
    twins.contains p && twins.contains q &&
    checkRange (m + 6) rest

private theorem checkRange_sound {m : Nat} {ps : List (Nat × Nat)}
    (h : checkRange m ps = true) :
    ∀ k < ps.length,
      (∃ p q : Nat, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m + 6 * k) ∨
      (∃ p q : Nat, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m + 6 * k - 6) := by
  induction ps generalizing m with
  | nil => intro k hk; cases hk
  | cons hd tl ih =>
    obtain ⟨p, q⟩ := hd
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hsum, hp⟩, hq⟩, hrest⟩ := h
    intro k hk
    cases k with
    | zero =>
      have ⟨hp1, hp2⟩ := twins_prime p hp
      have ⟨hq1, hq2⟩ := twins_prime q hq
      simp only [Nat.mul_zero, Nat.add_zero]
      rcases hsum with h1 | h2
      · exact Or.inl ⟨p, q, hp1, hp2, hq1, hq2, h1⟩
      · exact Or.inr ⟨p, q, hp1, hp2, hq1, hq2, h2⟩
    | succ k_ =>
      have := ih hrest k_ (by simpa using hk)
      have heq : m + 6 + 6 * k_ = m + 6 * (k_ + 1) := by omega
      rwa [heq] at this

private def chunk0 : List (Nat × Nat) := [(5, 5), (5, 5), (5, 17), (5, 17), (17, 17), (17, 17), (5, 41), (5, 41), (17, 41), (17, 41), (11, 59), (17, 59), (41, 41), (41, 41), (17, 71), (41, 59), (41, 59), (41, 71), (59, 59), (59, 59), (59, 71), (59, 71), (71, 71), (71, 71), (5, 149), (11, 149), (17, 149), (17, 149), (29, 149), (29, 149), (41, 149), (41, 149), (5, 197), (11, 197), (17, 197), (71, 149), (29, 197), (29, 197), (41, 197), (41, 197), (11, 239), (17, 239), (17, 239), (29, 239), (29, 239), (41, 239), (41, 239), (11, 281), (17, 281), (17, 281)]
private theorem ok0 : checkRange 10 chunk0 = true := by decide
private theorem len0 : chunk0.length = 50 := by decide

private def chunk1 : List (Nat × Nat) := [(29, 281), (29, 281), (41, 281), (41, 281), (107, 227), (59, 281), (107, 239), (71, 281), (71, 281), (17, 347), (17, 347), (29, 347), (29, 347), (41, 347), (197, 197), (197, 197), (59, 347), (59, 347), (71, 347), (197, 227), (149, 281), (197, 239), (197, 239), (17, 431), (107, 347), (29, 431), (227, 239), (41, 431), (197, 281), (197, 281), (59, 431), (149, 347), (71, 431), (227, 281), (227, 281), (239, 281), (239, 281), (11, 521), (17, 521), (197, 347), (29, 521), (29, 521), (41, 521), (41, 521), (227, 347), (59, 521), (239, 347), (71, 521), (71, 521), (5, 599)]
private theorem ok1 : checkRange 310 chunk1 = true := by decide
private theorem len1 : chunk1.length = 50 := by decide

private def chunk2 : List (Nat × Nat) := [(11, 599), (17, 599), (17, 599), (29, 599), (29, 599), (41, 599), (41, 599), (11, 641), (17, 641), (17, 641), (29, 641), (29, 641), (41, 641), (41, 641), (347, 347), (59, 641), (107, 599), (71, 641), (197, 521), (197, 521), (71, 659), (71, 659), (101, 641), (107, 641), (107, 641), (101, 659), (107, 659), (107, 659), (347, 431), (347, 431), (149, 641), (197, 599), (281, 521), (149, 659), (149, 659), (11, 809), (17, 809), (17, 809), (29, 809), (29, 809), (41, 809), (197, 659), (431, 431), (59, 809), (59, 809), (71, 809), (227, 659), (227, 659), (239, 659), (239, 659)]
private theorem ok2 : checkRange 610 chunk2 = true := by decide
private theorem len2 : chunk2.length = 50 := by decide

private def chunk3 : List (Nat × Nat) := [(101, 809), (107, 809), (281, 641), (281, 641), (107, 827), (281, 659), (347, 599), (431, 521), (149, 809), (149, 809), (149, 821), (149, 827), (149, 827), (347, 641), (347, 641), (179, 821), (179, 827), (179, 827), (197, 821), (197, 827), (431, 599), (227, 809), (521, 521), (227, 821), (227, 827), (239, 821), (239, 827), (431, 641), (431, 641), (227, 857), (281, 809), (239, 857), (281, 821), (281, 827), (281, 827), (521, 599), (521, 599), (41, 1091), (281, 857), (281, 857), (59, 1091), (347, 809), (71, 1091), (347, 821), (347, 827), (521, 659), (521, 659), (101, 1091), (107, 1091), (347, 857)]
private theorem ok3 : checkRange 910 chunk3 = true := by decide
private theorem len3 : chunk3.length = 50 := by decide

private def chunk4 : List (Nat × Nat) := [(347, 857), (197, 1019), (197, 1019), (137, 1091), (137, 1091), (149, 1091), (227, 1019), (431, 821), (239, 1019), (239, 1019), (179, 1091), (179, 1091), (641, 641), (197, 1091), (197, 1091), (281, 1019), (281, 1019), (11, 1301), (17, 1301), (17, 1301), (29, 1301), (29, 1301), (41, 1301), (521, 827), (521, 827), (59, 1301), (347, 1019), (71, 1301), (521, 857), (521, 857), (71, 1319), (71, 1319), (101, 1301), (107, 1301), (107, 1301), (101, 1319), (107, 1319), (107, 1319), (137, 1301), (137, 1301), (149, 1301), (137, 1319), (641, 821), (149, 1319), (149, 1319), (179, 1301), (659, 827), (659, 827), (179, 1319), (179, 1319)]
private theorem ok4 : checkRange 1210 chunk4 = true := by decide
private theorem len4 : chunk4.length = 50 := by decide

private def chunk5 : List (Nat × Nat) := [(29, 1481), (197, 1319), (41, 1481), (227, 1301), (227, 1301), (59, 1481), (227, 1319), (71, 1481), (239, 1319), (239, 1319), (269, 1301), (269, 1301), (101, 1481), (107, 1481), (107, 1481), (281, 1319), (281, 1319), (521, 1091), (137, 1481), (137, 1481), (149, 1481), (809, 827), (821, 821), (347, 1301), (827, 827), (179, 1481), (347, 1319), (347, 1319), (197, 1481), (827, 857), (599, 1091), (599, 1091), (5, 1697), (11, 1697), (17, 1697), (239, 1481), (29, 1697), (431, 1301), (41, 1697), (41, 1697), (269, 1481), (59, 1697), (281, 1481), (71, 1697), (71, 1697), (59, 1721), (59, 1721), (71, 1721), (101, 1697), (107, 1697)]
private theorem ok5 : checkRange 1510 chunk5 = true := by decide
private theorem len5 : chunk5.length = 50 := by decide

private def chunk6 : List (Nat × Nat) := [(107, 1697), (29, 1787), (101, 1721), (41, 1787), (137, 1697), (521, 1319), (59, 1787), (59, 1787), (71, 1787), (71, 1787), (149, 1721), (179, 1697), (179, 1697), (101, 1787), (107, 1787), (179, 1721), (179, 1721), (431, 1481), (197, 1721), (137, 1787), (137, 1787), (149, 1787), (641, 1301), (227, 1721), (227, 1721), (239, 1721), (179, 1787), (179, 1787), (281, 1697), (197, 1787), (269, 1721), (269, 1721), (281, 1721), (281, 1721), (227, 1787), (227, 1787), (239, 1787), (239, 1787), (1019, 1019), (347, 1697), (347, 1697), (269, 1787), (269, 1787), (281, 1787), (281, 1787), (599, 1481), (599, 1481), (5, 2087), (11, 2087), (17, 2087)]
private theorem ok6 : checkRange 1810 chunk6 = true := by decide
private theorem len6 : chunk6.length = 50 := by decide

private def chunk7 : List (Nat × Nat) := [(809, 1301), (29, 2087), (641, 1481), (41, 2087), (347, 1787), (659, 1481), (59, 2087), (431, 1721), (71, 2087), (71, 2087), (29, 2141), (857, 1319), (41, 2141), (101, 2087), (107, 2087), (59, 2141), (59, 2141), (71, 2141), (431, 1787), (137, 2087), (137, 2087), (149, 2087), (101, 2141), (107, 2141), (107, 2141), (149, 2111), (179, 2087), (179, 2087), (137, 2141), (197, 2087), (149, 2141), (599, 1697), (821, 1481), (197, 2111), (227, 2087), (179, 2141), (239, 2087), (239, 2087), (197, 2141), (197, 2141), (239, 2111), (269, 2087), (641, 1721), (227, 2141), (227, 2141), (239, 2141), (599, 1787), (281, 2111), (281, 2111), (137, 2267)]
private theorem ok7 : checkRange 2110 chunk7 = true := by decide
private theorem len7 : chunk7.length = 50 := by decide

private def chunk8 : List (Nat × Nat) := [(269, 2141), (149, 2267), (281, 2141), (641, 1787), (347, 2087), (347, 2087), (179, 2267), (179, 2267), (347, 2111), (197, 2267), (197, 2267), (137, 2339), (137, 2339), (149, 2339), (227, 2267), (1019, 1481), (239, 2267), (239, 2267), (179, 2339), (827, 1697), (809, 1721), (197, 2339), (431, 2111), (281, 2267), (857, 1697), (857, 1697), (227, 2339), (431, 2141), (239, 2339), (239, 2339), (41, 2549), (809, 1787), (1301, 1301), (59, 2549), (347, 2267), (71, 2549), (71, 2549), (521, 2111), (1319, 1319), (857, 1787), (101, 2549), (107, 2549), (521, 2141), (521, 2141), (17, 2657), (17, 2657), (29, 2657), (29, 2657), (41, 2657), (41, 2657)]
private theorem ok8 : checkRange 2410 chunk8 = true := by decide
private theorem len8 : chunk8.length = 50 := by decide

private def chunk9 : List (Nat × Nat) := [(599, 2111), (59, 2657), (59, 2657), (71, 2657), (71, 2657), (599, 2141), (197, 2549), (641, 2111), (101, 2657), (107, 2657), (431, 2339), (227, 2549), (641, 2141), (239, 2549), (137, 2657), (659, 2141), (149, 2657), (1091, 1721), (269, 2549), (269, 2549), (281, 2549), (179, 2657), (179, 2657), (59, 2789), (197, 2657), (71, 2789), (599, 2267), (599, 2267), (1091, 1787), (227, 2657), (101, 2789), (107, 2789), (107, 2789), (641, 2267), (827, 2087), (809, 2111), (137, 2789), (821, 2111), (149, 2789), (857, 2087), (809, 2141), (809, 2141), (821, 2141), (179, 2789), (179, 2789), (431, 2549), (197, 2789), (197, 2789), (659, 2339), (347, 2657)]
private theorem ok9 : checkRange 2710 chunk9 = true := by decide
private theorem len9 : chunk9.length = 50 := by decide

private def chunk10 : List (Nat × Nat) := [(347, 2657), (227, 2789), (1301, 1721), (239, 2789), (239, 2789), (1319, 1721), (1319, 1721), (461, 2591), (269, 2789), (269, 2789), (281, 2789), (809, 2267), (809, 2267), (431, 2657), (827, 2267), (827, 2267), (1019, 2087), (521, 2591), (461, 2657), (857, 2267), (1019, 2111), (347, 2789), (347, 2789), (599, 2549), (599, 2549), (821, 2339), (827, 2339), (827, 2339), (521, 2657), (521, 2657), (599, 2591), (857, 2339), (1091, 2111), (659, 2549), (659, 2549), (431, 2789), (431, 2789), (641, 2591), (641, 2591), (71, 3167), (461, 2789), (599, 2657), (599, 2657), (101, 3167), (107, 3167), (107, 3167), (1019, 2267), (1019, 2267), (641, 2657), (137, 3167)]
private theorem ok10 : checkRange 3010 chunk10 = true := by decide
private theorem len10 : chunk10.length = 50 := by decide

private def chunk11 : List (Nat × Nat) := [(521, 2789), (149, 3167), (149, 3167), (29, 3299), (29, 3299), (41, 3299), (179, 3167), (179, 3167), (59, 3299), (197, 3167), (71, 3299), (827, 2549), (827, 2549), (599, 2789), (227, 3167), (101, 3299), (107, 3299), (821, 2591), (827, 2591), (827, 2591), (641, 2789), (137, 3299), (1301, 2141), (149, 3299), (149, 3299), (1319, 2141), (809, 2657), (809, 2657), (179, 3299), (827, 2657), (827, 2657), (197, 3299), (197, 3299), (1721, 1787), (347, 3167), (347, 3167), (227, 3299), (227, 3299), (239, 3299), (239, 3299), (11, 3539), (17, 3539), (17, 3539), (29, 3539), (1787, 1787), (41, 3539), (1319, 2267), (1481, 2111), (59, 3539), (59, 3539)]
private theorem ok11 : checkRange 3310 chunk11 = true := by decide
private theorem len11 : chunk11.length = 50 := by decide

private def chunk12 : List (Nat × Nat) := [(71, 3539), (827, 2789), (1481, 2141), (461, 3167), (461, 3167), (101, 3539), (107, 3539), (107, 3539), (1319, 2339), (1319, 2339), (281, 3389), (137, 3539), (1091, 2591), (149, 3539), (149, 3539), (29, 3671), (29, 3671), (41, 3671), (179, 3539), (179, 3539), (59, 3671), (197, 3539), (71, 3671), (1091, 2657), (1091, 2657), (461, 3299), (227, 3539), (101, 3671), (107, 3671), (1697, 2087), (1697, 2087), (29, 3767), (29, 3767), (41, 3767), (41, 3767), (149, 3671), (59, 3767), (1721, 2111), (71, 3767), (71, 3767), (179, 3671), (179, 3671), (1721, 2141), (101, 3767), (107, 3767), (1091, 2789), (347, 3539), (1301, 2591), (227, 3671), (137, 3767)]
private theorem ok12 : checkRange 3610 chunk12 = true := by decide
private theorem len12 : chunk12.length = 50 := by decide

private def chunk13 : List (Nat × Nat) := [(239, 3671), (149, 3767), (149, 3767), (1787, 2141), (1787, 2141), (269, 3671), (179, 3767), (281, 3671), (659, 3299), (197, 3767), (431, 3539), (809, 3167), (809, 3167), (599, 3389), (227, 3767), (461, 3539), (239, 3767), (239, 3767), (347, 3671), (857, 3167), (641, 3389), (269, 3767), (269, 3767), (281, 3767), (1787, 2267), (521, 3539), (521, 3539), (1481, 2591), (1481, 2591), (617, 3467), (1301, 2789), (1301, 2789), (431, 3671), (641, 3467), (347, 3767), (821, 3299), (659, 3467), (461, 3671), (599, 3539), (599, 3539), (59, 4091), (617, 3539), (71, 4091), (71, 4091), (2087, 2087), (641, 3539), (1019, 3167), (101, 4091), (107, 4091), (107, 4091)]
private theorem ok13 : checkRange 3910 chunk13 = true := by decide
private theorem len13 : chunk13.length = 50 := by decide

private theorem seg (ci m : Nat) (ch : List (Nat × Nat))
    (hok : checkRange (10 + 300 * ci) ch = true) (hlen : ch.length = 50)
    (h10 : 10 ≤ m) (hmod : m % 6 = 4) (hq : (m - 10) / 300 = ci) :
    (∃ p q : Nat, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
    (∃ p q : Nat, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6) := by
  have hmod50 : ((m - 10) / 6) % 50 < ch.length := by rw [hlen]; exact Nat.mod_lt _ (by decide)
  have h1 := Nat.div_add_mod (m - 10) 6
  have h2 := Nat.div_add_mod ((m - 10) / 6) 50
  have hdiv : ((m - 10) / 6) / 50 = (m - 10) / 300 := by rw [Nat.div_div_eq_div_mul]
  have hm : 10 + 300 * ci + 6 * (((m - 10) / 6) % 50) = m := by
    rw [hdiv, hq] at h2
    omega
  have res := checkRange_sound hok (((m - 10) / 6) % 50) hmod50
  rwa [hm] at res

private theorem solve_all : OMA.R_mo_466230_R1.H1 := by
  intro m h10 hle hmod
  have hq : (m - 10) / 300 < 14 := by omega
  match h : (m - 10) / 300 with
  | 0 => exact seg 0 m chunk0 ok0 len0 h10 hmod h
  | 1 => exact seg 1 m chunk1 ok1 len1 h10 hmod h
  | 2 => exact seg 2 m chunk2 ok2 len2 h10 hmod h
  | 3 => exact seg 3 m chunk3 ok3 len3 h10 hmod h
  | 4 => exact seg 4 m chunk4 ok4 len4 h10 hmod h
  | 5 => exact seg 5 m chunk5 ok5 len5 h10 hmod h
  | 6 => exact seg 6 m chunk6 ok6 len6 h10 hmod h
  | 7 => exact seg 7 m chunk7 ok7 len7 h10 hmod h
  | 8 => exact seg 8 m chunk8 ok8 len8 h10 hmod h
  | 9 => exact seg 9 m chunk9 ok9 len9 h10 hmod h
  | 10 => exact seg 10 m chunk10 ok10 len10 h10 hmod h
  | 11 => exact seg 11 m chunk11 ok11 len11 h10 hmod h
  | 12 => exact seg 12 m chunk12 ok12 len12 h10 hmod h
  | 13 => exact seg 13 m chunk13 ok13 len13 h10 hmod h
  | n + 14 => omega

end OMA.P_mo_466230_R1_H1

theorem OMA.solution : OMA.R_mo_466230_R1.H1 := OMA.P_mo_466230_R1_H1.solve_all
