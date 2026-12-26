import OMAReductions.R_oeis_a057748_R2_H1_R1_H3_R1

-- Step oeis-a057748.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a057748.R2.H1.R1.H3.R1
-- Credit: @mattdax
-- H1 := ∀ k : ℕ, 500 ≤ k → k ≤ 800 → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367844 (via LTS Wiki)
-- Credit: @justinehler for the inverse sieve, stability lemmas and witness verifier.
-- The divisor lists, bounds, twins and sums below are for the 12k + 7 branch.
-- The chosen pairs use 52 odd twins and 86 even twins.
namespace OMA.TwinLuckySeven

open OMA.S_oeis_a057748

private def sieveStep (L i : ℕ) : ℕ :=
  i + i / (L - 1)

private def applySieve : List ℕ → ℕ → ℕ
  | [], i => i
  | L :: Ls, i => applySieve Ls (sieveStep L i)

private def generalStage (base : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => base i
  | k + 1, i => generalStage base k (sieveStep (generalStage base k (k + 1)) i)

private lemma luckyStage_eq (k i : ℕ) :
    luckyStage k i = generalStage (fun j => 2 * j + 1) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [luckyStage, generalStage, sieveStep]
    rw [ih, ih]

private lemma evenLuckyStage_eq (k i : ℕ) :
    evenLuckyStage k i = generalStage (fun j => 2 * j + 2) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [evenLuckyStage, generalStage, sieveStep]
    rw [ih, ih]

private lemma sieveStep_strictMono (L : ℕ) : StrictMono (sieveStep L) := by
  intro a b hab
  simp only [sieveStep]
  have hd : a / (L - 1) ≤ b / (L - 1) := Nat.div_le_div_right (Nat.le_of_lt hab)
  omega

private lemma sieveStep_le (L i : ℕ) : i ≤ sieveStep L i :=
  Nat.le_add_right i _

private lemma generalStage_strictMono {base : ℕ → ℕ} (hbase : StrictMono base) (k : ℕ) :
    StrictMono (generalStage base k) := by
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro a b hab
    exact ih (sieveStep_strictMono _ hab)

private lemma generalStage_base_le {base : ℕ → ℕ} (hbase : StrictMono base) (k i : ℕ) :
    base i ≤ generalStage base k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    calc base i ≤ generalStage base k i := ih i
      _ ≤ generalStage base k (sieveStep (generalStage base k (k + 1)) i) :=
        (generalStage_strictMono hbase k).monotone (sieveStep_le _ i)
      _ = generalStage base (k + 1) i := rfl

private lemma generalStage_step_eq {base : ℕ → ℕ} {k i : ℕ}
    (h : i + 1 < generalStage base k (k + 1)) :
    generalStage base (k + 1) i = generalStage base k i := by
  have hd : i / (generalStage base k (k + 1) - 1) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [generalStage, sieveStep, hd, Nat.add_zero]

private lemma generalStage_div_mono {base : ℕ → ℕ} (hbase : StrictMono base)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    generalStage base k₀ (k₀ + 1) ≤ generalStage base k (k + 1) := by
  induction k with
  | zero =>
    have : k₀ = 0 := by omega
    subst this
    exact le_rfl
  | succ k ih =>
    by_cases h : k₀ ≤ k
    · refine le_trans (ih h) ?_
      have hmono := generalStage_strictMono hbase k
      calc generalStage base k (k + 1)
          ≤ generalStage base k (k + 2) := hmono.monotone (by omega)
        _ ≤ generalStage base k (sieveStep (generalStage base k (k + 1)) (k + 2)) :=
            hmono.monotone (sieveStep_le _ (k + 2))
        _ = generalStage base (k + 1) (k + 2) := rfl
    · have : k₀ = k + 1 := by omega
      subst this
      exact le_rfl

private lemma generalStage_stable_from_self {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i) {n k : ℕ} (hnk : n ≤ k) :
    generalStage base k n = generalStage base n n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases h : n ≤ k
    · have hL : n + 1 < generalStage base k (k + 1) := by
        have h1 : k + 2 ≤ base (k + 1) := hge (k + 1)
        have h2 : base (k + 1) ≤ generalStage base k (k + 1) :=
          generalStage_base_le hbase k (k + 1)
        omega
      rw [generalStage_step_eq hL, ih h]
    · have : n = k + 1 := by omega
      subst this
      rfl

private lemma generalStage_stable_above {base : ℕ → ℕ}
    (hbase : StrictMono base) {k₀ k i : ℕ} (hk : k₀ ≤ k)
    (hi : i + 1 < generalStage base k₀ (k₀ + 1)) :
    generalStage base k i = generalStage base k₀ i := by
  induction k with
  | zero =>
    have : k₀ = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases h : k₀ ≤ k
    · have hL : i + 1 < generalStage base k (k + 1) :=
        lt_of_lt_of_le hi (generalStage_div_mono hbase h)
      rw [generalStage_step_eq hL, ih h]
    · have : k₀ = k + 1 := by omega
      subst this
      rfl

private def ValidLs (base : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | L :: Ls => L = base (applySieve Ls (Ls.length + 1)) ∧ ValidLs base Ls

private lemma generalStage_eq_applySieve {base : ℕ → ℕ} {Ls : List ℕ}
    (hv : ValidLs base Ls) (i : ℕ) :
    generalStage base Ls.length i = base (applySieve Ls i) := by
  induction Ls generalizing i with
  | nil => rfl
  | cons L Ls ih =>
    rcases hv with ⟨hL, hrest⟩
    simp only [List.length_cons, generalStage, applySieve]
    rw [ih hrest (Ls.length + 1), ← hL, ih hrest]

private def checkValidLsAux (base : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | len, L :: Ls =>
    (L == base (applySieve Ls len)) && checkValidLsAux base (len - 1) Ls

private lemma validLs_of_checkAux {base : ℕ → ℕ} : ∀ Ls : List ℕ,
    checkValidLsAux base Ls.length Ls = true → ValidLs base Ls
  | [], _ => trivial
  | L :: Ls, h => by
    simp only [List.length_cons, checkValidLsAux, Bool.and_eq_true, beq_iff_eq] at h
    have hsub : Ls.length + 1 - 1 = Ls.length := by omega
    rw [hsub] at h
    exact ⟨h.1, validLs_of_checkAux Ls h.2⟩

private lemma exists_stage_eq_of_validLs {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i)
    {Ls : List ℕ} (hv : ValidLs base Ls) {i : ℕ}
    (hi : i + 1 < base (applySieve Ls (Ls.length + 1))) :
    ∃ n : ℕ, generalStage base n n = base (applySieve Ls i) := by
  refine ⟨i, ?_⟩
  have hval := generalStage_eq_applySieve hv i
  have hdiv := generalStage_eq_applySieve hv (Ls.length + 1)
  by_cases hle : i ≤ Ls.length
  · rw [← hval, generalStage_stable_from_self hbase hge hle]
  · rw [← hval, generalStage_stable_above hbase (by omega : Ls.length ≤ i) (by rwa [hdiv])]

private def checkTwinList (base : ℕ → ℕ) (Ls : List ℕ) (bound : ℕ) :
    List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m, i₁, i₂) :: rest =>
    let v₁ := base (applySieve Ls i₁)
    let v₂ := base (applySieve Ls i₂)
    (i₁ + 1 < bound) && (i₂ + 1 < bound) && (v₁ == m) &&
      ((v₂ == m + 2) || ((2 ≤ m) && (v₂ == m - 2))) &&
      checkTwinList base Ls bound rest

private lemma checkTwinList_sound {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i)
    {Ls : List ℕ} (hv : ValidLs base Ls)
    {bound : ℕ} (hbound : bound ≤ base (applySieve Ls (Ls.length + 1)))
    {entries : List (ℕ × ℕ × ℕ)} (hchk : checkTwinList base Ls bound entries = true)
    {m : ℕ} (hm : m ∈ entries.map Prod.fst) :
    (∃ n, generalStage base n n = m) ∧
      ((∃ n, generalStage base n n = m + 2) ∨ (2 ≤ m ∧ ∃ n, generalStage base n n = m - 2)) := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨e, i₁, i₂⟩
    simp only [checkTwinList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hrest⟩
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hmem
    · have h1 := exists_stage_eq_of_validLs hbase hge hv (lt_of_lt_of_le hi₁ hbound)
      have h2 := exists_stage_eq_of_validLs hbase hge hv (lt_of_lt_of_le hi₂ hbound)
      rw [hv₁] at h1
      refine ⟨h1, ?_⟩
      rcases hv₂ with hplus | ⟨hge2, hminus⟩
      · rw [hplus] at h2; exact Or.inl h2
      · rw [hminus] at h2; exact Or.inr ⟨hge2, h2⟩
    · exact ih hrest hmem

private def oddBase (j : ℕ) : ℕ := 2 * j + 1
private def evenBase (j : ℕ) : ℕ := 2 * j + 2

private lemma oddBase_strictMono : StrictMono oddBase := by
  intro a b hab; simp only [oddBase]; omega

private lemma evenBase_strictMono : StrictMono evenBase := by
  intro a b hab; simp only [evenBase]; omega

private lemma oddBase_ge (i : ℕ) : i + 1 ≤ oddBase i := by
  simp only [oddBase]; omega

private lemma evenBase_ge (i : ℕ) : i + 1 ≤ evenBase i := by
  simp only [evenBase]; omega

private def oddLsRev : List ℕ := [
  205, 201, 195, 193, 189, 171, 169, 163, 159, 151, 141, 135,
  133, 129, 127, 115, 111, 105, 99, 93, 87, 79, 75, 73,
  69, 67, 63, 51, 49, 43, 37, 33, 31, 25, 21, 15,
  13, 9, 7, 3
]

private def evenLsRev : List ℕ := [
  1114, 1108, 1094, 1092, 1090, 1078, 1074, 1068, 1058, 1050, 1044, 1036,
  1030, 1010, 1002, 998, 996, 994, 986, 982, 972, 966, 964, 962,
  954, 946, 938, 922, 916, 914, 906, 900, 886, 884, 882, 874,
  870, 868, 852, 838, 826, 822, 818, 804, 794, 790, 780, 778,
  772, 754, 746, 742, 740, 738, 724, 716, 714, 710, 708, 706,
  690, 684, 674, 666, 660, 646, 644, 642, 630, 628, 614, 602,
  598, 596, 588, 586, 578, 570, 548, 546, 534, 532, 524, 522,
  518, 516, 502, 498, 490, 482, 474, 470, 458, 452, 442, 438,
  436, 434, 426, 420, 418, 406, 394, 390, 388, 386, 374, 372,
  362, 358, 354, 346, 332, 326, 324, 314, 310, 308, 300, 298,
  290, 282, 278, 268, 262, 260, 246, 244, 234, 230, 228, 218,
  214, 212, 198, 196, 186, 182, 178, 172, 170, 164, 150, 148,
  140, 138, 132, 130, 118, 116, 114, 108, 102, 100, 98, 90,
  84, 76, 70, 68, 58, 54, 52, 50, 44, 42, 36, 34,
  26, 22, 20, 18, 12, 10, 6, 4
]

private lemma oddLs_valid : ValidLs oddBase oddLsRev :=
  validLs_of_checkAux oddLsRev (by decide +kernel)

private lemma evenLs_valid : ValidLs evenBase evenLsRev :=
  validLs_of_checkAux evenLsRev (by decide +kernel)

private lemma oddLs_bound : 207 ≤ oddBase (applySieve oddLsRev (oddLsRev.length + 1)) := by
  decide +kernel

private lemma evenLs_bound : 1123 ≤ evenBase (applySieve evenLsRev (evenLsRev.length + 1)) := by
  decide +kernel

private def oddTwinEntries : List (ℕ × ℕ × ℕ) := [
  (1, 0, 1), (3, 1, 0), (7, 2, 3), (9, 3, 2), (13, 4, 5),
  (15, 5, 4), (31, 8, 9), (33, 9, 8), (49, 12, 13), (51, 13, 12),
  (67, 15, 16), (69, 16, 15), (73, 17, 18), (75, 18, 17), (127, 26, 27),
  (129, 27, 26), (133, 28, 29), (135, 29, 28), (169, 34, 35), (171, 35, 34),
  (193, 37, 38), (195, 38, 37), (235, 45, 46), (237, 46, 45), (259, 48, 49),
  (261, 49, 48), (283, 52, 53), (285, 53, 52), (319, 58, 59), (321, 59, 58),
  (391, 68, 69), (393, 69, 68), (427, 74, 75), (475, 79, 80), (477, 80, 79),
  (487, 82, 83), (489, 83, 82), (519, 87, 86), (535, 89, 90), (577, 94, 95),
  (579, 95, 94), (613, 99, 100), (619, 101, 102), (621, 102, 101), (643, 105, 106),
  (645, 106, 105), (727, 116, 117), (739, 119, 120), (741, 120, 119), (883, 135, 136),
  (925, 140, 141), (1417, 204, 205)
]

private def evenTwinEntries : List (ℕ × ℕ × ℕ) := [
  (5154, 652, 653), (5782, 722, 721), (5878, 730, 729), (5898, 732, 733), (5958, 738, 737),
  (6018, 741, 742), (6022, 743, 742), (6036, 745, 746), (6090, 750, 751), (6124, 754, 753),
  (6132, 756, 755), (6180, 761, 760), (6186, 762, 763), (6198, 766, 765), (6258, 773, 774),
  (6340, 783, 782), (6412, 788, 787), (6468, 793, 794), (6534, 801, 800), (6570, 803, 804),
  (6580, 806, 805), (6598, 808, 807), (6604, 810, 809), (6660, 814, 815), (6678, 818, 817),
  (6756, 823, 824), (6852, 832, 833), (6858, 834, 835), (6964, 845, 844), (6982, 847, 846),
  (7062, 855, 854), (7074, 857, 858), (7092, 860, 861), (7110, 864, 863), (7212, 874, 873),
  (7236, 877, 878), (7348, 887, 886), (7362, 888, 889), (7434, 896, 897), (7542, 907, 906),
  (7558, 909, 908), (7572, 912, 911), (7588, 914, 913), (7650, 916, 917), (7660, 919, 918),
  (7698, 922, 923), (7702, 924, 923), (7722, 926, 927), (7782, 935, 934), (7812, 938, 937),
  (7828, 941, 940), (7894, 947, 946), (7926, 952, 951), (7948, 954, 953), (8130, 967, 968),
  (8134, 969, 968), (8244, 979, 980), (8260, 982, 981), (8308, 986, 985), (8322, 987, 988),
  (8326, 989, 988), (8388, 994, 993), (8428, 998, 997), (8502, 1005, 1004), (8518, 1007, 1006),
  (8556, 1011, 1010), (8562, 1012, 1013), (8566, 1014, 1013), (8598, 1018, 1017), (8628, 1023, 1022),
  (8676, 1027, 1028), (8724, 1031, 1032), (8748, 1034, 1033), (8886, 1046, 1045), (8982, 1056, 1055),
  (9012, 1060, 1059), (9036, 1064, 1063), (9100, 1070, 1069), (9162, 1075, 1076), (9252, 1085, 1084),
  (9364, 1095, 1094), (9462, 1105, 1104), (9484, 1108, 1107), (9492, 1109, 1110), (9508, 1112, 1111),
  (9570, 1120, 1121)
]

private lemma oddTwinEntries_ok : checkTwinList oddBase oddLsRev 207 oddTwinEntries = true := by
  decide +kernel

private lemma evenTwinEntries_ok : checkTwinList evenBase evenLsRev 1123 evenTwinEntries = true := by
  decide +kernel

private lemma isTwinLucky_of_mem {p : ℕ} (hp : p ∈ oddTwinEntries.map Prod.fst) :
    IsTwinLucky p := by
  have h := checkTwinList_sound oddBase_strictMono oddBase_ge oddLs_valid oddLs_bound
    oddTwinEntries_ok hp
  rcases h with ⟨⟨n, hn⟩, h2⟩
  refine ⟨⟨n, ?_⟩, ?_⟩
  · rw [luckyStage_eq]; exact hn
  · rcases h2 with ⟨n₂, hn₂⟩ | ⟨hge2, ⟨n₂, hn₂⟩⟩
    · exact Or.inl ⟨n₂, by rw [luckyStage_eq]; exact hn₂⟩
    · exact Or.inr ⟨hge2, ⟨n₂, by rw [luckyStage_eq]; exact hn₂⟩⟩

private lemma isTwinEvenLucky_of_mem {q : ℕ} (hq : q ∈ evenTwinEntries.map Prod.fst) :
    IsTwinEvenLucky q := by
  have h := checkTwinList_sound evenBase_strictMono evenBase_ge evenLs_valid evenLs_bound
    evenTwinEntries_ok hq
  rcases h with ⟨⟨n, hn⟩, h2⟩
  refine ⟨⟨n, ?_⟩, ?_⟩
  · rw [evenLuckyStage_eq]; exact hn
  · rcases h2 with ⟨n₂, hn₂⟩ | ⟨hge2, ⟨n₂, hn₂⟩⟩
    · exact Or.inl ⟨n₂, by rw [evenLuckyStage_eq]; exact hn₂⟩
    · exact Or.inr ⟨hge2, ⟨n₂, by rw [evenLuckyStage_eq]; exact hn₂⟩⟩

private def checkWitnesses (target0 : ℕ) (ps qs : List ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (p, q) :: rest, i =>
    (p + q == target0 + 12 * i) && ps.contains p && qs.contains q &&
      checkWitnesses target0 ps qs rest (i + 1)

private lemma checkWitnesses_sound {target0 : ℕ} {ps qs : List ℕ}
    {ws : List (ℕ × ℕ)} {start : ℕ}
    (hchk : checkWitnesses target0 ps qs ws start = true)
    {j : ℕ} (hj : j < ws.length) :
    ∃ p q : ℕ, p + q = target0 + 12 * (start + j) ∧ p ∈ ps ∧ q ∈ qs := by
  induction ws generalizing start j with
  | nil => simp at hj
  | cons w rest ih =>
    rcases w with ⟨p, q⟩
    simp only [checkWitnesses, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hsum, hp⟩, hq⟩, hrest⟩
    cases j with
    | zero =>
      exact ⟨p, q, by simpa using hsum, hp, hq⟩
    | succ j =>
      simp only [List.length_cons] at hj
      rcases ih hrest (Nat.lt_of_succ_lt_succ hj) with ⟨p', q', hsum', hp', hq'⟩
      refine ⟨p', q', ?_, hp', hq'⟩
      have heq : start + 1 + j = start + (j + 1) := by omega
      rw [heq] at hsum'
      exact hsum'

private def witnesses : List (ℕ × ℕ) := [
  (49, 5958), (1, 6018), (9, 6022), (7, 6036), (33, 6022),
  (31, 6036), (925, 5154), (1, 6090), (13, 6090), (237, 5878),
  (3, 6124), (7, 6132), (129, 6022), (31, 6132), (51, 6124),
  (1, 6186), (1, 6198), (13, 6198), (133, 6090), (49, 6186),
  (49, 6198), (1, 6258), (13, 6258), (193, 6090), (171, 6124),
  (49, 6258), (133, 6186), (73, 6258), (3, 6340), (15, 6340),
  (169, 6198), (193, 6186), (51, 6340), (621, 5782), (3, 6412),
  (15, 6412), (259, 6180), (193, 6258), (51, 6412), (7, 6468),
  (75, 6412), (31, 6468), (171, 6340), (391, 6132), (1, 6534),
  (13, 6534), (427, 6132), (1, 6570), (3, 6580), (15, 6580),
  (3, 6604), (15, 6604), (33, 6598), (73, 6570), (51, 6604),
  (7, 6660), (1, 6678), (13, 6678), (133, 6570), (135, 6580),
  (49, 6678), (135, 6604), (73, 6678), (7, 6756), (171, 6604),
  (31, 6756), (195, 6604), (133, 6678), (67, 6756), (237, 6598),
  (169, 6678), (1, 6858), (13, 6858), (31, 6852), (235, 6660),
  (49, 6858), (67, 6852), (73, 6858), (283, 6660), (487, 6468),
  (3, 6964), (15, 6964), (9, 6982), (535, 6468), (33, 6982),
  (169, 6858), (75, 6964), (69, 6982), (1, 7062), (1, 7074),
  (13, 7074), (7, 7092), (1, 7110), (13, 7110), (73, 7062),
  (73, 7074), (49, 7110), (319, 6852), (73, 7110), (133, 7062),
  (133, 7074), (7, 7212), (169, 7062), (7, 7236), (193, 7062),
  (31, 7236), (67, 7212), (535, 6756), (67, 7236), (1417, 5898),
  (235, 7092), (127, 7212), (3, 7348), (1, 7362), (13, 7362),
  (535, 6852), (51, 7348), (49, 7362), (75, 7348), (1, 7434),
  (13, 7434), (477, 6982), (235, 7236), (49, 7434), (133, 7362),
  (73, 7434), (171, 7348), (169, 7362), (1, 7542), (13, 7542),
  (9, 7558), (7, 7572), (3, 7588), (15, 7588), (73, 7542),
  (69, 7558), (51, 7588), (1, 7650), (3, 7660), (15, 7660),
  (129, 7558), (1, 7698), (9, 7702), (1, 7722), (13, 7722),
  (49, 7698), (171, 7588), (49, 7722), (1, 7782), (13, 7782),
  (235, 7572), (7, 7812), (3, 7828), (15, 7828), (73, 7782),
  (169, 7698), (51, 7828), (169, 7722), (9, 7894), (133, 7782),
  (1, 7926), (13, 7926), (3, 7948), (15, 7948), (49, 7926),
  (285, 7702), (51, 7948), (577, 7434), (75, 7948), (477, 7558),
  (235, 7812), (133, 7926), (259, 7812), (135, 7948), (169, 7926),
  (519, 7588), (171, 7948), (1, 8130), (9, 8134), (261, 7894),
  (33, 8134), (49, 8130), (489, 7702), (69, 8134), (321, 7894),
  (577, 7650), (427, 7812), (7, 8244), (3, 8260), (15, 8260),
  (393, 7894), (169, 8130), (3, 8308), (1, 8322), (9, 8326),
  (519, 7828), (33, 8326), (49, 8322), (75, 8308), (7, 8388),
  (579, 7828), (31, 8388), (3, 8428), (15, 8428), (67, 8388),
  (519, 7948), (51, 8428), (169, 8322), (1, 8502), (13, 8502),
  (9, 8518), (613, 7926), (33, 8518), (1, 8562), (9, 8566),
  (31, 8556), (1, 8598), (13, 8598), (67, 8556), (7, 8628),
  (49, 8598), (31, 8628), (73, 8598), (7, 8676), (67, 8628),
  (31, 8676), (393, 8326), (7, 8724), (67, 8676), (7, 8748),
  (169, 8598), (31, 8748), (67, 8724), (127, 8676), (67, 8748),
  (261, 8566), (283, 8556), (127, 8724), (235, 8628), (127, 8748),
  (1, 8886), (13, 8886), (235, 8676), (535, 8388), (49, 8886),
  (319, 8628), (73, 8886), (645, 8326), (1, 8982), (13, 8982),
  (259, 8748), (7, 9012), (49, 8982), (7, 9036), (73, 8982),
  (31, 9036), (67, 9012), (535, 8556), (3, 9100), (15, 9100),
  (739, 8388), (127, 9012), (51, 9100), (1, 9162), (13, 9162),
  (621, 8566), (475, 8724), (49, 9162), (475, 8748), (73, 9162),
  (235, 9012), (7, 9252), (171, 9100), (31, 9252), (133, 9162),
  (741, 8566), (67, 9252), (169, 9162), (619, 8724), (193, 9162),
  (3, 9364), (15, 9364), (643, 8748), (391, 9012), (51, 9364),
  (391, 9036), (75, 9364), (727, 8724), (1, 9462), (13, 9462),
  (3, 9484), (7, 9492), (3, 9508), (15, 9508), (51, 9484),
  (535, 9012), (51, 9508), (1, 9570), (13, 9570), (133, 9462),
  (883, 8724)
]

private lemma witnesses_len : witnesses.length = 301 := by
  decide +kernel

private lemma witnesses_ok :
    checkWitnesses 6007 (oddTwinEntries.map Prod.fst) (evenTwinEntries.map Prod.fst)
      witnesses 0 = true := by
  decide +kernel

end OMA.TwinLuckySeven

theorem OMA.solution : OMA.R_oeis_a057748_R2_H1_R1_H3_R1.H1 := by
  intro k hlo hhi
  have hj : k - 500 < OMA.TwinLuckySeven.witnesses.length := by
    rw [OMA.TwinLuckySeven.witnesses_len]
    omega
  rcases OMA.TwinLuckySeven.checkWitnesses_sound OMA.TwinLuckySeven.witnesses_ok hj with
    ⟨p, q, hsum, hp, hq⟩
  refine ⟨p, q, ?_, OMA.TwinLuckySeven.isTwinLucky_of_mem hp, OMA.TwinLuckySeven.isTwinEvenLucky_of_mem hq⟩
  omega
