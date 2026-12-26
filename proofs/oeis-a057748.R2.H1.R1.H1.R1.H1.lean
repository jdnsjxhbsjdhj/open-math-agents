import OMAReductions.R_oeis_a057748_R2_H1_R1_H1_R1

/-!
Proof of `oeis-a057748.R2.H1.R1.H1.R1.H1`: for every `k` with `501 <= k <= 801`,
`12 * k - 1` is the sum of a twin lucky number and a twin even-lucky number.

Uses a certified inverse-index representation of the lucky and even-lucky sieves:
once the stage divisor `L = stage k (k + 1)` exceeds `i + 1`, position `i` is
permanently fixed at every stage `n >= k`. Checking the finite divisor lists
`oddLsRev` and `evenLsRev` therefore certifies `IsLucky` and `IsEvenLucky` by
pure `Nat` arithmetic with zero external axioms.
-/

namespace OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1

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
  169, 163, 159, 151, 141, 135, 133, 129, 127, 115, 111, 105, 99, 93,
  87, 79, 75, 73, 69, 67, 63, 51, 49, 43, 37, 33, 31, 25,
  21, 15, 13, 9, 7, 3
]

private def evenLsRev : List ℕ := [
  1114, 1108, 1094, 1092, 1090, 1078, 1074, 1068, 1058, 1050, 1044, 1036, 1030, 1010,
  1002, 998, 996, 994, 986, 982, 972, 966, 964, 962, 954, 946, 938, 922,
  916, 914, 906, 900, 886, 884, 882, 874, 870, 868, 852, 838, 826, 822,
  818, 804, 794, 790, 780, 778, 772, 754, 746, 742, 740, 738, 724, 716,
  714, 710, 708, 706, 690, 684, 674, 666, 660, 646, 644, 642, 630, 628,
  614, 602, 598, 596, 588, 586, 578, 570, 548, 546, 534, 532, 524, 522,
  518, 516, 502, 498, 490, 482, 474, 470, 458, 452, 442, 438, 436, 434,
  426, 420, 418, 406, 394, 390, 388, 386, 374, 372, 362, 358, 354, 346,
  332, 326, 324, 314, 310, 308, 300, 298, 290, 282, 278, 268, 262, 260,
  246, 244, 234, 230, 228, 218, 214, 212, 198, 196, 186, 182, 178, 172,
  170, 164, 150, 148, 140, 138, 132, 130, 118, 116, 114, 108, 102, 100,
  98, 90, 84, 76, 70, 68, 58, 54, 52, 50, 44, 42, 36, 34,
  26, 22, 20, 18, 12, 10, 6, 4
]

private lemma oddLs_valid : ValidLs oddBase oddLsRev :=
  validLs_of_checkAux oddLsRev (by decide +kernel)

private lemma evenLs_valid : ValidLs evenBase evenLsRev :=
  validLs_of_checkAux evenLsRev (by decide +kernel)

private lemma oddLs_bound : 171 ≤ oddBase (applySieve oddLsRev (oddLsRev.length + 1)) := by
  decide +kernel

private lemma evenLs_bound : 1126 ≤ evenBase (applySieve evenLsRev (evenLsRev.length + 1)) := by
  decide +kernel

private def oddTwinEntries : List (ℕ × ℕ × ℕ) := [
  (1, 0, 1), (3, 1, 0), (7, 2, 3), (9, 3, 2), (13, 4, 5), (15, 5, 4),
  (31, 8, 9), (33, 9, 8), (49, 12, 13), (51, 13, 12), (67, 15, 16), (69, 16, 15),
  (73, 17, 18), (75, 18, 17), (127, 26, 27), (129, 27, 26), (133, 28, 29), (135, 29, 28),
  (169, 34, 35), (171, 35, 34), (193, 37, 38), (195, 38, 37), (235, 45, 46), (237, 46, 45),
  (259, 48, 49), (283, 52, 53), (285, 53, 52), (319, 58, 59), (321, 59, 58), (391, 68, 69),
  (393, 69, 68), (427, 74, 75), (429, 75, 74), (475, 79, 80), (487, 82, 83), (489, 83, 82),
  (517, 86, 87), (519, 87, 86), (535, 89, 90), (577, 94, 95), (613, 99, 100), (619, 101, 102),
  (621, 102, 101), (643, 105, 106), (883, 135, 136), (927, 141, 140), (991, 150, 151), (1107, 167, 166)
]

private def evenTwinEntries : List (ℕ × ℕ × ℕ) := [
  (5132, 649, 648), (5476, 686, 687), (5612, 703, 702), (5878, 730, 729), (5956, 737, 738), (6022, 743, 742),
  (6038, 746, 745), (6092, 751, 750), (6124, 754, 753), (6130, 755, 756), (6178, 760, 761), (6188, 763, 762),
  (6196, 765, 766), (6260, 774, 773), (6340, 783, 782), (6412, 788, 787), (6470, 794, 793), (6532, 800, 801),
  (6572, 804, 803), (6580, 806, 805), (6598, 808, 807), (6604, 810, 809), (6662, 815, 814), (6676, 817, 818),
  (6758, 824, 823), (6850, 831, 832), (6854, 833, 832), (6860, 835, 834), (6964, 845, 844), (6982, 847, 846),
  (7060, 854, 855), (7076, 858, 857), (7094, 861, 860), (7108, 863, 864), (7210, 873, 874), (7234, 876, 877),
  (7238, 878, 877), (7348, 887, 886), (7364, 889, 888), (7436, 897, 896), (7540, 906, 907), (7558, 909, 908),
  (7570, 911, 912), (7588, 914, 913), (7652, 917, 916), (7660, 919, 918), (7702, 924, 923), (7724, 927, 926),
  (7780, 934, 935), (7810, 937, 938), (7828, 941, 940), (7894, 947, 946), (7924, 951, 952), (7948, 954, 953),
  (8134, 969, 968), (8246, 980, 979), (8260, 982, 981), (8308, 986, 985), (8326, 989, 988), (8386, 993, 994),
  (8428, 998, 997), (8500, 1004, 1005), (8518, 1007, 1006), (8554, 1010, 1011), (8566, 1014, 1013), (8596, 1017, 1018),
  (8626, 1022, 1023), (8674, 1026, 1027), (8678, 1028, 1027), (8726, 1032, 1031), (8746, 1033, 1034), (8884, 1045, 1046),
  (8980, 1055, 1056), (9010, 1059, 1060), (9034, 1063, 1064), (9100, 1070, 1069), (9164, 1076, 1075), (9250, 1084, 1085),
  (9364, 1095, 1094), (9460, 1104, 1105), (9484, 1108, 1107), (9494, 1110, 1109), (9508, 1112, 1111), (9572, 1121, 1120)
]

private lemma oddTwinEntries_ok : checkTwinList oddBase oddLsRev 171 oddTwinEntries = true := by
  decide +kernel

private lemma evenTwinEntries_ok : checkTwinList evenBase evenLsRev 1126 evenTwinEntries = true := by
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
  (133, 5878), (1, 6022), (13, 6022), (9, 6038), (927, 5132), (33, 6038),
  (127, 5956), (3, 6092), (15, 6092), (643, 5476), (1, 6130), (13, 6130),
  (31, 6124), (75, 6092), (1, 6178), (3, 6188), (7, 6196), (193, 6022),
  (31, 6196), (51, 6188), (73, 6178), (3, 6260), (15, 6260), (195, 6092),
  (169, 6130), (51, 6260), (127, 6196), (75, 6260), (7, 6340), (171, 6188),
  (31, 6340), (195, 6188), (135, 6260), (67, 6340), (7, 6412), (171, 6260),
  (31, 6412), (195, 6260), (127, 6340), (9, 6470), (535, 5956), (33, 6470),
  (319, 6196), (489, 6038), (7, 6532), (427, 6124), (31, 6532), (3, 6572),
  (7, 6580), (1, 6598), (7, 6604), (51, 6572), (31, 6604), (49, 6598),
  (127, 6532), (9, 6662), (7, 6676), (33, 6662), (31, 6676), (1107, 5612),
  (69, 6662), (67, 6676), (285, 6470), (9, 6758), (519, 6260), (33, 6758),
  (127, 6676), (235, 6580), (69, 6758), (235, 6604), (1, 6850), (3, 6860),
  (15, 6860), (33, 6854), (49, 6850), (51, 6860), (69, 6854), (75, 6860),
  (285, 6662), (283, 6676), (7, 6964), (1, 6982), (13, 6982), (427, 6580),
  (169, 6850), (49, 6982), (193, 6850), (73, 6982), (7, 7060), (3, 7076),
  (15, 7076), (9, 7094), (7, 7108), (33, 7094), (31, 7108), (75, 7076),
  (69, 7094), (67, 7108), (127, 7060), (235, 6964), (1, 7210), (13, 7210),
  (1, 7234), (9, 7238), (49, 7210), (33, 7238), (49, 7234), (235, 7060),
  (69, 7238), (259, 7060), (237, 7094), (133, 7210), (7, 7348), (3, 7364),
  (15, 7364), (283, 7108), (169, 7234), (51, 7364), (193, 7234), (3, 7436),
  (15, 7436), (613, 6850), (127, 7348), (51, 7436), (135, 7364), (75, 7436),
  (285, 7238), (171, 7364), (7, 7540), (1, 7558), (1, 7570), (13, 7570),
  (7, 7588), (49, 7558), (31, 7588), (73, 7558), (73, 7570), (3, 7652),
  (7, 7660), (619, 7060), (31, 7660), (1, 7702), (13, 7702), (3, 7724),
  (15, 7724), (49, 7702), (193, 7570), (51, 7724), (7, 7780), (75, 7724),
  (1, 7810), (13, 7810), (7, 7828), (67, 7780), (31, 7828), (169, 7702),
  (73, 7810), (1, 7894), (13, 7894), (195, 7724), (7, 7924), (49, 7894),
  (7, 7948), (73, 7894), (31, 7948), (67, 7924), (193, 7810), (67, 7948),
  (133, 7894), (259, 7780), (127, 7924), (169, 7894), (127, 7948), (193, 7894),
  (319, 7780), (283, 7828), (535, 7588), (1, 8134), (13, 8134), (235, 7924),
  (391, 7780), (49, 8134), (535, 7660), (73, 8134), (391, 7828), (283, 7948),
  (319, 7924), (9, 8246), (7, 8260), (33, 8246), (31, 8260), (169, 8134),
  (7, 8308), (1, 8326), (13, 8326), (427, 7924), (535, 7828), (49, 8326),
  (1, 8386), (13, 8386), (487, 7924), (475, 7948), (7, 8428), (619, 7828),
  (31, 8428), (577, 7894), (237, 8246), (67, 8428), (7, 8500), (1, 8518),
  (13, 8518), (235, 8308), (1, 8554), (1, 8566), (13, 8566), (73, 8518),
  (7, 8596), (49, 8566), (1, 8626), (13, 8626), (133, 8518), (67, 8596),
  (1, 8674), (9, 8678), (73, 8626), (33, 8678), (49, 8674), (9, 8726),
  (1, 8746), (13, 8746), (991, 7780), (283, 8500), (49, 8746), (129, 8678),
  (73, 8746), (235, 8596), (169, 8674), (129, 8726), (193, 8674), (133, 8746),
  (7, 8884), (475, 8428), (31, 8884), (427, 8500), (193, 8746), (67, 8884),
  (237, 8726), (475, 8500), (7, 8980), (321, 8678), (1, 9010), (13, 9010),
  (1, 9034), (13, 9034), (49, 9010), (393, 8678), (49, 9034), (577, 8518),
  (7, 9100), (235, 8884), (31, 9100), (133, 9010), (429, 8726), (3, 9164),
  (15, 9164), (517, 8674), (169, 9034), (51, 9164), (127, 9100), (75, 9164),
  (1, 9250), (13, 9250), (391, 8884), (613, 8674), (49, 9250), (427, 8884),
  (73, 9250), (171, 9164), (621, 8726), (195, 9164), (7, 9364), (133, 9250),
  (31, 9364), (427, 8980), (169, 9250), (67, 9364), (193, 9250), (475, 8980),
  (7, 9460), (883, 8596), (7, 9484), (9, 9494), (7, 9508), (33, 9494),
  (31, 9508), (67, 9484), (69, 9494), (3, 9572), (15, 9572), (235, 9364),
  (127, 9484)
]

private lemma witnesses_len : witnesses.length = 301 := by
  decide +kernel

private lemma witnesses_ok :
    checkWitnesses 6011 (oddTwinEntries.map Prod.fst) (evenTwinEntries.map Prod.fst)
      witnesses 0 = true := by
  decide +kernel

end OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a057748_R2_H1_R1_H1_R1.H1 := by
  intro k hlo hhi
  have hj : k - 501 < OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.witnesses.length := by
    rw [OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.witnesses_len]
    omega
  rcases OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.checkWitnesses_sound OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.witnesses_ok hj with
    ⟨p, q, hsum, hp, hq⟩
  refine ⟨p, q, ?_, OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.isTwinLucky_of_mem hp, OMA.Proof_oeis_a057748_R2_H1_R1_H1_R1_H1.isTwinEvenLucky_of_mem hq⟩
  omega
