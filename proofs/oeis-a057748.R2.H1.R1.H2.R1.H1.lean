import OMAReductions.R_oeis_a057748_R2_H1_R1_H2_R1

/-!
Proof of `oeis-a057748.R2.H1.R1.H2.R1.H1`: for every `k` with `500 <= k <= 800`,
`12 * k + 3` is the sum of a twin lucky number and a twin even-lucky number.

Uses a certified inverse-index representation of the lucky and even-lucky sieves:
once the stage divisor `L = stage k (k + 1)` exceeds `i + 1`, position `i` is
permanently fixed at every stage `n >= k`. Checking the finite divisor lists
`oddLsRev` and `evenLsRev` therefore certifies `IsLucky` and `IsEvenLucky` by
pure `Nat` arithmetic with zero external axioms.
-/

namespace OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1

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
  (259, 48, 49), (261, 49, 48), (283, 52, 53), (285, 53, 52), (321, 59, 58), (391, 68, 69),
  (393, 69, 68), (429, 75, 74), (475, 79, 80), (477, 80, 79), (487, 82, 83), (517, 86, 87),
  (535, 89, 90), (537, 90, 89), (579, 95, 94), (613, 99, 100), (619, 101, 102), (643, 105, 106),
  (645, 106, 105), (729, 117, 116), (883, 135, 136), (925, 140, 141), (931, 142, 143), (1011, 154, 153)
]

private def evenTwinEntries : List (ℕ × ℕ × ℕ) := [
  (5684, 712, 711), (5780, 721, 722), (5876, 729, 730), (5900, 733, 732), (6020, 742, 743), (6038, 746, 745),
  (6092, 751, 750), (6122, 753, 754), (6132, 756, 755), (6180, 761, 760), (6188, 763, 762), (6194, 764, 765),
  (6198, 766, 765), (6260, 774, 773), (6338, 782, 783), (6410, 787, 788), (6470, 794, 793), (6530, 799, 800),
  (6534, 801, 800), (6572, 804, 803), (6578, 805, 806), (6596, 807, 808), (6602, 809, 810), (6662, 815, 814),
  (6678, 818, 817), (6758, 824, 823), (6854, 833, 832), (6860, 835, 834), (6962, 844, 845), (6980, 846, 847),
  (7062, 855, 854), (7076, 858, 857), (7094, 861, 860), (7110, 864, 863), (7212, 874, 873), (7238, 878, 877),
  (7346, 886, 887), (7364, 889, 888), (7436, 897, 896), (7538, 905, 906), (7542, 907, 906), (7556, 908, 909),
  (7572, 912, 911), (7586, 913, 914), (7652, 917, 916), (7658, 918, 919), (7700, 923, 924), (7724, 927, 926),
  (7782, 935, 934), (7812, 938, 937), (7826, 940, 941), (7892, 946, 947), (7922, 950, 951), (7926, 952, 951),
  (7946, 953, 954), (8132, 968, 969), (8246, 980, 979), (8258, 981, 982), (8306, 985, 986), (8324, 988, 989),
  (8388, 994, 993), (8426, 997, 998), (8498, 1003, 1004), (8502, 1005, 1004), (8516, 1006, 1007), (8556, 1011, 1010),
  (8564, 1013, 1014), (8594, 1016, 1017), (8598, 1018, 1017), (8628, 1023, 1022), (8678, 1028, 1027), (8726, 1032, 1031),
  (8748, 1034, 1033), (8882, 1044, 1045), (8886, 1046, 1045), (8982, 1056, 1055), (9012, 1060, 1059), (9036, 1064, 1063),
  (9098, 1069, 1070), (9164, 1076, 1075), (9252, 1085, 1084), (9362, 1094, 1095), (9458, 1103, 1104), (9462, 1105, 1104),
  (9482, 1107, 1108), (9494, 1110, 1109), (9506, 1111, 1112), (9572, 1121, 1120)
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
  (127, 5876), (235, 5780), (7, 6020), (1, 6038), (13, 6038), (283, 5780),
  (391, 5684), (49, 6038), (7, 6092), (73, 6038), (1, 6122), (3, 6132),
  (15, 6132), (67, 6092), (49, 6122), (3, 6180), (1, 6194), (9, 6198),
  (31, 6188), (33, 6198), (49, 6194), (67, 6188), (7, 6260), (259, 6020),
  (31, 6260), (171, 6132), (127, 6188), (67, 6260), (1, 6338), (13, 6338),
  (169, 6194), (195, 6180), (49, 6338), (619, 5780), (1, 6410), (13, 6410),
  (237, 6198), (259, 6188), (49, 6410), (1, 6470), (13, 6470), (235, 6260),
  (169, 6338), (49, 6470), (1, 6530), (9, 6534), (517, 6038), (33, 6534),
  (1, 6578), (13, 6578), (1, 6602), (13, 6602), (31, 6596), (67, 6572),
  (49, 6602), (1, 6662), (13, 6662), (9, 6678), (127, 6572), (33, 6678),
  (127, 6596), (73, 6662), (69, 6678), (1, 6758), (13, 6758), (883, 5900),
  (133, 6662), (49, 6758), (285, 6534), (73, 6758), (645, 6198), (1, 6854),
  (7, 6860), (283, 6596), (31, 6860), (49, 6854), (237, 6678), (67, 6860),
  (261, 6678), (193, 6758), (1, 6962), (13, 6962), (7, 6980), (321, 6678),
  (31, 6980), (169, 6854), (73, 6962), (67, 6980), (487, 6572), (9, 7062),
  (7, 7076), (1, 7094), (13, 7094), (9, 7110), (69, 7062), (33, 7110),
  (193, 6962), (73, 7094), (69, 7110), (129, 7062), (127, 7076), (3, 7212),
  (15, 7212), (1, 7238), (13, 7238), (51, 7212), (517, 6758), (49, 7238),
  (237, 7062), (73, 7238), (261, 7062), (259, 7076), (1, 7346), (13, 7346),
  (7, 7364), (171, 7212), (31, 7364), (169, 7238), (73, 7346), (67, 7364),
  (7, 7436), (393, 7062), (31, 7436), (133, 7346), (127, 7364), (67, 7436),
  (169, 7346), (925, 6602), (1, 7538), (9, 7542), (7, 7556), (3, 7572),
  (1, 7586), (13, 7586), (69, 7542), (51, 7572), (49, 7586), (75, 7572),
  (1, 7658), (13, 7658), (31, 7652), (259, 7436), (7, 7700), (67, 7652),
  (7, 7724), (171, 7572), (31, 7724), (67, 7700), (127, 7652), (9, 7782),
  (261, 7542), (3, 7812), (1, 7826), (13, 7826), (69, 7782), (51, 7812),
  (49, 7826), (75, 7812), (7, 7892), (129, 7782), (1, 7922), (9, 7926),
  (1, 7946), (13, 7946), (49, 7922), (171, 7812), (49, 7946), (195, 7812),
  (73, 7946), (475, 7556), (261, 7782), (129, 7926), (285, 7782), (133, 7946),
  (169, 7922), (321, 7782), (169, 7946), (235, 7892), (7, 8132), (259, 7892),
  (31, 8132), (283, 7892), (261, 7926), (67, 8132), (285, 7926), (1011, 7212),
  (535, 7700), (1, 8246), (1, 8258), (13, 8258), (391, 7892), (49, 8246),
  (1, 8306), (13, 8306), (7, 8324), (517, 7826), (31, 8324), (235, 8132),
  (73, 8306), (3, 8388), (15, 8388), (169, 8246), (1, 8426), (13, 8426),
  (127, 8324), (75, 8388), (49, 8426), (931, 7556), (1, 8498), (9, 8502),
  (7, 8516), (33, 8502), (31, 8516), (3, 8556), (7, 8564), (67, 8516),
  (1, 8594), (9, 8598), (193, 8426), (3, 8628), (15, 8628), (729, 7926),
  (69, 8598), (1, 8678), (13, 8678), (75, 8628), (391, 8324), (1, 8726),
  (13, 8726), (3, 8748), (15, 8748), (49, 8726), (193, 8594), (51, 8748),
  (133, 8678), (75, 8748), (237, 8598), (169, 8678), (133, 8726), (193, 8678),
  (1, 8882), (9, 8886), (391, 8516), (33, 8886), (49, 8882), (195, 8748),
  (69, 8886), (579, 8388), (477, 8502), (9, 8982), (487, 8516), (3, 9012),
  (15, 9012), (3, 9036), (15, 9036), (51, 9012), (193, 8882), (51, 9036),
  (1, 9098), (13, 9098), (237, 8886), (537, 8598), (49, 9098), (643, 8516),
  (7, 9164), (171, 9012), (31, 9164), (171, 9036), (237, 8982), (67, 9164),
  (261, 8982), (3, 9252), (15, 9252), (393, 8886), (127, 9164), (51, 9252),
  (429, 8886), (75, 9252), (613, 8726), (925, 8426), (1, 9362), (13, 9362),
  (135, 9252), (235, 9164), (49, 9362), (171, 9252), (73, 9362), (195, 9252),
  (1, 9458), (9, 9462), (1, 9482), (1, 9494), (1, 9506), (13, 9506),
  (49, 9482), (49, 9494), (49, 9506), (73, 9494), (7, 9572), (129, 9462),
  (31, 9572)
]

private lemma witnesses_len : witnesses.length = 301 := by
  decide +kernel

private lemma witnesses_ok :
    checkWitnesses 6003 (oddTwinEntries.map Prod.fst) (evenTwinEntries.map Prod.fst)
      witnesses 0 = true := by
  decide +kernel

end OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a057748_R2_H1_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hj : k - 500 < OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.witnesses.length := by
    rw [OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.witnesses_len]
    omega
  rcases OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.checkWitnesses_sound OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.witnesses_ok hj with
    ⟨p, q, hsum, hp, hq⟩
  refine ⟨p, q, ?_, OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.isTwinLucky_of_mem hp, OMA.Proof_oeis_a057748_R2_H1_R1_H2_R1_H1.isTwinEvenLucky_of_mem hq⟩
  omega
