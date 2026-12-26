import OMAReductions.R_oeis_a354727_R1_H4_R1

/-!
Prove `OMA.R_oeis_a354727_R1_H4_R1.H1`:
every fixed point of A354727 with `1 ≤ n ≤ 301` lies in `{1, 2, 15, 32, 100, 115, 300, 720}`.

We store the exact 301-term prefix (max term 573), verify every greedy transition using
`Nat` bitmasks for used terms and signed differences (shifted by +600), and verify the
fixed points in `[1, 301]` are precisely `[1, 2, 15, 32, 100, 115, 300]`.
-/

namespace OMA_a354727_R1_H4_R1_H1

open OMA.S_oeis_a354727



private def blocked (u d h m' : ℕ) : Bool :=
  u.testBit m' || decide (Nat.gcd m' h ≤ 1) || d.testBit (m' + 600 - h)

private def allBlockedPow (u d h m lo : ℕ) : ℕ → Bool
  | 0 => decide (m ≤ lo) || blocked u d h lo
  | f + 1 =>
    if m ≤ lo then true
    else allBlockedPow u d h m lo f && allBlockedPow u d h m (lo + 2 ^ f) f

private lemma allBlockedPow_sound {u d h m lo f : ℕ}
    (hok : allBlockedPow u d h m lo f = true)
    {x : ℕ} (hlo : lo ≤ x) (hx : x < lo + 2 ^ f) (hxm : x < m) :
    blocked u d h x = true := by
  induction f generalizing lo with
  | zero =>
    have hxeq : x = lo := by simp at hx; omega
    subst hxeq
    unfold allBlockedPow at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    exact hok.resolve_left (by omega)
  | succ f ih =>
    unfold allBlockedPow at hok
    have hnot : ¬ m ≤ lo := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hok
    have hpow : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by ring
    by_cases hmid : x < lo + 2 ^ f
    · exact ih hok.1 hlo hmid
    · exact ih hok.2 (by omega) (by omega)

private def stepOk (h u d m : ℕ) : Bool :=
  decide (0 < m) && decide (m ≤ 600) && !u.testBit m &&
  decide (1 < Nat.gcd m h) && !d.testBit (m + 600 - h) &&
  allBlockedPow u d h m 1 10

private def checkSeq (h u d : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    stepOk h u d m && checkSeq m (u ||| (1 <<< m)) (d ||| (1 <<< (m + 600 - h))) ms

private def advance (h u d : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (h, u, d)
  | m :: ms => advance m (u ||| (1 <<< m)) (d ||| (1 <<< (m + 600 - h))) ms

private lemma checkSeq_append {h u d : ℕ} {xs ys : List ℕ}
    (hx : checkSeq h u d xs = true)
    (hy : checkSeq (advance h u d xs).1 (advance h u d xs).2.1 (advance h u d xs).2.2 ys = true) :
    checkSeq h u d (xs ++ ys) = true := by
  induction xs generalizing h u d with
  | nil => exact hy
  | cons m ms ih =>
    simp only [List.cons_append, checkSeq, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2 hy⟩

private lemma advance_append {h u d : ℕ} {xs ys : List ℕ} :
    advance h u d (xs ++ ys) =
    advance (advance h u d xs).1 (advance h u d xs).2.1 (advance h u d xs).2.2 ys := by
  induction xs generalizing h u d with
  | nil => rfl
  | cons m ms ih => exact ih

private lemma testBit_addBit (mask a x : ℕ) :
    (mask ||| (1 <<< a)).testBit x = (mask.testBit x || decide (x = a)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hxa : x = a
  · subst hxa; simp
  · have hfalse : (decide (a ≤ x) && Nat.testBit 1 (x - a)) = false := by
      by_cases hle : a ≤ x
      · have hpos : x - a ≠ 0 := by omega
        have hlt : 1 < 2 ^ (x - a) := Nat.one_lt_two_pow hpos
        have hdiv : 1 / 2 ^ (x - a) = 0 := Nat.div_eq_of_lt hlt
        simp [hle, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      · simp [hle]
    simp [hxa, hfalse]

private def Valid (h u d : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ l.headD 0 = h ∧
  (∀ x ∈ l, x ≤ 600) ∧
  (∀ x, u.testBit x = true ↔ x ∈ l) ∧
  (∀ x, d.testBit x = true ↔ ∃ z ∈ diffs l, (x : ℤ) = z + 600)

private lemma diffs_cons_of_ne_nil (m : ℕ) {l : List ℕ} (hne : l ≠ []) :
    diffs (m :: l) = ((m : ℤ) - (l.headD 0 : ℤ)) :: diffs l := by
  cases l with
  | nil => contradiction
  | cons a t => simp [diffs]

private lemma step_sound {h u d m : ℕ} {l : List ℕ}
    (hv : Valid h u d l) (hs : stepOk h u d m = true) :
    next l = m ∧ Valid m (u ||| (1 <<< m)) (d ||| (1 <<< (m + 600 - h))) (m :: l) := by
  rcases hv with ⟨hne, hhead, hle, hused, hdiff⟩
  unfold stepOk at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨hmpos, hmle⟩, hm_nu⟩, hmgcd⟩, hm_nd⟩, hblk⟩
  have hhle : h ≤ 600 := by
    cases l with
    | nil => contradiction
    | cons a t => simp at hhead; subst hhead; exact hle a (by simp)
  have hcast : ((m + 600 - h : ℕ) : ℤ) = (m : ℤ) - (h : ℤ) + 600 := by omega
  have hmem_adm : m ∈ {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (l.headD 0) ∧
      (x : ℤ) - (l.headD 0 : ℤ) ∉ diffs l} := by
    refine ⟨hmpos, ?_, ?_, ?_⟩
    · intro hm; have := (hused m).mpr hm; simp [hm_nu] at this
    · rwa [hhead]
    · rw [hhead]; intro hzd
      have := (hdiff (m + 600 - h)).mpr ⟨(m : ℤ) - (h : ℤ), hzd, hcast⟩
      simp [hm_nd] at this
  have hnext : next l = m := by
    apply le_antisymm (Nat.sInf_le hmem_adm)
    apply le_csInf ⟨m, hmem_adm⟩
    intro x hx
    by_contra hlt
    push Not at hlt
    have hxpos : 1 ≤ x := hx.1
    have hxpow : x < 1 + 2 ^ 10 := by omega
    have hbx := allBlockedPow_sound hblk hxpos hxpow hlt
    unfold blocked at hbx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbx
    rcases hbx with (hu_x | hg_x) | hd_x
    · exact hx.2.1 ((hused x).mp hu_x)
    · have := hx.2.2.1; rw [hhead] at this; omega
    · rcases (hdiff (x + 600 - h)).mp hd_x with ⟨z, hz, hzx⟩
      have hxle : x ≤ 600 := by omega
      have hzeq : z = (x : ℤ) - (h : ℤ) := by omega
      subst hzeq
      exact hx.2.2.2 (by rwa [hhead])
  refine ⟨hnext, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hmle; exact hle x hx']
  · intro x
    rw [testBit_addBit, Bool.or_eq_true, decide_eq_true_eq, hused, List.mem_cons, or_comm]
  · intro x
    rw [testBit_addBit, Bool.or_eq_true, decide_eq_true_eq, hdiff, diffs_cons_of_ne_nil m hne, hhead]
    constructor
    · rintro (⟨z, hz, hzx⟩ | rfl)
      · exact ⟨z, List.mem_cons_of_mem _ hz, hzx⟩
      · exact ⟨(m : ℤ) - (h : ℤ), List.mem_cons_self, hcast⟩
    · rintro ⟨z, hz, hzx⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inr (by omega)
      · exact Or.inl ⟨z, hz', hzx⟩

private lemma step_iter_sound {k h u d : ℕ} {ms : List ℕ}
    (hv : Valid h u d (terms k)) (hc : checkSeq h u d ms = true) :
    ∀ j : ℕ, j < ms.length → terms (k + j + 1) = ms.getD j 0 :: terms (k + j) := by
  induction ms generalizing k h u d with
  | nil => intro j hj; simp at hj
  | cons m ms ih =>
    simp only [checkSeq, Bool.and_eq_true] at hc
    rcases step_sound hv hc.1 with ⟨hnext, hv'⟩
    have htk1 : terms (k + 1) = m :: terms k := by simp [terms, hnext]
    intro j hj
    cases j with
    | zero => simpa using htk1
    | succ j' =>
      have hv1 : Valid m (u ||| (1 <<< m)) (d ||| (1 <<< (m + 600 - h))) (terms (k + 1)) := by
        rwa [htk1]
      have hres := ih hv1 hc.2 j' (by simpa using hj)
      have e1 : k + 1 + j' + 1 = k + (j' + 1) + 1 := by omega
      have e2 : k + 1 + j' = k + (j' + 1) := by omega
      rw [e1, e2] at hres
      simpa using hres

private def c0 : List ℕ := [4, 8, 6, 3, 9, 12, 20, 5, 10, 22, 11, 33, 15, 24, 14, 7, 21, 28, 16, 26, 13, 39, 18, 34, 17, 51, 27, 42, 36, 32]
private lemma chk0 : checkSeq 2 6 (1 <<< 601) c0 = true := by decide
private def c1 : List ℕ := [50, 25, 45, 40, 64, 30, 55, 35, 56, 48, 75, 66, 38, 19, 57, 76, 44, 72, 46, 23, 69, 92, 52, 65, 95, 60, 93, 31, 62, 94]
private lemma chk1 : checkSeq 32 2256846894661630 71584509643959966863615697427931950493537641246594713982830845771656452059103087411514935025210391488358932452177216625539303246998725223617410773944799619012736870206834811842635927857922048 c1 = true := by decide
private lemma adv0 : advance 2 6 (1 <<< 601) c0 = (32, 2256846894661630, 71584509643959966863615697427931950493537641246594713982830845771656452059103087411514935025210391488358932452177216625539303246998725223617410773944799619012736870206834811842635927857922048) := by decide
private def c2 : List ℕ := [47, 141, 54, 90, 63, 49, 84, 68, 85, 125, 70, 112, 58, 29, 87, 116, 74, 37, 111, 78, 117, 81, 126, 77, 88, 132, 80, 128, 82, 41]
private lemma chk2 : checkSeq 94 74276521141733008590638153726 293277157644929175940360328284733685409591121491461552084558343632744355395519842742677777841255731939635402458224057734872938863118311441805260392703843887601487123266147202778712671020268912640 c2 = true := by decide
private lemma adv1 : advance 32 2256846894661630 71584509643959966863615697427931950493537641246594713982830845771656452059103087411514935025210391488358932452177216625539303246998725223617410773944799619012736870206834811842635927857922048 c1 = (94, 74276521141733008590638153726, 293277157644929175940360328284733685409591121491461552084558343632744355395519842742677777841255731939635402458224057734872938863118311441805260392703843887601487123266147202778712671020268912640) := by decide
private def c3 : List ℕ := [123, 164, 86, 43, 129, 99, 150, 100, 152, 96, 146, 73, 219, 102, 156, 91, 140, 118, 59, 177, 105, 160, 115, 175, 98, 154, 106, 53, 159, 108]
private lemma chk3 : checkSeq 41 2793505812960349741621946277491510932930558 82189701845024028783871324321016999234433118351503348329623722831363688295449438847582962556162529232027998900212515440250187597527820197668393673083106846906989900114620024798265766164366599489645639769260032 c3 = true := by decide
private lemma adv2 : advance 94 74276521141733008590638153726 293277157644929175940360328284733685409591121491461552084558343632744355395519842742677777841255731939635402458224057734872938863118311441805260392703843887601487123266147202778712671020268912640 c2 = (41, 2793505812960349741621946277491510932930558, 82189701845024028783871324321016999234433118351503348329623722831363688295449438847582962556162529232027998900212515440250187597527820197668393673083106846906989900114620024798265766164366599489645639769260032) := by decide
private def c4 : List ℕ := [165, 121, 187, 119, 182, 122, 61, 183, 114, 176, 110, 174, 104, 169, 130, 198, 124, 194, 97, 291, 120, 189, 261, 135, 210, 134, 67, 201, 138, 214]
private lemma chk4 : checkSeq 108 842498333348696971709292614749044456500600406193164503497752707070 370149158975053280764130407806182902398537479725237991904259242899889616462918821074821863137724051699144644897122717605613209052776837588675217924091783100269201876787727966804505962990584511270873318131043074897818603749376 c4 = true := by decide
private lemma adv3 : advance 41 2793505812960349741621946277491510932930558 82189701845024028783871324321016999234433118351503348329623722831363688295449438847582962556162529232027998900212515440250187597527820197668393673083106846906989900114620024798265766164366599489645639769260032 c3 = (108, 842498333348696971709292614749044456500600406193164503497752707070, 370149158975053280764130407806182902398537479725237991904259242899889616462918821074821863137724051699144644897122717605613209052776837588675217924091783100269201876787727966804505962990584511270873318131043074897818603749376) := by decide
private def c5 : List ℕ := [107, 321, 144, 222, 136, 216, 158, 79, 237, 147, 224, 133, 217, 186, 148, 185, 270, 142, 71, 213, 284, 162, 243, 168, 255, 145, 235, 155, 248, 166]
private lemma chk5 : checkSeq 214 3978585894983639992838046714281379712694278608605435269299258125016653869000303216427006 104187725513748093272047168571015785561416251850967417322636641016298077027809045179300877983428195267280799169769522999092664892336536614700401750266727277586334484667969338701203913515358696821368180498408015747397665889296389967957721088 c5 = true := by decide
private lemma adv4 : advance 108 842498333348696971709292614749044456500600406193164503497752707070 370149158975053280764130407806182902398537479725237991904259242899889616462918821074821863137724051699144644897122717605613209052776837588675217924091783100269201876787727966804505962990584511270873318131043074897818603749376 c4 = (214, 3978585894983639992838046714281379712694278608605435269299258125016653869000303216427006, 104187725513748093272047168571015785561416251850967417322636641016298077027809045179300877983428195267280799169769522999092664892336536614700401750266727277586334484667969338701203913515358696821368180498408015747397665889296389967957721088) := by decide
private def c6 : List ℕ := [83, 249, 153, 252, 171, 266, 161, 253, 341, 143, 234, 170, 268, 180, 276, 172, 215, 315, 190, 292, 178, 89, 267, 356, 184, 288, 188, 296, 202, 101]
private lemma chk6 : checkSeq 166 4271974075851490659245247902848050650825880083688945575045321278761040371150968182346400453885950 109248852656029047690771647621106466010497070451844346269152730909058713988539025321974169764461037355395998342238212909827892532980952152544927105321581950879794489094745900815599272424930697595667501925376509741376148810258299354580248948637696 c6 = true := by decide
private lemma adv5 : advance 214 3978585894983639992838046714281379712694278608605435269299258125016653869000303216427006 104187725513748093272047168571015785561416251850967417322636641016298077027809045179300877983428195267280799169769522999092664892336536614700401750266727277586334484667969338701203913515358696821368180498408015747397665889296389967957721088 c5 = (166, 4271974075851490659245247902848050650825880083688945575045321278761040371150968182346400453885950, 109248852656029047690771647621106466010497070451844346269152730909058713988539025321974169764461037355395998342238212909827892532980952152544927105321581950879794489094745900815599272424930697595667501925376509741376148810258299354580248948637696) := by decide
private def c7 : List ℕ := [303, 192, 297, 195, 305, 220, 332, 196, 310, 204, 320, 200, 324, 206, 103, 309, 225, 336, 203, 322, 207, 327, 109, 218, 344, 212, 265, 380, 205, 328]
private lemma chk7 : checkSeq 101 146788390917187656158007037069912622170307228127936258031616403793822153030102720365937386968898121282617342 109248852657619214346810648747934269782112931922869776906856166848204404307257294331468676891575845601560772329992930749897246390530152474564695707100987812737581811092706924821254794912695993057515694731990587737115954081452599036580103341473792 c7 = true := by decide
private lemma adv6 : advance 166 4271974075851490659245247902848050650825880083688945575045321278761040371150968182346400453885950 109248852656029047690771647621106466010497070451844346269152730909058713988539025321974169764461037355395998342238212909827892532980952152544927105321581950879794489094745900815599272424930697595667501925376509741376148810258299354580248948637696 c6 = (101, 146788390917187656158007037069912622170307228127936258031616403793822153030102720365937386968898121282617342, 109248852657619214346810648747934269782112931922869776906856166848204404307257294331468676891575845601560772329992930749897246390530152474564695707100987812737581811092706924821254794912695993057515694731990587737115954081452599036580103341473792) := by decide
private def c8 : List ℕ := [230, 355, 260, 377, 208, 338, 226, 113, 339, 231, 352, 209, 342, 250, 378, 228, 357, 238, 370, 232, 368, 244, 382, 191, 573, 240, 375, 245, 385, 264]
private lemma chk8 : checkSeq 328 2462625534099031381957186447742572960522705523605284711748246896921092195405401072316166665390700983966169059819518 109702277639055044437448079163998033494296159642332105902033985858224952172205902163573860474840575437105559699401892927066499202030894463373718184655332746611597018234646463142414170469259479161527562457974899512634716828900661855575343909306368 c8 = true := by decide
private lemma adv7 : advance 101 146788390917187656158007037069912622170307228127936258031616403793822153030102720365937386968898121282617342 109248852657619214346810648747934269782112931922869776906856166848204404307257294331468676891575845601560772329992930749897246390530152474564695707100987812737581811092706924821254794912695993057515694731990587737115954081452599036580103341473792 c7 = (328, 2462625534099031381957186447742572960522705523605284711748246896921092195405401072316166665390700983966169059819518, 109702277639055044437448079163998033494296159642332105902033985858224952172205902163573860474840575437105559699401892927066499202030894463373718184655332746611597018234646463142414170469259479161527562457974899512634716828900661855575343909306368) := by decide
private def c9 : List ℕ := [405, 246, 390, 236, 295, 440, 254, 127, 381, 258, 406, 242, 392, 539, 259, 413, 273, 416, 221, 374, 275, 430, 256, 408, 262, 131, 393, 300, 456]
private lemma chk9 : checkSeq 264 30916300184138066757562815127455898754391418637651479989350002599162370438816246466474497210684869689165175503218148262485392849124930063600347038357295739303775338300964862 40874809539271061742722513162994453833061401814165763025975977848977580500368752436589929492100605080945999723071894227483674122710792724836927232490429718953006459522112066362836281673301107452224539385013998470495379458181723224214464461292664054859121085320229303042284781670274744691254624256 c9 = true := by decide
private lemma adv8 : advance 328 2462625534099031381957186447742572960522705523605284711748246896921092195405401072316166665390700983966169059819518 109702277639055044437448079163998033494296159642332105902033985858224952172205902163573860474840575437105559699401892927066499202030894463373718184655332746611597018234646463142414170469259479161527562457974899512634716828900661855575343909306368 c8 = (264, 30916300184138066757562815127455898754391418637651479989350002599162370438816246466474497210684869689165175503218148262485392849124930063600347038357295739303775338300964862, 40874809539271061742722513162994453833061401814165763025975977848977580500368752436589929492100605080945999723071894227483674122710792724836927232490429718953006459522112066362836281673301107452224539385013998470495379458181723224214464461292664054859121085320229303042284781670274744691254624256) := by decide

private def tailSeq : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9

private def fullSeq : List ℕ := [1, 2] ++ tailSeq

private lemma fullSeq_eq : fullSeq = [1, 2] ++ tailSeq := rfl

private lemma c0_len : c0.length = 30 := by decide
private lemma c1_len : c1.length = 30 := by decide
private lemma c2_len : c2.length = 30 := by decide
private lemma c3_len : c3.length = 30 := by decide
private lemma c4_len : c4.length = 30 := by decide
private lemma c5_len : c5.length = 30 := by decide
private lemma c6_len : c6.length = 30 := by decide
private lemma c7_len : c7.length = 30 := by decide
private lemma c8_len : c8.length = 30 := by decide
private lemma c9_len : c9.length = 29 := by decide

private lemma tailSeq_len : tailSeq.length = 299 := by
  simp only [tailSeq, List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len, c5_len, c6_len, c7_len, c8_len, c9_len]

private lemma fullSeq_len : fullSeq.length = 301 := by
  simp only [fullSeq, List.length_append, List.length_cons, List.length_nil, tailSeq_len]

private lemma checkSeq_tail : checkSeq 2 6 (1 <<< 601) tailSeq = true := by
  have h01 : checkSeq 2 6 (1 <<< 601) (c0 ++ c1) = true :=
    checkSeq_append chk0 (by rw [adv0]; exact chk1)
  have a01 : advance 2 6 (1 <<< 601) (c0 ++ c1) = advance 32 2256846894661630 71584509643959966863615697427931950493537641246594713982830845771656452059103087411514935025210391488358932452177216625539303246998725223617410773944799619012736870206834811842635927857922048 c1 := by rw [advance_append, adv0]
  have h012 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1) ++ c2) = true :=
    checkSeq_append h01 (by rw [a01, adv1]; exact chk2)
  have a012 : advance 2 6 (1 <<< 601) ((c0 ++ c1) ++ c2) = advance 94 74276521141733008590638153726 293277157644929175940360328284733685409591121491461552084558343632744355395519842742677777841255731939635402458224057734872938863118311441805260392703843887601487123266147202778712671020268912640 c2 := by
    rw [advance_append, a01, adv1]
  have h0123 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2) ++ c3) = true :=
    checkSeq_append h012 (by rw [a012, adv2]; exact chk3)
  have a0123 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2) ++ c3) = advance 41 2793505812960349741621946277491510932930558 82189701845024028783871324321016999234433118351503348329623722831363688295449438847582962556162529232027998900212515440250187597527820197668393673083106846906989900114620024798265766164366599489645639769260032 c3 := by
    rw [advance_append, a012, adv2]
  have h01234 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3) ++ c4) = true :=
    checkSeq_append h0123 (by rw [a0123, adv3]; exact chk4)
  have a01234 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3) ++ c4) = advance 108 842498333348696971709292614749044456500600406193164503497752707070 370149158975053280764130407806182902398537479725237991904259242899889616462918821074821863137724051699144644897122717605613209052776837588675217924091783100269201876787727966804505962990584511270873318131043074897818603749376 c4 := by
    rw [advance_append, a0123, adv3]
  have h012345 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4) ++ c5) = true :=
    checkSeq_append h01234 (by rw [a01234, adv4]; exact chk5)
  have a012345 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4) ++ c5) = advance 214 3978585894983639992838046714281379712694278608605435269299258125016653869000303216427006 104187725513748093272047168571015785561416251850967417322636641016298077027809045179300877983428195267280799169769522999092664892336536614700401750266727277586334484667969338701203913515358696821368180498408015747397665889296389967957721088 c5 := by
    rw [advance_append, a01234, adv4]
  have h0123456 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) ++ c6) = true :=
    checkSeq_append h012345 (by rw [a012345, adv5]; exact chk6)
  have a0123456 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) ++ c6) = advance 166 4271974075851490659245247902848050650825880083688945575045321278761040371150968182346400453885950 109248852656029047690771647621106466010497070451844346269152730909058713988539025321974169764461037355395998342238212909827892532980952152544927105321581950879794489094745900815599272424930697595667501925376509741376148810258299354580248948637696 c6 := by
    rw [advance_append, a012345, adv5]
  have h01234567 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) ++ c7) = true :=
    checkSeq_append h0123456 (by rw [a0123456, adv6]; exact chk7)
  have a01234567 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) ++ c7) = advance 101 146788390917187656158007037069912622170307228127936258031616403793822153030102720365937386968898121282617342 109248852657619214346810648747934269782112931922869776906856166848204404307257294331468676891575845601560772329992930749897246390530152474564695707100987812737581811092706924821254794912695993057515694731990587737115954081452599036580103341473792 c7 := by
    rw [advance_append, a0123456, adv6]
  have h012345678 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) ++ c8) = true :=
    checkSeq_append h01234567 (by rw [a01234567, adv7]; exact chk8)
  have a012345678 : advance 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) ++ c8) = advance 328 2462625534099031381957186447742572960522705523605284711748246896921092195405401072316166665390700983966169059819518 109702277639055044437448079163998033494296159642332105902033985858224952172205902163573860474840575437105559699401892927066499202030894463373718184655332746611597018234646463142414170469259479161527562457974899512634716828900661855575343909306368 c8 := by
    rw [advance_append, a01234567, adv7]
  have h0123456789 : checkSeq 2 6 (1 <<< 601) ((c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) ++ c9) = true :=
    checkSeq_append h012345678 (by rw [a012345678, adv8]; exact chk9)
  simpa [tailSeq, List.append_assoc] using h0123456789

private lemma valid_zero : Valid 2 6 (1 <<< 601) (terms 0) := by
  refine ⟨by simp [terms], by simp [terms], ?_, ?_, ?_⟩
  · intro x hx; simp [terms] at hx; omega
  · intro x
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h1 : x = 1
    · subst h1; decide
    · by_cases h2 : x = 2
      · subst h2; decide
      · have h6 : (6 : ℕ) = 0 ||| (1 <<< 1) ||| (1 <<< 2) := by decide
        rw [h6, testBit_addBit, testBit_addBit]
        simp [h1, h2]
  · intro x
    have h601 : ((1 <<< 601) : ℕ) = 0 ||| (1 <<< 601) := by rw [Nat.zero_or]
    rw [h601, testBit_addBit]
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, terms, diffs,
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; exact ⟨1, rfl, by norm_num⟩
    · rintro ⟨z, rfl, hz⟩; omega

private lemma terms_rev_eq (k : ℕ) (hk : k ≤ 299) :
    (terms k).reverse = fullSeq.take (k + 2) := by
  induction k with
  | zero => simp [terms, fullSeq_eq]
  | succ k ih =>
    have hstep := step_iter_sound valid_zero checkSeq_tail k (by rw [tailSeq_len]; omega)
    simp only [zero_add] at hstep
    rw [hstep, List.reverse_cons, ih (by omega)]
    have hlen : k + 2 < fullSeq.length := by rw [fullSeq_len]; omega
    conv_rhs => rw [show k + 1 + 2 = (k + 2) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
    have hval : tailSeq.getD k 0 = fullSeq[k + 2] := by
      have hget : ([1, 2] ++ tailSeq).getD (k + 2) 0 = tailSeq.getD k 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [← hget]
      change fullSeq.getD (k + 2) 0 = fullSeq[k + 2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    rw [hval]

private def isAllowed (n : ℕ) : Bool :=
  n == 1 || n == 2 || n == 15 || n == 32 || n == 100 || n == 115 || n == 300 || n == 720

private def checkFPList (start : ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => (!(v == start) || isAllowed start) && checkFPList (start + 1) vs

private lemma checkFPList_append {start : ℕ} {xs ys : List ℕ}
    (hx : checkFPList start xs = true) (hy : checkFPList (start + xs.length) ys = true) :
    checkFPList start (xs ++ ys) = true := by
  induction xs generalizing start with
  | nil => simpa using hy
  | cons v vs ih =>
    simp only [List.cons_append, checkFPList, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2 (by rwa [show start + 1 + vs.length = start + (vs.length + 1) by omega])⟩

private lemma checkFPList_getD {start : ℕ} {xs : List ℕ} (h : checkFPList start xs = true)
    {i : ℕ} (hi : i < xs.length) :
    (!(xs.getD i 0 == start + i) || isAllowed (start + i)) = true := by
  induction xs generalizing start i with
  | nil => simp at hi
  | cons v vs ih =>
    simp only [checkFPList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have := ih h.2 (by simpa using hi)
      rwa [show start + 1 + i' = start + (i' + 1) by omega] at this

private lemma fp_c0 : checkFPList 3 c0 = true := by decide
private lemma fp_c1 : checkFPList 33 c1 = true := by decide
private lemma fp_c2 : checkFPList 63 c2 = true := by decide
private lemma fp_c3 : checkFPList 93 c3 = true := by decide
private lemma fp_c4 : checkFPList 123 c4 = true := by decide
private lemma fp_c5 : checkFPList 153 c5 = true := by decide
private lemma fp_c6 : checkFPList 183 c6 = true := by decide
private lemma fp_c7 : checkFPList 213 c7 = true := by decide
private lemma fp_c8 : checkFPList 243 c8 = true := by decide
private lemma fp_c9 : checkFPList 273 c9 = true := by decide

private lemma fp_all : checkFPList 1 fullSeq = true := by
  have hbase : checkFPList 1 [1, 2] = true := by decide
  have h01 := checkFPList_append fp_c0 (by rw [c0_len]; exact fp_c1)
  have h02 := checkFPList_append h01 (by rw [List.length_append, c0_len, c1_len]; exact fp_c2)
  have h03 := checkFPList_append h02 (by simp only [List.length_append, c0_len, c1_len, c2_len]; exact fp_c3)
  have h04 := checkFPList_append h03 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len]; exact fp_c4)
  have h05 := checkFPList_append h04 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len]; exact fp_c5)
  have h06 := checkFPList_append h05 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len, c5_len]; exact fp_c6)
  have h07 := checkFPList_append h06 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len, c5_len, c6_len]; exact fp_c7)
  have h08 := checkFPList_append h07 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len, c5_len, c6_len, c7_len]; exact fp_c8)
  have h09 := checkFPList_append h08 (by simp only [List.length_append, c0_len, c1_len, c2_len, c3_len, c4_len, c5_len, c6_len, c7_len, c8_len]; exact fp_c9)
  exact checkFPList_append hbase (by change checkFPList 3 tailSeq = true; exact h09)

end OMA_a354727_R1_H4_R1_H1

open OMA_a354727_R1_H4_R1_H1 OMA.S_oeis_a354727 in
theorem OMA.solution : OMA.R_oeis_a354727_R1_H4_R1.H1 := by
  intro n hlo hle hfix
  have han : OMA.S_oeis_a354727.a n = fullSeq.getD (n - 1) 0 := by
    unfold OMA.S_oeis_a354727.a
    have hne : n ≠ 0 := by omega
    simp only [hne, ite_false]
    by_cases hlast : n ≤ 300
    · have htake : (terms n).reverse.getD (n - 1) 0 = (terms (n - 1)).reverse.getD (n - 1) 0 := by
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, terms, List.reverse_cons]
          have hm_len : m < (terms m).reverse.length := by
            rw [terms_rev_eq m (by omega), List.length_take, fullSeq_len]; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_len]
      rw [htake, terms_rev_eq (n - 1) (by omega)]
      have hlt : n - 1 < (n - 1) + 2 := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    · have hn301 : n = 301 := by omega
      subst hn301
      have hrev : (terms 301).reverse = (terms 299).reverse ++ [OMA.S_oeis_a354727.next (terms 299), OMA.S_oeis_a354727.next (terms 300)] := by
        change (OMA.S_oeis_a354727.next (terms 300) :: OMA.S_oeis_a354727.next (terms 299) :: terms 299).reverse = _
        simp [List.reverse_cons, List.append_assoc]
      have hm_len : 300 < (terms 299).reverse.length := by
        rw [terms_rev_eq 299 (by omega), List.length_take, fullSeq_len]; omega
      rw [hrev]
      have hget : ((terms 299).reverse ++ [OMA.S_oeis_a354727.next (terms 299), OMA.S_oeis_a354727.next (terms 300)]).getD 300 0 = (terms 299).reverse.getD 300 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_len]
      rw [hget, terms_rev_eq 299 (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 300 < 299 + 2), ← List.getD_eq_getElem?_getD]
  rw [han] at hfix
  have hlen : n - 1 < fullSeq.length := by rw [fullSeq_len]; omega
  have hok := checkFPList_getD fp_all hlen
  have hidx : 1 + (n - 1) = n := by omega
  rw [hidx, hfix] at hok
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, isAllowed, Bool.or_eq_true, beq_iff_eq] at hok
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hok with ((((((h | h) | h) | h) | h) | h) | h) | h <;> simp [h]
