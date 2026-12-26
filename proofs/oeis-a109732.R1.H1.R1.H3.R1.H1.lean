import OMAReductions.R_oeis_a109732_R1_H1_R1_H3_R1

/-!
# Proof of `oeis-a109732.R1.H1.R1.H3.R1.H1`

Verifies that for every `18 ≤ n ≤ 318` with `n % 4 = 1`, the `3x - 1` map drops strictly
below `n` in `k > 0` steps, certified via 5-step concrete waypoints (zero deep nesting) across
15 chunk-5 `decide` lemmas.
-/

namespace OMA.P_oeis_a109732_R1_H1_R1_H3_R1_H1

private def step3 (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x - 1

private lemma step3_eq (x : ℕ) :
    (if Even x then x / 2 else 3 * x - 1) = step3 x := by
  unfold step3
  by_cases h : Even x
  · rw [if_pos h, if_pos (Nat.even_iff.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (Nat.even_iff.mpr hm))]

private def iterStep : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => iterStep k (step3 x)

private lemma iterStep_eq : ∀ k x, iterStep k x = step3^[k] x
  | 0, _ => rfl
  | k + 1, x => iterStep_eq k (step3 x)

private def checkWaypoints (target : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => decide (cur < target)
  | cur, (d, nxt) :: rest =>
    decide (0 < d) && decide (iterStep d cur = nxt) && checkWaypoints target nxt rest

private lemma checkWaypoints_sound (target : ℕ) : ∀ wps cur,
    wps ≠ [] → checkWaypoints target cur wps = true →
    ∃ k, 0 < k ∧ step3^[k] cur < target
  | [], _, hne, _ => absurd rfl hne
  | (d, nxt) :: rest, cur, _, hchk => by
    simp only [checkWaypoints, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hd0, hstep⟩, hrest⟩ := hchk
    rw [iterStep_eq] at hstep
    cases rest with
    | nil =>
      simp only [checkWaypoints, decide_eq_true_eq] at hrest
      exact ⟨d, hd0, hstep.symm ▸ hrest⟩
    | cons p ps =>
      obtain ⟨k2, hk2, hlt2⟩ := checkWaypoints_sound target (p :: ps) nxt (by simp) hrest
      refine ⟨k2 + d, by omega, ?_⟩
      rw [Function.iterate_add_apply, hstep]
      exact hlt2

private def checkAll : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | lo, (n, wps) :: rest =>
    decide (n = lo) && decide (wps ≠ []) && checkWaypoints lo lo wps && checkAll (lo + 4) rest

private lemma checkAll_sound : ∀ (lo : ℕ) (L : List (ℕ × List (ℕ × ℕ))),
    checkAll lo L = true → ∀ n, lo ≤ n → n < lo + 4 * L.length → n % 4 = lo % 4 →
    ∃ k, 0 < k ∧ step3^[k] n < n
  | _, [], _, _, _, hhi, _ => by simp at hhi; omega
  | lo, (m, wps) :: rest, hc, n, hlo, hhi, hmod => by
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨_, hne⟩, hwp⟩, hrest⟩ := hc
    by_cases heq : n = lo
    · subst heq
      exact checkWaypoints_sound n wps n hne hwp
    · exact checkAll_sound (lo + 4) rest hrest n (by omega)
        (by simp only [List.length_cons] at hhi; omega) (by omega)

private def wC0 : List (ℕ × List (ℕ × ℕ)) := [(21, [(5, 23), (3, 17)]), (25, [(5, 164), (5, 182), (5, 34), (1, 17)]), (29, [(5, 32), (1, 16)]), (33, [(5, 218), (5, 244), (5, 272), (4, 17)]), (37, [(5, 41), (5, 272), (3, 34)])]
private lemma wC0_len : wC0.length = 5 := rfl
private lemma wC0_ok : checkAll 21 wC0 = true := by decide
private def wC1 : List (ℕ × List (ℕ × ℕ)) := [(41, [(5, 272), (3, 34)]), (45, [(5, 50), (1, 25)]), (49, [(5, 326), (5, 61), (5, 68), (1, 34)]), (53, [(5, 59), (3, 44)]), (57, [(5, 380), (5, 71), (3, 53)])]
private lemma wC1_len : wC1.length = 5 := rfl
private lemma wC1_ok : checkAll 41 wC1 = true := by decide
private def wC2 : List (ℕ × List (ℕ × ℕ)) := [(61, [(5, 68), (1, 34)]), (65, [(5, 434), (5, 487), (5, 547), (5, 614), (5, 115), (4, 43)]), (69, [(5, 77), (5, 86), (1, 43)]), (73, [(5, 488), (3, 61)]), (77, [(5, 86), (1, 43)])]
private lemma wC2_len : wC2.length = 5 := rfl
private lemma wC2_ok : checkAll 61 wC2 = true := by decide
private def wC3 : List (ℕ × List (ℕ × ℕ)) := [(81, [(5, 542), (5, 608), (3, 76)]), (85, [(5, 95), (3, 71)]), (89, [(5, 596), (5, 668), (5, 125), (5, 140), (1, 70)]), (93, [(5, 104), (1, 52)]), (97, [(5, 650), (5, 730), (5, 820), (5, 920), (5, 172), (1, 86)])]
private lemma wC3_len : wC3.length = 5 := rfl
private lemma wC3_ok : checkAll 81 wC3 = true := by decide
private def wC4 : List (ℕ × List (ℕ × ℕ)) := [(101, [(5, 113), (5, 758), (5, 142), (1, 71)]), (105, [(5, 704), (3, 88)]), (109, [(5, 122), (1, 61)]), (113, [(5, 758), (5, 142), (1, 71)]), (117, [(5, 131), (3, 98)])]
private lemma wC4_len : wC4.length = 5 := rfl
private lemma wC4_ok : checkAll 101 wC4 = true := by decide
private def wC5 : List (ℕ × List (ℕ × ℕ)) := [(121, [(5, 812), (5, 152), (1, 76)]), (125, [(5, 140), (1, 70)]), (129, [(5, 866), (5, 973), (5, 1094), (5, 205), (5, 230), (1, 115)]), (133, [(5, 149), (5, 167), (3, 125)]), (137, [(5, 920), (3, 115)])]
private lemma wC5_len : wC5.length = 5 := rfl
private lemma wC5_ok : checkAll 121 wC5 = true := by decide
private def wC6 : List (ℕ × List (ℕ × ℕ)) := [(141, [(5, 158), (1, 79)]), (145, [(5, 974), (5, 1094), (5, 205), (5, 230), (1, 115)]), (149, [(5, 167), (3, 125)]), (153, [(5, 1028), (5, 1154), (5, 1297), (5, 8750), (5, 9842), (5, 11071), (5, 12454), (5, 2335), (5, 2626), (5, 2953), (5, 19928), (5, 3736), (5, 700), (5, 131)]), (157, [(5, 176), (1, 88)])]
private lemma wC6_len : wC6.length = 5 := rfl
private lemma wC6_ok : checkAll 141 wC6 = true := by decide
private def wC7 : List (ℕ × List (ℕ × ℕ)) := [(161, [(5, 1082), (5, 1216), (3, 152)]), (165, [(5, 185), (5, 1244), (5, 233), (5, 1568), (4, 98)]), (169, [(5, 1136), (3, 142)]), (173, [(5, 194), (1, 97)]), (177, [(5, 1190), (5, 223), (3, 167)])]
private lemma wC7_len : wC7.length = 5 := rfl
private lemma wC7_ok : checkAll 161 wC7 = true := by decide
private def wC8 : List (ℕ × List (ℕ × ℕ)) := [(181, [(5, 203), (3, 152)]), (185, [(5, 1244), (5, 233), (5, 1568), (4, 98)]), (189, [(5, 212), (1, 106)]), (193, [(5, 1298), (5, 1459), (5, 1640), (5, 307), (4, 115)]), (197, [(5, 221), (5, 248), (1, 124)])]
private lemma wC8_len : wC8.length = 5 := rfl
private lemma wC8_ok : checkAll 181 wC8 = true := by decide
private def wC9 : List (ℕ × List (ℕ × ℕ)) := [(201, [(5, 1352), (3, 169)]), (205, [(5, 230), (1, 115)]), (209, [(5, 1406), (5, 1580), (5, 296), (1, 148)]), (213, [(5, 239), (3, 179)]), (217, [(5, 1460), (5, 1640), (3, 205)])]
private lemma wC9_len : wC9.length = 5 := rfl
private lemma wC9_ok : checkAll 201 wC9 = true := by decide
private def wC10 : List (ℕ × List (ℕ × ℕ)) := [(221, [(5, 248), (1, 124)]), (225, [(5, 1514), (5, 1702), (5, 319), (5, 358), (1, 179)]), (229, [(5, 257), (5, 1730), (5, 1945), (5, 13124), (5, 14762), (5, 16606), (5, 18680), (5, 3502), (5, 3938), (5, 4429), (5, 4982), (5, 934), (5, 175)]), (233, [(5, 1568), (3, 196)]), (237, [(5, 266), (1, 133)])]
private lemma wC10_len : wC10.length = 5 := rfl
private lemma wC10_ok : checkAll 221 wC10 = true := by decide
private def wC11 : List (ℕ × List (ℕ × ℕ)) := [(241, [(5, 1622), (5, 304), (1, 152)]), (245, [(5, 275), (3, 206)]), (249, [(5, 1676), (5, 314), (1, 157)]), (253, [(5, 284), (1, 142)]), (257, [(5, 1730), (5, 1945), (5, 13124), (5, 14762), (5, 16606), (5, 18680), (5, 3502), (5, 3938), (5, 4429), (5, 4982), (5, 934), (5, 175)])]
private lemma wC11_len : wC11.length = 5 := rfl
private lemma wC11_ok : checkAll 241 wC11 = true := by decide
private def wC12 : List (ℕ × List (ℕ × ℕ)) := [(261, [(5, 293), (5, 329), (5, 2216), (5, 415), (5, 466), (1, 233)]), (265, [(5, 1784), (3, 223)]), (269, [(5, 302), (1, 151)]), (273, [(5, 1838), (5, 2066), (5, 2323), (5, 2612), (5, 2936), (5, 550), (4, 206)]), (277, [(5, 311), (3, 233)])]
private lemma wC12_len : wC12.length = 5 := rfl
private lemma wC12_ok : checkAll 261 wC12 = true := by decide
private def wC13 : List (ℕ × List (ℕ × ℕ)) := [(281, [(5, 1892), (5, 2126), (5, 2390), (5, 448), (1, 224)]), (285, [(5, 320), (1, 160)]), (289, [(5, 1946), (5, 2188), (5, 410), (1, 205)]), (293, [(5, 329), (5, 2216), (3, 277)]), (297, [(5, 2000), (3, 250)])]
private lemma wC13_len : wC13.length = 5 := rfl
private lemma wC13_ok : checkAll 281 wC13 = true := by decide
private def wC14 : List (ℕ × List (ℕ × ℕ)) := [(301, [(5, 338), (1, 169)]), (305, [(5, 2054), (5, 385), (5, 2594), (5, 2917), (5, 3281), (5, 22142), (5, 24908), (5, 4670), (5, 5252), (5, 5906), (5, 6643), (5, 7472), (5, 1400), (3, 175)]), (309, [(5, 347), (3, 260)]), (313, [(5, 2108), (5, 395), (3, 296)]), (317, [(5, 356), (1, 178)])]
private lemma wC14_len : wC14.length = 5 := rfl
private lemma wC14_ok : checkAll 301 wC14 = true := by decide

private lemma solve_step3 (n : ℕ) (hlo : 18 ≤ n) (hhi : n ≤ 318) (hmod : n % 4 = 1) :
    ∃ k, 0 < k ∧ step3^[k] n < n := by
  by_cases h0 : n < 41
  · exact checkAll_sound 21 wC0 wC0_ok n (by omega) (by rw [wC0_len]; omega) (by omega)
  ·
    by_cases h1 : n < 61
    · exact checkAll_sound 41 wC1 wC1_ok n (by omega) (by rw [wC1_len]; omega) (by omega)
    ·
      by_cases h2 : n < 81
      · exact checkAll_sound 61 wC2 wC2_ok n (by omega) (by rw [wC2_len]; omega) (by omega)
      ·
        by_cases h3 : n < 101
        · exact checkAll_sound 81 wC3 wC3_ok n (by omega) (by rw [wC3_len]; omega) (by omega)
        ·
          by_cases h4 : n < 121
          · exact checkAll_sound 101 wC4 wC4_ok n (by omega) (by rw [wC4_len]; omega) (by omega)
          ·
            by_cases h5 : n < 141
            · exact checkAll_sound 121 wC5 wC5_ok n (by omega) (by rw [wC5_len]; omega) (by omega)
            ·
              by_cases h6 : n < 161
              · exact checkAll_sound 141 wC6 wC6_ok n (by omega) (by rw [wC6_len]; omega) (by omega)
              ·
                by_cases h7 : n < 181
                · exact checkAll_sound 161 wC7 wC7_ok n (by omega) (by rw [wC7_len]; omega) (by omega)
                ·
                  by_cases h8 : n < 201
                  · exact checkAll_sound 181 wC8 wC8_ok n (by omega) (by rw [wC8_len]; omega) (by omega)
                  ·
                    by_cases h9 : n < 221
                    · exact checkAll_sound 201 wC9 wC9_ok n (by omega) (by rw [wC9_len]; omega) (by omega)
                    ·
                      by_cases h10 : n < 241
                      · exact checkAll_sound 221 wC10 wC10_ok n (by omega) (by rw [wC10_len]; omega) (by omega)
                      ·
                        by_cases h11 : n < 261
                        · exact checkAll_sound 241 wC11 wC11_ok n (by omega) (by rw [wC11_len]; omega) (by omega)
                        ·
                          by_cases h12 : n < 281
                          · exact checkAll_sound 261 wC12 wC12_ok n (by omega) (by rw [wC12_len]; omega) (by omega)
                          ·
                            by_cases h13 : n < 301
                            · exact checkAll_sound 281 wC13 wC13_ok n (by omega) (by rw [wC13_len]; omega) (by omega)
                            ·
                              exact checkAll_sound 301 wC14 wC14_ok n (by omega) (by rw [wC14_len]; omega) (by omega)

theorem solve : OMA.R_oeis_a109732_R1_H1_R1_H3_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨k, hk, hlt⟩ := solve_step3 n hlo hhi hmod
  refine ⟨k, hk, ?_⟩
  have hfun : (fun x : ℕ => if Even x then x / 2 else 3 * x - 1) = step3 := funext step3_eq
  rw [hfun]
  exact hlt

end OMA.P_oeis_a109732_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a109732_R1_H1_R1_H3_R1.H1 :=
  OMA.P_oeis_a109732_R1_H1_R1_H3_R1_H1.solve
