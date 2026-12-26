import OMAReductions.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Certified table proof of oeis-a211384.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.
Only 12 composite indices survive the modular exclusions in [26, 326] with
n % 4 = 1 and ¬ 3 ∣ n; every one has a prime divisor p with ¬ a (n / p) ∣ a (n - 1) + 1.
-/

open OMA.S_oeis_a211384

private def tbl : Array ℕ := #[
  0, 1, 3, 4, 6, 7, 12, 13, 18, 20,
  21, 22, 24, 25, 39, 56, 72, 73, 120, 121,
  126, 156, 198, 199, 216, 217, 225, 240, 312, 313,
  336, 337, 360, 396, 438, 455, 480, 481, 726, 800,
  882, 883, 936, 937, 990, 1120, 1194, 1195, 1296, 1300,
  1302, 1460, 1800, 1801, 1920, 2002, 2808, 2904, 3756, 3757,
  4032, 4033, 4044, 4680, 5040, 5075, 5148, 5149, 5256, 5572,
  6825, 6826, 8640, 8641, 8658, 8680, 8712, 8866, 14400, 14401,
  17640, 17760, 18543, 18544, 18720, 18907, 19677, 20032, 20790, 20791,
  23520, 23725, 23880, 24264, 25095, 25410, 25920, 25921, 27300, 27720,
  31248, 31249, 35040, 35041, 36000, 43680, 48627, 48628, 49920, 49921,
  54054, 55796, 56160, 56161, 58080, 58506, 60096, 60800, 67626, 68328,
  84672, 84678, 84693, 84768, 84924, 85064, 88920, 88921, 90720, 93700,
  137025, 137026, 154440, 155727, 169917, 171360, 173448, 173449, 183876, 183877,
  327600, 329820, 348126, 348150, 362880, 363706, 388845, 390000, 398268, 398269,
  416640, 416641, 418176, 419020, 478764, 478877, 489600, 489601, 518436, 518688,
  529200, 530335, 568320, 568321, 593376, 648648, 667584, 667585, 673920, 673925,
  680652, 682440, 708372, 708373, 721152, 733460, 748440, 751400, 810849, 810850,
  846720, 846721, 854100, 854996, 859680, 861952, 873504, 873664, 903420, 907920,
  914760, 914761, 1088640, 1088641, 1088682, 1136800, 1146600, 1146601, 1441440, 1441441,
  1531152, 1544700, 1593699, 1595048, 1681920, 1687413, 1787091, 1810900, 1836000, 1836054,
  1965600, 1965601, 2042334, 2047800, 2188260, 2190706, 2246400, 2247453, 2396208, 2419480,
  2432430, 2432725, 2510820, 2510821, 2527200, 2534560, 2695728, 2695729, 2787840, 2787841,
  2808288, 2872584, 2884608, 2884609, 3283200, 3287445, 3313674, 3341032, 3348072, 3348073,
  3810240, 3810241, 3810510, 3818400, 3895878, 3903900, 4153632, 4156350, 4161276, 4172400,
  4338264, 4338265, 4623840, 4627546, 4801734, 5293960, 5352480, 5352481, 5903100, 5903313,
  6577200, 6610560, 6988326, 6988327, 7567560, 7576807, 7786350, 7817416, 8156016, 8156017,
  9596160, 9596161, 9713088, 11388000, 11447634, 11481470, 12871320, 12871321, 13239144, 13345200,
  13759200, 13759201, 13852440, 13852441, 13925040, 14026320, 14622300, 14624246, 14878080, 14878130,
  15275652, 15345232, 15553800, 15553801, 16380000, 16384277, 16727256, 16742880, 17922105, 17924925,
  18748800, 18758740, 19998768, 19999360, 20072448
]

private theorem tbl_size : tbl.size = 305 := by decide +kernel

private def stepAux (t : Array ℕ) (n : ℕ) : ℕ :=
  let multiple := (List.range n).foldl (fun acc d =>
    if 0 < d ∧ n % d = 0 then Nat.lcm acc (t[d]?.getD 1) else acc) 1
  let last := t[n - 1]?.getD 0
  (last / multiple + 1) * multiple

private def checkStep (n : ℕ) : Bool :=
  tbl[n]?.getD 0 == stepAux tbl n

private theorem checkStep_all (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 304) : checkStep n = true := by
  have hall : (List.range 302).all (fun i => checkStep (i + 3)) = true := by decide +kernel
  have hmem : n - 3 ∈ List.range 302 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (n - 3) hmem
  rwa [show n - 3 + 3 = n by omega] at h

private theorem list_foldl_congr {α β : Type _} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h init a List.mem_cons_self]
    exact ih _ (fun acc x hx => h acc x (List.mem_cons_of_mem a hx))

private theorem getElem?_take_eq (arr : Array ℕ) (m i : ℕ)
    (h : arr.toList = tbl.toList.take m) (hi : i < m) : arr[i]? = tbl[i]? := by
  simp only [← Array.getElem?_toList, h, List.getElem?_take_of_lt hi]

private theorem terms_toList_eq (k : ℕ) (hk : k ≤ 302) :
    (terms k).toList = tbl.toList.take (k + 3) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep_eq : stepAux (terms k) (k + 3) = stepAux tbl (k + 3) := by
      unfold stepAux
      have hlast : (terms k)[k + 3 - 1]?.getD 0 = tbl[k + 3 - 1]?.getD 0 := by
        rw [getElem?_take_eq (terms k) (k + 3) (k + 3 - 1) ih' (by omega)]
      have hfold :
          (List.range (k + 3)).foldl (fun acc d =>
            if 0 < d ∧ (k + 3) % d = 0 then Nat.lcm acc ((terms k)[d]?.getD 1) else acc) 1 =
          (List.range (k + 3)).foldl (fun acc d =>
            if 0 < d ∧ (k + 3) % d = 0 then Nat.lcm acc (tbl[d]?.getD 1) else acc) 1 := by
        apply list_foldl_congr
        intro acc d hd
        have hlt : d < k + 3 := List.mem_range.mp hd
        rw [getElem?_take_eq (terms k) (k + 3) d ih' hlt]
      rw [hlast, hfold]
    have hchk : tbl[k + 3]?.getD 0 = stepAux tbl (k + 3) := by
      have h := checkStep_all (k + 3) (by omega) (by omega)
      simpa [checkStep] using h
    have hlt_sz : k + 3 < tbl.toList.length := by
      have := tbl_size
      simp only [Array.length_toList]
      omega
    have htake_succ : tbl.toList.take (k + 4) = tbl.toList.take (k + 3) ++ [tbl[k + 3]?.getD 0] := by
      rw [show k + 4 = (k + 3) + 1 by omega, List.take_add_one]
      have hget : tbl.toList[k + 3]? = some (tbl[k + 3]?.getD 0) := by
        rw [Array.getElem?_toList]
        have hsome : tbl[k + 3]? = some tbl.toList[k + 3] := by
          rw [← Array.getElem?_toList, List.getElem?_eq_getElem hlt_sz]
        rw [hsome, Option.getD_some]
      rw [hget]
      rfl
    change ((terms k).push (stepAux (terms k) (k + 3))).toList = tbl.toList.take (k + 4)
    rw [Array.toList_push, ih', hstep_eq, ← hchk, ← htake_succ]

private theorem a_eq_tbl (n : ℕ) (hn : n ≤ 304) : a n = tbl[n]?.getD 0 := by
  unfold a
  have hk : n - 2 ≤ 302 := by omega
  have hlt : n < n - 2 + 3 := by omega
  rw [getElem?_take_eq (terms (n - 2)) (n - 2 + 3) n (terms_toList_eq (n - 2) hk) hlt]

private def primeList : List ℕ := [29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317]
private def compList : List ℕ := [65, 85, 145, 161, 185, 205, 217, 221, 245, 265, 301, 305]

private theorem primeList_prime : ∀ x ∈ primeList, Nat.Prime x := by
  have h : primeList.all (fun x => decide (Nat.Prime x)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem classify_n (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 326) (h3 : ¬ 3 ∣ n)
    (h4 : n % 4 = 1) (h44 : n % 44 ≠ 33) (h66 : n % 66 ≠ 55)
    (h234 : n % 234 ≠ 91) (h418 : n % 418 ≠ 133) :
    n ∈ compList ∨ n ∈ primeList ∨ n = 49 ∨ n = 125 ∨ n = 169 ∨ n = 289 := by
  have hall : (List.range 301).all (fun i =>
      let m := 26 + i
      !(m % 4 == 1 && m % 3 != 0 && m % 44 != 33 && m % 66 != 55 && m % 234 != 91 && m % 418 != 133) ||
      (compList.contains m || primeList.contains m || m == 49 || m == 125 || m == 169 || m == 289)) = true := by
    decide +kernel
  have hmem : n - 26 ∈ List.range 301 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (n - 26) hmem
  have hm : 26 + (n - 26) = n := by omega
  have h3m : n % 3 ≠ 0 := by omega
  simp only [hm, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hbad | hgood
  · simp [h4, h3m, h44, h66, h234, h418] at hbad
  · simpa [or_assoc] using hgood

theorem OMA.solution : OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi _ hnpp _ h3 _ h4 h44 h66 h234 h418
  rcases classify_n n hlo hhi h3 h4 h44 h66 h234 h418 with hc | hp | rfl | rfl | rfl | rfl
  · simp only [compList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 65 / 5 = 13 by decide +kernel, show 65 - 1 = 64 by decide +kernel,
        a_eq_tbl 13 (by omega), a_eq_tbl 64 (by omega),
        show tbl[13]?.getD 0 = 25 by decide +kernel,
        show tbl[64]?.getD 0 = 5040 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 85 / 5 = 17 by decide +kernel, show 85 - 1 = 84 by decide +kernel,
        a_eq_tbl 17 (by omega), a_eq_tbl 84 (by omega),
        show tbl[17]?.getD 0 = 73 by decide +kernel,
        show tbl[84]?.getD 0 = 18720 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 145 / 5 = 29 by decide +kernel, show 145 - 1 = 144 by decide +kernel,
        a_eq_tbl 29 (by omega), a_eq_tbl 144 (by omega),
        show tbl[29]?.getD 0 = 313 by decide +kernel,
        show tbl[144]?.getD 0 = 362880 by decide +kernel]
      omega
    · refine ⟨7, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 161 / 7 = 23 by decide +kernel, show 161 - 1 = 160 by decide +kernel,
        a_eq_tbl 23 (by omega), a_eq_tbl 160 (by omega),
        show tbl[23]?.getD 0 = 199 by decide +kernel,
        show tbl[160]?.getD 0 = 529200 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 185 / 5 = 37 by decide +kernel, show 185 - 1 = 184 by decide +kernel,
        a_eq_tbl 37 (by omega), a_eq_tbl 184 (by omega),
        show tbl[37]?.getD 0 = 481 by decide +kernel,
        show tbl[184]?.getD 0 = 859680 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 205 / 5 = 41 by decide +kernel, show 205 - 1 = 204 by decide +kernel,
        a_eq_tbl 41 (by omega), a_eq_tbl 204 (by omega),
        show tbl[41]?.getD 0 = 883 by decide +kernel,
        show tbl[204]?.getD 0 = 1681920 by decide +kernel]
      omega
    · refine ⟨7, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 217 / 7 = 31 by decide +kernel, show 217 - 1 = 216 by decide +kernel,
        a_eq_tbl 31 (by omega), a_eq_tbl 216 (by omega),
        show tbl[31]?.getD 0 = 337 by decide +kernel,
        show tbl[216]?.getD 0 = 2246400 by decide +kernel]
      omega
    · refine ⟨13, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 221 / 13 = 17 by decide +kernel, show 221 - 1 = 220 by decide +kernel,
        a_eq_tbl 17 (by omega), a_eq_tbl 220 (by omega),
        show tbl[17]?.getD 0 = 73 by decide +kernel,
        show tbl[220]?.getD 0 = 2432430 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 245 / 5 = 49 by decide +kernel, show 245 - 1 = 244 by decide +kernel,
        a_eq_tbl 49 (by omega), a_eq_tbl 244 (by omega),
        show tbl[49]?.getD 0 = 1300 by decide +kernel,
        show tbl[244]?.getD 0 = 3895878 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 265 / 5 = 53 by decide +kernel, show 265 - 1 = 264 by decide +kernel,
        a_eq_tbl 53 (by omega), a_eq_tbl 264 (by omega),
        show tbl[53]?.getD 0 = 1801 by decide +kernel,
        show tbl[264]?.getD 0 = 7567560 by decide +kernel]
      omega
    · refine ⟨7, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 301 / 7 = 43 by decide +kernel, show 301 - 1 = 300 by decide +kernel,
        a_eq_tbl 43 (by omega), a_eq_tbl 300 (by omega),
        show tbl[43]?.getD 0 = 937 by decide +kernel,
        show tbl[300]?.getD 0 = 18748800 by decide +kernel]
      omega
    · refine ⟨5, by decide +kernel, by decide +kernel, ?_⟩
      rw [show 305 / 5 = 61 by decide +kernel, show 305 - 1 = 304 by decide +kernel,
        a_eq_tbl 61 (by omega), a_eq_tbl 304 (by omega),
        show tbl[61]?.getD 0 = 4033 by decide +kernel,
        show tbl[304]?.getD 0 = 20072448 by decide +kernel]
      omega
  · exact absurd (primeList_prime n hp).isPrimePow hnpp
  · exact absurd (show IsPrimePow 49 by
      rw [show (49 : ℕ) = 7 ^ 2 by decide +kernel]
      exact (by decide +kernel : Nat.Prime 7).isPrimePow.pow (by omega)) hnpp
  · exact absurd (show IsPrimePow 125 by
      rw [show (125 : ℕ) = 5 ^ 3 by decide +kernel]
      exact (by decide +kernel : Nat.Prime 5).isPrimePow.pow (by omega)) hnpp
  · exact absurd (show IsPrimePow 169 by
      rw [show (169 : ℕ) = 13 ^ 2 by decide +kernel]
      exact (by decide +kernel : Nat.Prime 13).isPrimePow.pow (by omega)) hnpp
  · exact absurd (show IsPrimePow 289 by
      rw [show (289 : ℕ) = 17 ^ 2 by decide +kernel]
      exact (by decide +kernel : Nat.Prime 17).isPrimePow.pow (by omega)) hnpp
