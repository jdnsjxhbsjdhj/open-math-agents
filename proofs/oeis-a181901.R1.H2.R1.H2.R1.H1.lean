import OMAReductions.R_oeis_a181901_R1_H2_R1_H2_R1

-- Step oeis-a181901.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a181901.R1.H2.R1.H2.R1
-- Credit: @justinehler

namespace OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a181901

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun q => decide (n ≤ q) || decide (n % q ≠ 0))

private lemma prime_of_isPrimeB {n : ℕ} (hlt : n < 2209) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, smallPrimes, Bool.and_eq_true, List.all_cons, List.all_nil,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_true] at h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    rwa [sq] at this
  have hmd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  have hmlt : n.minFac < 47 := by
    by_contra hge
    have : 47 * 47 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hltp : n.minFac < n := by
    by_contra hge
    have heq : n.minFac = n := le_antisymm (Nat.minFac_le (by omega)) (by omega)
    rw [heq] at hm
    exact hnp hm
  have hnotdvd : ∀ q, q.Prime → q < n.minFac → n.minFac % q ≠ 0 := fun q hq hltq hm0 => by
    rcases hm.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hm0) with h1 | hs
    · exact hq.ne_one h1
    · omega
  have h2_ok : n.minFac = 2 ∨ n.minFac % 2 ≠ 0 := by
    by_cases he : n.minFac = 2
    · exact Or.inl he
    · exact Or.inr (hnotdvd 2 (by decide) (by have := hm.two_le; omega))
  have h3_ok : n.minFac = 3 ∨ n.minFac % 3 ≠ 0 := by
    by_cases he : n.minFac = 3
    · exact Or.inl he
    · by_cases hlt3 : n.minFac < 3
      · have := hm.two_le; exact Or.inr (by omega)
      · exact Or.inr (hnotdvd 3 (by decide) (by omega))
  have h5_ok : n.minFac = 5 ∨ n.minFac % 5 ≠ 0 := by
    by_cases he : n.minFac = 5
    · exact Or.inl he
    · by_cases hlt5 : n.minFac < 5
      · have := hm.two_le; exact Or.inr (by omega)
      · exact Or.inr (hnotdvd 5 (by decide) (by omega))
  have hsmall_ok : ∀ q ∈ List.range 47,
      2 ≤ q → (q = 2 ∨ q % 2 ≠ 0) → (q = 3 ∨ q % 3 ≠ 0) → (q = 5 ∨ q % 5 ≠ 0) →
      q ∈ smallPrimes := by decide
  have hmem : n.minFac ∈ smallPrimes :=
    hsmall_ok n.minFac (List.mem_range.mpr hmlt) hm.two_le h2_ok h3_ok h5_ok
  rcases h.2 with ⟨h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43⟩
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_ | h_
  · rw [h_] at hltp hmd; rcases h2 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h3 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h5 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h7 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h11 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h13 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h17 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h19 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h23 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h29 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h31 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h37 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h41 with hle | hne <;> omega
  · rw [h_] at hltp hmd; rcases h43 with hle | hne <;> omega

private lemma not_prime_of_isPrimeB_false {n : ℕ} (h : isPrimeB n = false) : ¬ n.Prime := by
  intro hp
  have htrue : isPrimeB n = true := by
    simp only [isPrimeB, smallPrimes, Bool.and_eq_true, List.all_cons, List.all_nil,
      Bool.or_eq_true, decide_eq_true_eq, Bool.and_true]
    refine ⟨hp.two_le, ?_⟩
    have hcheck : ∀ q : ℕ, q.Prime → n ≤ q ∨ n % q ≠ 0 := fun q hq => by
      by_cases hle : n ≤ q
      · exact Or.inl hle
      · refine Or.inr fun hmod => ?_
        rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs
        · exact hq.ne_one h1
        · omega
    exact ⟨hcheck 2 (by decide), hcheck 3 (by decide), hcheck 5 (by decide), hcheck 7 (by decide),
      hcheck 11 (by decide), hcheck 13 (by decide), hcheck 17 (by decide), hcheck 19 (by decide),
      hcheck 23 (by decide), hcheck 29 (by decide), hcheck 31 (by decide), hcheck 37 (by decide),
      hcheck 41 (by decide), hcheck 43 (by decide)⟩
  rw [htrue] at h
  exact Bool.noConfusion h

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi ≤ lo then true else f lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi - lo == 1 then f lo
    else
      let mid := (lo + hi) / 2
      allRange f fuel lo mid && allRange f fuel mid hi

private lemma allRange_sound {f : ℕ → Bool} :
    ∀ (fuel lo hi : ℕ), hi - lo ≤ 2 ^ fuel → allRange f fuel lo hi = true →
      ∀ x, lo ≤ x → x < hi → f x = true
  | 0, lo, hi, hle, hall, x, hlo, hhi => by
    simp only [pow_zero] at hle
    unfold allRange at hall
    rw [if_neg (by omega)] at hall
    have hx : x = lo := by omega
    simpa [hx] using hall
  | fuel + 1, lo, hi, hle, hall, x, hlo, hhi => by
    unfold allRange at hall
    by_cases h1 : hi ≤ lo
    · omega
    · rw [if_neg h1] at hall
      by_cases h2 : hi - lo == 1
      · rw [if_pos h2] at hall
        have hd : hi - lo = 1 := eq_of_beq h2
        have hx : x = lo := by omega
        simpa [hx] using hall
      · rw [if_neg h2] at hall
        simp only [Bool.and_eq_true] at hall
        have hd : 2 ≤ hi - lo := by
          have : hi - lo ≠ 1 := fun h => h2 (by simp [h])
          omega
        have hp : hi - lo ≤ 2 * 2 ^ fuel := by rwa [pow_succ, mul_comm] at hle
        set mid := (lo + hi) / 2
        by_cases hxm : x < mid
        · exact allRange_sound fuel lo mid (by omega) hall.1 x hlo hxm
        · exact allRange_sound fuel mid hi (by omega) hall.2 x (by omega) hhi

-- Table of p 1 .. p 302 (2 .. 1997) as a balanced binary tree
private def pVal (j : ℕ) : ℕ :=
  (if j < 152 then (if j < 76 then (if j < 38 then (if j < 19 then (if j < 10 then (if j < 5 then (if j < 3 then (if j = 1 then 2 else 3) else (if j = 3 then 5 else 7)) else (if j < 7 then (if j = 5 then 11 else 13) else (if j < 8 then 17 else (if j = 8 then 19 else 23)))) else (if j < 14 then (if j < 12 then (if j = 10 then 29 else 31) else (if j = 12 then 37 else 41)) else (if j < 16 then (if j = 14 then 43 else 47) else (if j < 17 then 53 else (if j = 17 then 59 else 61))))) else (if j < 28 then (if j < 23 then (if j < 21 then (if j = 19 then 67 else 71) else (if j = 21 then 73 else 79)) else (if j < 25 then (if j = 23 then 83 else 89) else (if j < 26 then 97 else (if j = 26 then 101 else 103)))) else (if j < 33 then (if j < 30 then (if j = 28 then 107 else 109) else (if j < 31 then 113 else (if j = 31 then 127 else 131))) else (if j < 35 then (if j = 33 then 137 else 139) else (if j < 36 then 149 else (if j = 36 then 151 else 157)))))) else (if j < 57 then (if j < 47 then (if j < 42 then (if j < 40 then (if j = 38 then 163 else 167) else (if j = 40 then 173 else 179)) else (if j < 44 then (if j = 42 then 181 else 191) else (if j < 45 then 193 else (if j = 45 then 197 else 199)))) else (if j < 52 then (if j < 49 then (if j = 47 then 211 else 223) else (if j < 50 then 227 else (if j = 50 then 229 else 233))) else (if j < 54 then (if j = 52 then 239 else 241) else (if j < 55 then 251 else (if j = 55 then 257 else 263))))) else (if j < 66 then (if j < 61 then (if j < 59 then (if j = 57 then 269 else 271) else (if j = 59 then 277 else 281)) else (if j < 63 then (if j = 61 then 283 else 293) else (if j < 64 then 307 else (if j = 64 then 311 else 313)))) else (if j < 71 then (if j < 68 then (if j = 66 then 317 else 331) else (if j < 69 then 337 else (if j = 69 then 347 else 349))) else (if j < 73 then (if j = 71 then 353 else 359) else (if j < 74 then 367 else (if j = 74 then 373 else 379))))))) else (if j < 114 then (if j < 95 then (if j < 85 then (if j < 80 then (if j < 78 then (if j = 76 then 383 else 389) else (if j = 78 then 397 else 401)) else (if j < 82 then (if j = 80 then 409 else 419) else (if j < 83 then 421 else (if j = 83 then 431 else 433)))) else (if j < 90 then (if j < 87 then (if j = 85 then 439 else 443) else (if j < 88 then 449 else (if j = 88 then 457 else 461))) else (if j < 92 then (if j = 90 then 463 else 467) else (if j < 93 then 479 else (if j = 93 then 487 else 491))))) else (if j < 104 then (if j < 99 then (if j < 97 then (if j = 95 then 499 else 503) else (if j = 97 then 509 else 521)) else (if j < 101 then (if j = 99 then 523 else 541) else (if j < 102 then 547 else (if j = 102 then 557 else 563)))) else (if j < 109 then (if j < 106 then (if j = 104 then 569 else 571) else (if j < 107 then 577 else (if j = 107 then 587 else 593))) else (if j < 111 then (if j = 109 then 599 else 601) else (if j < 112 then 607 else (if j = 112 then 613 else 617)))))) else (if j < 133 then (if j < 123 then (if j < 118 then (if j < 116 then (if j = 114 then 619 else 631) else (if j = 116 then 641 else 643)) else (if j < 120 then (if j = 118 then 647 else 653) else (if j < 121 then 659 else (if j = 121 then 661 else 673)))) else (if j < 128 then (if j < 125 then (if j = 123 then 677 else 683) else (if j < 126 then 691 else (if j = 126 then 701 else 709))) else (if j < 130 then (if j = 128 then 719 else 727) else (if j < 131 then 733 else (if j = 131 then 739 else 743))))) else (if j < 142 then (if j < 137 then (if j < 135 then (if j = 133 then 751 else 757) else (if j = 135 then 761 else 769)) else (if j < 139 then (if j = 137 then 773 else 787) else (if j < 140 then 797 else (if j = 140 then 809 else 811)))) else (if j < 147 then (if j < 144 then (if j = 142 then 821 else 823) else (if j < 145 then 827 else (if j = 145 then 829 else 839))) else (if j < 149 then (if j = 147 then 853 else 857) else (if j < 150 then 859 else (if j = 150 then 863 else 877)))))))) else (if j < 227 then (if j < 189 then (if j < 170 then (if j < 161 then (if j < 156 then (if j < 154 then (if j = 152 then 881 else 883) else (if j = 154 then 887 else 907)) else (if j < 158 then (if j = 156 then 911 else 919) else (if j < 159 then 929 else (if j = 159 then 937 else 941)))) else (if j < 165 then (if j < 163 then (if j = 161 then 947 else 953) else (if j = 163 then 967 else 971)) else (if j < 167 then (if j = 165 then 977 else 983) else (if j < 168 then 991 else (if j = 168 then 997 else 1009))))) else (if j < 179 then (if j < 174 then (if j < 172 then (if j = 170 then 1013 else 1019) else (if j = 172 then 1021 else 1031)) else (if j < 176 then (if j = 174 then 1033 else 1039) else (if j < 177 then 1049 else (if j = 177 then 1051 else 1061)))) else (if j < 184 then (if j < 181 then (if j = 179 then 1063 else 1069) else (if j < 182 then 1087 else (if j = 182 then 1091 else 1093))) else (if j < 186 then (if j = 184 then 1097 else 1103) else (if j < 187 then 1109 else (if j = 187 then 1117 else 1123)))))) else (if j < 208 then (if j < 198 then (if j < 193 then (if j < 191 then (if j = 189 then 1129 else 1151) else (if j = 191 then 1153 else 1163)) else (if j < 195 then (if j = 193 then 1171 else 1181) else (if j < 196 then 1187 else (if j = 196 then 1193 else 1201)))) else (if j < 203 then (if j < 200 then (if j = 198 then 1213 else 1217) else (if j < 201 then 1223 else (if j = 201 then 1229 else 1231))) else (if j < 205 then (if j = 203 then 1237 else 1249) else (if j < 206 then 1259 else (if j = 206 then 1277 else 1279))))) else (if j < 217 then (if j < 212 then (if j < 210 then (if j = 208 then 1283 else 1289) else (if j = 210 then 1291 else 1297)) else (if j < 214 then (if j = 212 then 1301 else 1303) else (if j < 215 then 1307 else (if j = 215 then 1319 else 1321)))) else (if j < 222 then (if j < 219 then (if j = 217 then 1327 else 1361) else (if j < 220 then 1367 else (if j = 220 then 1373 else 1381))) else (if j < 224 then (if j = 222 then 1399 else 1409) else (if j < 225 then 1423 else (if j = 225 then 1427 else 1429))))))) else (if j < 265 then (if j < 246 then (if j < 236 then (if j < 231 then (if j < 229 then (if j = 227 then 1433 else 1439) else (if j = 229 then 1447 else 1451)) else (if j < 233 then (if j = 231 then 1453 else 1459) else (if j < 234 then 1471 else (if j = 234 then 1481 else 1483)))) else (if j < 241 then (if j < 238 then (if j = 236 then 1487 else 1489) else (if j < 239 then 1493 else (if j = 239 then 1499 else 1511))) else (if j < 243 then (if j = 241 then 1523 else 1531) else (if j < 244 then 1543 else (if j = 244 then 1549 else 1553))))) else (if j < 255 then (if j < 250 then (if j < 248 then (if j = 246 then 1559 else 1567) else (if j = 248 then 1571 else 1579)) else (if j < 252 then (if j = 250 then 1583 else 1597) else (if j < 253 then 1601 else (if j = 253 then 1607 else 1609)))) else (if j < 260 then (if j < 257 then (if j = 255 then 1613 else 1619) else (if j < 258 then 1621 else (if j = 258 then 1627 else 1637))) else (if j < 262 then (if j = 260 then 1657 else 1663) else (if j < 263 then 1667 else (if j = 263 then 1669 else 1693)))))) else (if j < 284 then (if j < 274 then (if j < 269 then (if j < 267 then (if j = 265 then 1697 else 1699) else (if j = 267 then 1709 else 1721)) else (if j < 271 then (if j = 269 then 1723 else 1733) else (if j < 272 then 1741 else (if j = 272 then 1747 else 1753)))) else (if j < 279 then (if j < 276 then (if j = 274 then 1759 else 1777) else (if j < 277 then 1783 else (if j = 277 then 1787 else 1789))) else (if j < 281 then (if j = 279 then 1801 else 1811) else (if j < 282 then 1823 else (if j = 282 then 1831 else 1847))))) else (if j < 293 then (if j < 288 then (if j < 286 then (if j = 284 then 1861 else 1867) else (if j = 286 then 1871 else 1873)) else (if j < 290 then (if j = 288 then 1877 else 1879) else (if j < 291 then 1889 else (if j = 291 then 1901 else 1907)))) else (if j < 298 then (if j < 295 then (if j = 293 then 1913 else 1931) else (if j < 296 then 1933 else (if j = 296 then 1949 else 1951))) else (if j < 300 then (if j = 298 then 1973 else 1979) else (if j < 301 then 1987 else (if j = 301 then 1993 else 1997)))))))))

-- Table of s 1 .. s 301 (all in [1, 1023]) as a balanced binary tree
private def sVal (k : ℕ) : ℕ :=
  (if k < 151 then (if k < 76 then (if k < 38 then (if k < 19 then (if k < 10 then (if k < 5 then (if k < 3 then (if k = 1 then 2 else 1) else (if k = 3 then 4 else 3)) else (if k < 7 then (if k = 5 then 8 else 5) else (if k < 8 then 12 else (if k = 8 then 7 else 16)))) else (if k < 14 then (if k < 12 then (if k = 10 then 13 else 18) else (if k = 12 then 19 else 22)) else (if k < 16 then (if k = 14 then 21 else 26) else (if k < 17 then 27 else (if k = 17 then 32 else 29))))) else (if k < 28 then (if k < 23 then (if k < 21 then (if k = 19 then 38 else 33) else (if k = 21 then 40 else 39)) else (if k < 25 then (if k = 23 then 44 else 45) else (if k < 26 then 52 else (if k = 26 then 49 else 54)))) else (if k < 33 then (if k < 30 then (if k = 28 then 53 else 56) else (if k < 31 then 57 else (if k = 31 then 70 else 61))) else (if k < 35 then (if k = 33 then 76 else 63) else (if k < 36 then 86 else (if k = 36 then 65 else 92)))))) else (if k < 57 then (if k < 47 then (if k < 42 then (if k < 40 then (if k = 38 then 71 else 96) else (if k = 40 then 77 else 102)) else (if k < 44 then (if k = 42 then 79 else 112) else (if k < 45 then 81 else (if k = 45 then 116 else 83)))) else (if k < 52 then (if k < 49 then (if k = 47 then 128 else 95) else (if k < 50 then 132 else (if k = 50 then 97 else 136))) else (if k < 54 then (if k = 52 then 103 else 138) else (if k < 55 then 113 else (if k = 55 then 144 else 119))))) else (if k < 66 then (if k < 61 then (if k < 59 then (if k = 57 then 150 else 121) else (if k = 59 then 156 else 125)) else (if k < 63 then (if k = 61 then 158 else 135) else (if k < 64 then 172 else (if k = 64 then 139 else 174)))) else (if k < 71 then (if k < 68 then (if k = 66 then 143 else 188) else (if k < 69 then 149 else (if k = 69 then 198 else 151))) else (if k < 73 then (if k = 71 then 202 else 157) else (if k < 74 then 210 else (if k = 74 then 163 else 216))))))) else (if k < 113 then (if k < 94 then (if k < 85 then (if k < 80 then (if k < 78 then (if k = 76 then 167 else 222) else (if k = 78 then 175 else 226)) else (if k < 82 then (if k = 80 then 183 else 236) else (if k < 83 then 185 else (if k = 83 then 246 else 187)))) else (if k < 89 then (if k < 87 then (if k = 85 then 252 else 191) else (if k = 87 then 258 else 199)) else (if k < 91 then (if k = 89 then 262 else 201) else (if k < 92 then 266 else (if k = 92 then 213 else 274))))) else (if k < 103 then (if k < 98 then (if k < 96 then (if k = 94 then 217 else 282) else (if k = 96 then 221 else 288)) else (if k < 100 then (if k = 98 then 233 else 290) else (if k < 101 then 251 else (if k = 101 then 296 else 261)))) else (if k < 108 then (if k < 105 then (if k = 103 then 302 else 267) else (if k < 106 then 304 else (if k = 106 then 273 else 314))) else (if k < 110 then (if k = 108 then 279 else 320) else (if k < 111 then 281 else (if k = 111 then 326 else 287)))))) else (if k < 132 then (if k < 122 then (if k < 117 then (if k < 115 then (if k = 113 then 330 else 289) else (if k = 115 then 342 else 299)) else (if k < 119 then (if k = 117 then 344 else 303) else (if k < 120 then 350 else (if k = 120 then 309 else 352)))) else (if k < 127 then (if k < 124 then (if k = 122 then 321 else 356) else (if k < 125 then 327 else (if k = 125 then 364 else 337))) else (if k < 129 then (if k = 127 then 372 else 347) else (if k < 130 then 380 else (if k = 130 then 353 else 386))))) else (if k < 141 then (if k < 136 then (if k < 134 then (if k = 132 then 357 else 394) else (if k = 134 then 363 else 398)) else (if k < 138 then (if k = 136 then 371 else 402) else (if k < 139 then 385 else (if k = 139 then 412 else 397)))) else (if k < 146 then (if k < 143 then (if k = 141 then 414 else 407) else (if k < 144 then 416 else (if k = 144 then 411 else 418))) else (if k < 148 then (if k = 146 then 421 else 432) else (if k < 149 then 425 else (if k = 149 then 434 else 429)))))))) else (if k < 226 then (if k < 188 then (if k < 169 then (if k < 160 then (if k < 155 then (if k < 153 then (if k = 151 then 448 else 433) else (if k = 153 then 450 else 437)) else (if k < 157 then (if k = 155 then 470 else 441) else (if k < 158 then 478 else (if k = 158 then 451 else 486)))) else (if k < 164 then (if k < 162 then (if k = 160 then 455 else 492) else (if k = 162 then 461 else 506)) else (if k < 166 then (if k = 164 then 465 else 512) else (if k < 167 then 471 else (if k = 167 then 520 else 477))))) else (if k < 178 then (if k < 173 then (if k < 171 then (if k = 169 then 532 else 481) else (if k = 171 then 538 else 483)) else (if k < 175 then (if k = 173 then 548 else 485) else (if k < 176 then 554 else (if k = 176 then 495 else 556)))) else (if k < 183 then (if k < 180 then (if k = 178 then 505 else 558) else (if k < 181 then 511 else (if k = 181 then 576 else 515))) else (if k < 185 then (if k = 183 then 578 else 519) else (if k < 186 then 584 else (if k = 186 then 525 else 592)))))) else (if k < 207 then (if k < 197 then (if k < 192 then (if k < 190 then (if k = 188 then 531 else 598) else (if k = 190 then 553 else 600)) else (if k < 194 then (if k = 192 then 563 else 608) else (if k < 195 then 573 else (if k = 195 then 614 else 579)))) else (if k < 202 then (if k < 199 then (if k = 197 then 622 else 591) else (if k < 200 then 626 else (if k = 200 then 597 else 632))) else (if k < 204 then (if k = 202 then 599 else 638) else (if k < 205 then 611 else (if k = 205 then 648 else 629))))) else (if k < 216 then (if k < 211 then (if k < 209 then (if k = 207 then 650 else 633) else (if k = 209 then 656 else 635)) else (if k < 213 then (if k = 211 then 662 else 639) else (if k < 214 then 664 else (if k = 214 then 643 else 676)))) else (if k < 221 then (if k < 218 then (if k = 216 then 645 else 682) else (if k < 219 then 679 else (if k = 219 then 688 else 685))) else (if k < 223 then (if k = 221 then 696 else 703) else (if k < 224 then 706 else (if k = 224 then 717 else 710))))))) else (if k < 264 then (if k < 245 then (if k < 235 then (if k < 230 then (if k < 228 then (if k = 226 then 719 else 714) else (if k = 228 then 725 else 722)) else (if k < 232 then (if k = 230 then 729 else 724) else (if k < 233 then 735 else (if k = 233 then 736 else 745)))) else (if k < 240 then (if k < 237 then (if k = 235 then 738 else 749) else (if k < 238 then 740 else (if k = 238 then 753 else 746))) else (if k < 242 then (if k = 240 then 765 else 758) else (if k < 243 then 773 else (if k = 243 then 770 else 779))))) else (if k < 254 then (if k < 249 then (if k < 247 then (if k = 245 then 774 else 785) else (if k = 247 then 782 else 789)) else (if k < 251 then (if k = 249 then 790 else 793) else (if k < 252 then 804 else (if k = 252 then 797 else 810)))) else (if k < 259 then (if k < 256 then (if k = 254 then 799 else 814) else (if k < 257 then 805 else (if k = 257 then 816 else 811))) else (if k < 261 then (if k = 259 then 826 else 831) else (if k < 262 then 832 else (if k = 262 then 835 else 834)))))) else (if k < 283 then (if k < 273 then (if k < 268 then (if k < 266 then (if k = 264 then 859 else 838) else (if k = 266 then 861 else 848)) else (if k < 270 then (if k = 268 then 873 else 850) else (if k < 271 then 883 else (if k = 271 then 858 else 889)))) else (if k < 278 then (if k < 275 then (if k = 273 then 864 else 895) else (if k < 276 then 882 else (if k = 276 then 901 else 886))) else (if k < 280 then (if k = 278 then 903 else 898) else (if k < 281 then 913 else (if k = 281 then 910 else 921))))) else (if k < 292 then (if k < 287 then (if k < 285 then (if k = 283 then 926 else 935) else (if k = 285 then 932 else 939)) else (if k < 289 then (if k = 287 then 934 else 943) else (if k < 290 then 936 else (if k = 290 then 953 else 948)))) else (if k < 297 then (if k < 294 then (if k = 292 then 959 else 954) else (if k < 295 then 977 else (if k = 295 then 956 else 993))) else (if k < 299 then (if k = 297 then 958 else 1015) else (if k < 300 then 964 else (if k = 300 then 1023 else 970)))))))))

private lemma pVal_inc_ok : allRange (fun j => decide (pVal j < pVal (j + 1))) 9 1 302 = true := by decide
private lemma pVal_prime_ok : allRange (fun j => isPrimeB (pVal j)) 9 1 303 = true := by decide
private lemma pVal_gap_ok :
    allRange (fun j => allRange (fun x => !isPrimeB x) 6 (pVal j + 1) (pVal (j + 1))) 9 1 302 = true := by decide
private lemma pVal_gap_len_ok :
    allRange (fun j => decide (pVal (j + 1) - (pVal j + 1) ≤ 64)) 9 1 302 = true := by decide

private lemma pVal_lt_2209 : allRange (fun j => decide (pVal j < 2209)) 9 1 303 = true := by decide

private lemma p_prime_val {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 302) : (pVal j).Prime := by
  have hp := allRange_sound 9 1 303 (by norm_num) pVal_prime_ok j h1 (by omega)
  have hlt := of_decide_eq_true (allRange_sound 9 1 303 (by norm_num) pVal_lt_2209 j h1 (by omega))
  exact prime_of_isPrimeB hlt hp

private lemma p_lt_succ_val {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 301) : pVal j < pVal (j + 1) :=
  of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) pVal_inc_ok j h1 (by omega))

private lemma no_prime_between {j x : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 301)
    (hl : pVal j < x) (hr : x < pVal (j + 1)) : ¬ x.Prime := by
  have hgap := allRange_sound 9 1 302 (by norm_num) pVal_gap_ok j h1 (by omega)
  have hlen := of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) pVal_gap_len_ok j h1 (by omega))
  have hx := allRange_sound 6 (pVal j + 1) (pVal (j + 1)) (by omega) hgap x (by omega) hr
  exact not_prime_of_isPrimeB_false (Bool.not_eq_true' _ |>.mp hx)

private lemma prime_inf : (Set.ofPred Nat.Prime).Infinite := fun hf =>
  Nat.not_bddAbove_setOfPred_prime hf.bddAbove

private lemma p_eq_pVal : ∀ j : ℕ, 1 ≤ j → j ≤ 302 → p j = pVal j := by
  intro j
  induction j with
  | zero => omega
  | succ k ih =>
    intro _ hk
    cases k with
    | zero =>
      show Nat.nth Nat.Prime 0 = 2
      exact Nat.nth_prime_zero_eq_two
    | succ m =>
      have hprev : p (m + 1) = pVal (m + 1) := ih (by omega) (by omega)
      have hlt_prev : p (m + 1) < p (m + 2) := by
        show Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1)
        exact (Nat.nth_lt_nth prime_inf).mpr (by omega)
      have hp_cur : (p (m + 2)).Prime := Nat.prime_nth_prime (m + 1)
      have hge : pVal (m + 2) ≤ p (m + 2) := by
        by_contra hlt
        push Not at hlt
        exact no_prime_between (by omega) (by omega) (by omega) hlt hp_cur
      have hle : p (m + 2) ≤ pVal (m + 2) := by
        obtain ⟨idx, hidx⟩ := Nat.subset_range_nth (p := Nat.Prime) (p_prime_val (j := m + 2) (by omega) hk)
        have hgt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime idx := by
          rw [hidx]
          have hltv : pVal (m + 1) < pVal (m + 2) := p_lt_succ_val (j := m + 1) (by omega) (by omega)
          change p (m + 1) < pVal (m + 2)
          rwa [hprev]
        have hmidx : m < idx := (Nat.nth_lt_nth prime_inf).mp hgt
        have hle_nth : Nat.nth Nat.Prime (m + 1) ≤ Nat.nth Nat.Prime idx :=
          (Nat.nth_le_nth prime_inf).mpr (by omega)
        simpa [p, hidx] using hle_nth
      exact le_antisymm hle hge

private lemma adjacent (k : ℕ) : s (k + 1) + s k = (p (k + 1) : ℤ) := by
  classical
  have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnew : k + 1 ∉ Finset.Icc 1 k := by simp [Finset.mem_Icc]
  have hs : (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ)) = -s k := by
    rw [s, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    ring
  rw [show s (k + 1) = (p (k + 1) : ℤ) - s k by
    unfold s
    rw [hI, Finset.sum_insert hnew, hs]
    simp [s, sub_eq_add_neg]]
  ring

private lemma sVal_adj_ok : allRange (fun k => decide (sVal (k + 1) + sVal k = pVal (k + 1))) 9 1 301 = true := by decide

private lemma s_eq_sVal : ∀ k : ℕ, 1 ≤ k → k ≤ 301 → s k = (sVal k : ℤ) := by
  intro k
  induction k with
  | zero => omega
  | succ m ih =>
    intro _ hm
    cases m with
    | zero =>
      have hp1 : p 1 = 2 := by rw [p_eq_pVal 1 (by omega) (by omega)]; decide
      simp [s, hp1, sVal]
    | succ r =>
      have hprev : s (r + 1) = (sVal (r + 1) : ℤ) := ih (by omega) (by omega)
      have hadj := adjacent (r + 1)
      have hpcur : p (r + 2) = pVal (r + 2) := p_eq_pVal (r + 2) (by omega) (by omega)
      have hsadj : sVal (r + 2) + sVal (r + 1) = pVal (r + 2) :=
        of_decide_eq_true (allRange_sound 9 1 301 (by norm_num) sVal_adj_ok (r + 1) (by omega) (by omega))
      rw [show r + 1 + 1 = r + 2 by omega] at hadj ⊢
      omega

private lemma sVal_bnd_ok : allRange (fun k => decide (1 ≤ sVal k ∧ sVal k ≤ 1023)) 9 1 302 = true := by decide
private lemma sVal_par_ok : allRange (fun k => decide (sVal k % 2 = (k + 1) % 2)) 9 1 302 = true := by decide
private lemma sVal_step2_ok : allRange (fun k => decide (sVal k < sVal (k + 2))) 9 1 300 = true := by decide

private lemma sVal_lt_step2 {i k : ℕ} (h1 : 1 ≤ i) (hik : i < k) (h2 : k ≤ 301)
    (hpar : i % 2 = k % 2) : sVal i < sVal k := by
  have hstep : ∀ d : ℕ, 1 ≤ i + 2 * d → i + 2 * d + 2 ≤ 301 → sVal (i + 2 * d) < sVal (i + 2 * d + 2) :=
    fun d hd1 hd2 =>
      of_decide_eq_true (allRange_sound 9 1 300 (by norm_num) sVal_step2_ok (i + 2 * d) hd1 (by omega))
  have haux : ∀ d : ℕ, 0 < d → i + 2 * d ≤ 301 → sVal i < sVal (i + 2 * d) := by
    intro d
    induction d with
    | zero => omega
    | succ m ih =>
      intro _ hm
      cases m with
      | zero => simpa using hstep 0 (by omega) (by omega)
      | succ r =>
        exact lt_trans (ih (by omega) (by omega)) (by simpa [Nat.mul_add, add_assoc] using hstep (r + 1) (by omega) (by omega))
  have hk : k = i + 2 * ((k - i) / 2) := by omega
  rw [hk]
  exact haux ((k - i) / 2) (by omega) (by omega)

private lemma set_nonempty {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 301) :
    ({m : ℕ | 0 < m ∧ Separates n m} : Set ℕ).Nonempty := by
  refine ⟨2100000, by decide, fun i k hi hik hk hmod => ?_⟩
  have hsi := s_eq_sVal i hi (by omega)
  have hsk := s_eq_sVal k (by omega) (by omega)
  have hbi := of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) sVal_bnd_ok i hi (by omega))
  have hbk := of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) sVal_bnd_ok k (by omega) (by omega))
  have hne : sVal i ≠ sVal k := by
    by_cases hpar : i % 2 = k % 2
    · exact Nat.ne_of_lt (sVal_lt_step2 hi hik (by omega) hpar)
    · have hpi := of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) sVal_par_ok i hi (by omega))
      have hpk := of_decide_eq_true (allRange_sound 9 1 302 (by norm_num) sVal_par_ok k (by omega) (by omega))
      omega
  rw [hsi, hsk] at hmod
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
  have h1 : (sVal i : ℤ) ^ 2 < 1050000 := by nlinarith
  have h2 : (sVal k : ℤ) ^ 2 < 1050000 := by nlinarith
  have hpos1 : 0 ≤ (sVal i : ℤ) ^ 2 := sq_nonneg _
  have hpos2 : 0 ≤ (sVal k : ℤ) ^ 2 := sq_nonneg _
  push_cast at hc
  have hlo : -2100000 < 2100000 * c := by linarith
  have hhi : 2100000 * c < 2100000 := by linarith
  have hc0 : c = 0 := by omega
  rw [hc0, mul_zero] at hc
  have hsq : (sVal i : ℤ) ^ 2 = (sVal k : ℤ) ^ 2 := by linarith
  have heq : (sVal i : ℤ) = (sVal k : ℤ) := by nlinarith
  exact hne (by exact_mod_cast heq)

private def wit00 (m : ℕ) : ℕ :=
  (if m < 50 then (if m < 25 then (if m < 12 then (if m < 6 then (if m < 3 then (if m < 1 then 0 else (if m = 1 then 0 else 0)) else (if m < 4 then 0 else (if m = 4 then 0 else 0))) else (if m < 9 then (if m < 7 then 258 else (if m = 7 then 0 else 259)) else (if m < 10 then 0 else (if m = 10 then 515 else 0)))) else (if m < 18 then (if m < 15 then (if m < 13 then 259 else (if m = 13 then 0 else 772)) else (if m < 16 then 515 else (if m = 16 then 516 else 0))) else (if m < 21 then (if m < 19 then 517 else (if m = 19 then 0 else 261)) else (if m < 23 then (if m = 21 then 517 else 1029) else (if m = 23 then 0 else 259))))) else (if m < 37 then (if m < 31 then (if m < 28 then (if m < 26 then 0 else (if m = 26 then 1286 else 1031)) else (if m < 29 then 263 else (if m = 29 then 0 else 515))) else (if m < 34 then (if m < 32 then 0 else (if m = 32 then 773 else 776)) else (if m < 35 then 1543 else (if m = 35 then 263 else 265)))) else (if m < 43 then (if m < 40 then (if m < 38 then 0 else (if m = 38 then 1800 else 1286)) else (if m < 41 then 261 else (if m = 41 then 0 else 517))) else (if m < 46 then (if m < 44 then 0 else (if m = 44 then 779 else 1031)) else (if m < 48 then (if m = 46 then 2057 else 0) else (if m = 48 then 773 else 2062)))))) else (if m < 75 then (if m < 62 then (if m < 56 then (if m < 53 then (if m < 51 then 1802 else (if m = 51 then 521 else 1291)) else (if m < 54 then 0 else (if m = 54 then 1031 else 1029))) else (if m < 59 then (if m < 57 then 263 else (if m = 57 then 2317 else 2314)) else (if m < 60 then 0 else (if m = 60 then 261 else 0)))) else (if m < 68 then (if m < 65 then (if m < 63 then 2571 else (if m = 63 then 517 else 775)) else (if m < 66 then 1291 else (if m = 66 then 776 else 0))) else (if m < 71 then (if m < 69 then 2315 else (if m = 69 then 2057 else 263)) else (if m < 73 then (if m = 71 then 0 else 265) else (if m = 73 then 0 else 2828))))) else (if m < 87 then (if m < 81 then (if m < 78 then (if m < 76 then 527 else (if m = 76 then 2317 else 1545)) else (if m < 79 then 1286 else (if m = 79 then 0 else 1287))) else (if m < 84 then (if m < 82 then 2832 else (if m = 82 then 3085 else 0)) else (if m < 85 then 265 else (if m = 85 then 521 else 3342)))) else (if m < 93 then (if m < 90 then (if m < 88 then 2314 else (if m = 88 then 779 else 0)) else (if m < 91 then 1031 else (if m = 91 then 528 else 3088))) else (if m < 96 then (if m < 94 then 1551 else (if m = 94 then 3599 else 1800)) else (if m < 98 then (if m = 96 then 773 else 0) else (if m = 98 then 2062 else 1292)))))))

private def wit01 (m : ℕ) : ℕ :=
  (if m < 150 then (if m < 125 then (if m < 112 then (if m < 106 then (if m < 103 then (if m < 101 then 2833 else (if m = 101 then 0 else 521)) else (if m < 104 then 0 else (if m = 104 then 1291 else 1290))) else (if m < 109 then (if m < 107 then 3856 else (if m = 107 then 0 else 1038)) else (if m < 110 then 0 else (if m = 110 then 1029 else 1553)))) else (if m < 118 then (if m < 115 then (if m < 113 then 1801 else (if m = 113 then 0 else 2317)) else (if m < 116 then 780 else (if m = 116 then 3857 else 781))) else (if m < 121 then (if m < 119 then 4113 else (if m = 119 then 1543 else 261)) else (if m < 123 then (if m = 121 then 3348 else 4370) else (if m = 123 then 3085 else 4628))))) else (if m < 137 then (if m < 131 then (if m < 128 then (if m < 126 then 1560 else (if m = 126 then 517 else 0)) else (if m < 129 then 775 else (if m = 129 then 1555 else 1291))) else (if m < 134 then (if m < 132 then 0 else (if m = 132 then 783 else 1807)) else (if m < 135 then 4627 else (if m = 135 then 1031 else 2315)))) else (if m < 143 then (if m < 140 then (if m < 138 then 0 else (if m = 138 then 2057 else 0)) else (if m < 141 then 263 else (if m = 141 then 2069 else 4884))) else (if m < 146 then (if m < 144 then 519 else (if m = 144 then 1546 else 2061)) else (if m < 148 then (if m = 146 then 5141 else 1559) else (if m = 148 then 4632 else 0)))))) else (if m < 175 then (if m < 162 then (if m < 156 then (if m < 153 then (if m < 151 then 527 else (if m = 151 then 0 else 2317)) else (if m < 154 then 778 else (if m = 154 then 1545 else 2571))) else (if m < 159 then (if m < 157 then 2060 else (if m = 157 then 0 else 5398)) else (if m < 160 then 2581 else (if m = 160 then 1287 else 525)))) else (if m < 168 then (if m < 165 then (if m < 163 then 2832 else (if m = 163 then 0 else 4887)) else (if m < 166 then 266 else (if m = 166 then 5655 else 0))) else (if m < 171 then (if m < 169 then 265 else (if m = 169 then 2575 else 521)) else (if m < 173 then (if m = 171 then 2577 else 4379) else (if m = 173 then 0 else 2314))))) else (if m < 187 then (if m < 181 then (if m < 178 then (if m < 176 then 2833 else (if m = 176 then 1036 else 3093)) else (if m < 179 then 5912 else (if m = 179 then 0 else 1803))) else (if m < 184 then (if m < 182 then 0 else (if m = 182 then 528 else 4370)) else (if m < 185 then 3088 else (if m = 185 then 2318 else 1551)))) else (if m < 193 then (if m < 190 then (if m < 188 then 1558 else (if m = 188 then 6170 else 1812)) else (if m < 191 then 1800 else (if m = 191 then 0 else 1289))) else (if m < 196 then (if m < 194 then 0 else (if m = 194 then 6169 else 1808)) else (if m < 198 then (if m = 196 then 2062 else 0) else (if m = 198 then 1292 else 0)))))))

private def wit02 (m : ℕ) : ℕ :=
  (if m < 250 then (if m < 225 then (if m < 212 then (if m < 206 then (if m < 203 then (if m < 201 then 2833 else (if m = 201 then 4627 else 6426)) else (if m < 204 then 1041 else (if m = 204 then 1295 else 1043))) else (if m < 209 then (if m < 207 then 6683 else (if m = 207 then 2057 else 2060)) else (if m < 210 then 2063 else (if m = 210 then 1290 else 0)))) else (if m < 218 then (if m < 215 then (if m < 213 then 6427 else (if m = 213 then 3097 else 6940)) else (if m < 216 then 790 else (if m = 216 then 1038 else 1804))) else (if m < 221 then (if m < 219 then 7197 else (if m = 219 then 4631 else 526)) else (if m < 223 then (if m = 221 then 3089 else 1553) else (if m = 223 then 0 else 1801))))) else (if m < 237 then (if m < 231 then (if m < 228 then (if m < 226 then 527 else (if m = 226 then 7454 else 0)) else (if m < 229 then 2317 else (if m = 229 then 0 else 780))) else (if m < 234 then (if m < 232 then 1545 else (if m = 232 then 3857 else 0)) else (if m < 235 then 781 else (if m = 235 then 3599 else 7712)))) else (if m < 243 then (if m < 240 then (if m < 238 then 3868 else (if m = 238 then 1543 else 0)) else (if m < 241 then 777 else (if m = 241 then 0 else 3348))) else (if m < 246 then (if m < 244 then 2840 else (if m = 244 then 6431 else 3344)) else (if m < 248 then (if m = 246 then 3085 else 1033) else (if m = 248 then 4628 else 2591)))))) else (if m < 275 then (if m < 262 then (if m < 256 then (if m < 253 then (if m < 251 then 1560 else (if m = 251 then 0 else 265)) else (if m < 254 then 4629 else (if m = 254 then 7711 else 521))) else (if m < 259 then (if m < 257 then 775 else (if m = 257 then 0 else 1555)) else (if m < 260 then 1298 else (if m = 260 then 1291 else 5147)))) else (if m < 268 then (if m < 265 then (if m < 263 then 7968 else (if m = 263 then 0 else 783)) else (if m < 266 then 794 else (if m = 266 then 1807 else 5402))) else (if m < 271 then (if m < 269 then 8742 else (if m = 269 then 0 else 1031)) else (if m < 273 then (if m = 271 then 0 else 2574) else (if m = 273 then 1559 else 8225))))) else (if m < 287 then (if m < 281 then (if m < 278 then (if m < 276 then 2059 else (if m = 276 then 1299 else 0)) else (if m < 279 then 8482 else (if m = 279 then 274 else 263))) else (if m < 284 then (if m < 282 then 0 else (if m = 282 then 2069 else 0)) else (if m < 285 then 7459 else (if m = 285 then 2577 else 519)))) else (if m < 293 then (if m < 290 then (if m < 288 then 1043 else (if m = 288 then 1546 else 10547)) else (if m < 291 then 2061 else (if m = 291 then 5916 else 7969))) else (if m < 296 then (if m < 294 then 0 else (if m = 294 then 1559 else 4113)) else (if m < 298 then (if m = 296 then 4632 else 1292) else (if m = 298 then 8739 else 1547)))))))

private def wit03 (m : ℕ) : ℕ :=
  (if m < 350 then (if m < 325 then (if m < 312 then (if m < 306 then (if m < 303 then (if m < 301 then 281 else (if m = 301 then 790 else 8996)) else (if m < 304 then 6426 else (if m = 304 then 1556 else 1308))) else (if m < 309 then (if m < 307 then 778 else (if m = 307 then 0 else 779)) else (if m < 310 then 4900 else (if m = 310 then 2571 else 0)))) else (if m < 318 then (if m < 315 then (if m < 313 then 2060 else (if m = 313 then 0 else 9253)) else (if m < 316 then 1035 else (if m = 316 then 7465 else 0))) else (if m < 321 then (if m < 319 then 2581 else (if m = 319 then 2837 else 1034)) else (if m < 323 then (if m = 321 then 1579 else 525) else (if m = 323 then 523 else 3604))))) else (if m < 337 then (if m < 331 then (if m < 328 then (if m < 326 then 2065 else (if m = 326 then 9510 else 7197)) else (if m < 329 then 4887 else (if m = 329 then 5403 else 266))) else (if m < 334 then (if m < 332 then 0 else (if m = 332 then 7975 else 1553)) else (if m < 335 then 9767 else (if m = 335 then 3107 else 522)))) else (if m < 343 then (if m < 340 then (if m < 338 then 0 else (if m = 338 then 2575 else 6432)) else (if m < 341 then 1805 else (if m = 341 then 529 else 2577))) else (if m < 346 then (if m < 344 then 2077 else (if m = 344 then 4379 else 780)) else (if m < 348 then (if m = 346 then 10024 else 0) else (if m = 348 then 3857 else 0)))))) else (if m < 375 then (if m < 362 then (if m < 356 then (if m < 353 then (if m < 351 then 2833 else (if m = 351 then 540 else 1036)) else (if m < 354 then 0 else (if m = 354 then 3093 else 4884))) else (if m < 359 then (if m < 357 then 8997 else (if m = 357 then 268 else 10281)) else (if m < 360 then 0 else (if m = 360 then 1803 else 3091)))) else (if m < 368 then (if m < 365 then (if m < 363 then 10538 else (if m = 363 then 3351 else 528)) else (if m < 366 then 4631 else (if m = 366 then 4370 else 0))) else (if m < 371 then (if m < 369 then 3088 else (if m = 369 then 4639 else 2318)) else (if m < 373 then (if m = 371 then 5155 else 3349) else (if m = 373 then 0 else 1558))))) else (if m < 387 then (if m < 381 then (if m < 378 then (if m < 376 then 1567 else (if m = 376 then 6170 else 1294)) else (if m < 379 then 1812 else (if m = 379 then 0 else 534))) else (if m < 384 then (if m < 382 then 7462 else (if m = 382 then 10795 else 0)) else (if m < 385 then 1289 else (if m = 385 then 1049 else 11052)))) else (if m < 393 then (if m < 390 then (if m < 388 then 535 else (if m = 388 then 9513 else 0)) else (if m < 391 then 1808 else (if m = 391 then 4642 else 2062))) else (if m < 396 then (if m < 394 then 7968 else (if m = 394 then 11309 else 4121)) else (if m < 398 then (if m = 396 then 2066 else 0) else (if m = 398 then 11566 else 277)))))))

private def wit04 (m : ℕ) : ℕ :=
  (if m < 450 then (if m < 425 then (if m < 412 then (if m < 406 then (if m < 403 then (if m < 401 then 3602 else (if m = 401 then 0 else 4627)) else (if m < 404 then 2839 else (if m = 404 then 9005 else 2832))) else (if m < 409 then (if m < 407 then 1041 else (if m = 407 then 799 else 1295)) else (if m < 410 then 0 else (if m = 410 then 1043 else 8225)))) else (if m < 418 then (if m < 415 then (if m < 413 then 7987 else (if m = 413 then 3860 else 2057)) else (if m < 416 then 5655 else (if m = 416 then 1550 else 7203))) else (if m < 421 then (if m < 419 then 2063 else (if m = 419 then 0 else 1293)) else (if m < 423 then (if m = 421 then 0 else 11823) else (if m = 423 then 4893 else 6427))))) else (if m < 437 then (if m < 431 then (if m < 428 then (if m < 426 then 782 else (if m = 426 then 3097 else 3879)) else (if m < 429 then 10539 else (if m = 429 then 2330 else 790))) else (if m < 434 then (if m < 432 then 0 else (if m = 432 then 1038 else 0)) else (if m < 435 then 1804 else (if m = 435 then 2061 else 10541)))) else (if m < 443 then (if m < 440 then (if m < 438 then 270 else (if m = 438 then 4631 else 0)) else (if m < 441 then 526 else (if m = 441 then 2077 else 3089))) else (if m < 446 then (if m < 444 then 0 else (if m = 444 then 3353 else 4382)) else (if m < 448 then (if m = 446 then 12080 else 7978) else (if m = 448 then 271 else 0)))))) else (if m < 475 then (if m < 462 then (if m < 456 then (if m < 453 then (if m < 451 then 527 else (if m = 451 then 4639 else 8505)) else (if m < 454 then 8996 else (if m = 454 then 12337 else 4892))) else (if m < 459 then (if m < 457 then 2317 else (if m = 457 then 0 else 12594)) else (if m < 460 then 1549 else (if m = 460 then 1299 else 0)))) else (if m < 468 then (if m < 465 then (if m < 463 then 1545 else (if m = 463 then 0 else 3094)) else (if m < 466 then 2067 else (if m = 466 then 12851 else 0))) else (if m < 471 then (if m < 469 then 781 else (if m = 469 then 3107 else 3599)) else (if m < 473 then (if m = 471 then 9253 else 7712) else (if m = 473 then 2320 else 3868))))) else (if m < 487 then (if m < 481 then (if m < 478 then (if m < 476 then 1037 else (if m = 476 then 787 else 2581)) else (if m < 479 then 13108 else (if m = 479 then 0 else 777))) else (if m < 484 then (if m < 482 then 531 else (if m = 482 then 13365 else 525)) else (if m < 485 then 3351 else (if m = 485 then 3617 else 2840)))) else (if m < 493 then (if m < 490 then (if m < 488 then 0 else (if m = 488 then 6431 else 9510)) else (if m < 491 then 3344 else (if m = 491 then 0 else 4887))) else (if m < 496 then (if m < 494 then 1570 else (if m = 494 then 1033 else 3611)) else (if m < 498 then (if m = 496 then 4628 else 4374) else (if m = 498 then 2591 else 0)))))))

private def wit05 (m : ℕ) : ℕ :=
  (if m < 550 then (if m < 525 then (if m < 512 then (if m < 506 then (if m < 503 then (if m < 501 then 1560 else (if m = 501 then 7986 else 13622)) else (if m < 504 then 0 else (if m = 504 then 265 else 4898))) else (if m < 509 then (if m < 507 then 4629 else (if m = 507 then 2575 else 11573)) else (if m < 510 then 0 else (if m = 510 then 521 else 5141)))) else (if m < 518 then (if m < 515 then (if m < 513 then 2321 else (if m = 513 then 2341 else 13879)) else (if m < 516 then 6683 else (if m = 516 then 2335 else 2834))) else (if m < 521 then (if m < 519 then 1298 else (if m = 519 then 8235 else 1291)) else (if m < 523 then (if m = 521 then 0 else 5147) else (if m = 523 then 0 else 11065))))) else (if m < 537 then (if m < 531 then (if m < 528 then (if m < 526 then 1557 else (if m = 526 then 14136 else 1060)) else (if m < 529 then 2066 else (if m = 529 then 9525 else 794))) else (if m < 534 then (if m < 532 then 2073 else (if m = 532 then 1807 else 533)) else (if m < 535 then 5402 else (if m = 535 then 3619 else 8742)))) else (if m < 543 then (if m < 540 then (if m < 538 then 8500 else (if m = 538 then 14393 else 1049)) else (if m < 541 then 3345 else (if m = 541 then 0 else 14650))) else (if m < 546 then (if m < 544 then 9261 else (if m = 544 then 2574 else 6430)) else (if m < 548 then (if m = 546 then 1559 else 0) else (if m = 548 then 13109 else 1308)))))) else (if m < 575 then (if m < 562 then (if m < 556 then (if m < 553 then (if m < 551 then 2059 else (if m = 551 then 5672 else 1299)) else (if m < 554 then 3358 else (if m = 554 then 14907 else 3353))) else (if m < 559 then (if m < 557 then 12089 else (if m = 557 then 0 else 274)) else (if m < 560 then 4402 else (if m = 560 then 2576 else 284)))) else (if m < 568 then (if m < 565 then (if m < 563 then 15164 else (if m = 563 then 0 else 4893)) else (if m < 566 then 3904 else (if m = 566 then 15421 else 2840))) else (if m < 571 then (if m < 569 then 7459 else (if m = 569 then 0 else 2577)) else (if m < 573 then (if m = 571 then 0 else 2847) else (if m = 573 then 10795 else 1043))))) else (if m < 587 then (if m < 581 then (if m < 578 then (if m < 576 then 3866 else (if m = 576 then 3600 else 0)) else (if m < 579 then 10547 else (if m = 579 then 10285 else 3094))) else (if m < 584 then (if m < 582 then 4888 else (if m = 582 then 5916 else 3601)) else (if m < 585 then 7969 else (if m = 585 then 1808 else 15678)))) else (if m < 593 then (if m < 590 then (if m < 588 then 0 else (if m = 588 then 2074 else 2583)) else (if m < 591 then 4113 else (if m = 591 then 8243 else 4632))) else (if m < 596 then (if m < 594 then 0 else (if m = 594 then 1292 else 2841)) else (if m < 598 then (if m = 596 then 10055 else 11566) else (if m = 598 then 1547 else 0)))))))

private def wit06 (m : ℕ) : ℕ :=
  (if m < 650 then (if m < 625 then (if m < 612 then (if m < 606 then (if m < 603 then (if m < 601 then 281 else (if m = 601 then 0 else 790)) else (if m < 604 then 4627 else (if m = 604 then 14141 else 3348))) else (if m < 609 then (if m < 607 then 6426 else (if m = 607 then 0 else 534)) else (if m < 610 then 5147 else (if m = 610 then 1308 else 1315)))) else (if m < 618 then (if m < 615 then (if m < 613 then 1295 else (if m = 613 then 0 else 15935)) else (if m < 616 then 3869 else (if m = 616 then 779 else 0))) else (if m < 621 then (if m < 619 then 4900 else (if m = 619 then 0 else 544)) else (if m < 623 then (if m = 621 then 4633 else 16192) else (if m = 623 then 2593 else 2060))))) else (if m < 637 then (if m < 631 then (if m < 628 then (if m < 626 then 14652 else (if m = 626 then 16449 else 2063)) else (if m < 629 then 15165 else (if m = 629 then 2071 else 1035))) else (if m < 634 then (if m < 632 then 0 else (if m = 632 then 7465 else 11823)) else (if m < 635 then 16706 else (if m = 635 then 7462 else 4648)))) else (if m < 643 then (if m < 640 then (if m < 638 then 1559 else (if m = 638 then 2837 else 3354)) else (if m < 641 then 267 else (if m = 641 then 0 else 1579))) else (if m < 646 then (if m < 644 then 0 else (if m = 644 then 279 else 535)) else (if m < 648 then (if m = 646 then 523 else 0) else (if m = 648 then 3604 else 286)))))) else (if m < 675 then (if m < 662 then (if m < 656 then (if m < 653 then (if m < 651 then 2065 else (if m = 651 then 1551 else 13635)) else (if m < 654 then 0 else (if m = 654 then 7197 else 1071))) else (if m < 659 then (if m < 657 then 5146 else (if m = 657 then 2595 else 5403)) else (if m < 660 then 0 else (if m = 660 then 783 else 0)))) else (if m < 668 then (if m < 665 then (if m < 663 then 16963 else (if m = 663 then 3089 else 7975)) else (if m < 666 then 1296 else (if m = 666 then 1553 else 1039))) else (if m < 671 then (if m < 669 then 13125 else (if m = 669 then 12080 else 3107)) else (if m < 673 then (if m = 671 then 5678 else 1548) else (if m = 673 then 0 else 17220))))) else (if m < 687 then (if m < 681 then (if m < 678 then (if m < 676 then 527 else (if m = 676 then 2582 else 0)) else (if m < 679 then 6432 else (if m = 679 then 6169 else 1805))) else (if m < 684 then (if m < 682 then 8518 else (if m = 682 then 529 else 0)) else (if m < 685 then 2341 else (if m = 685 then 8225 else 2077)))) else (if m < 693 then (if m < 690 then (if m < 688 then 11574 else (if m = 688 then 5148 else 4138)) else (if m < 691 then 780 else (if m = 691 then 0 else 16193))) else (if m < 696 then (if m < 694 then 1819 else (if m = 694 then 17477 else 4139)) else (if m < 698 then (if m = 696 then 3857 else 1810) else (if m = 698 then 17734 else 12851)))))))

private def wit07 (m : ℕ) : ℕ :=
  (if m < 750 then (if m < 725 then (if m < 712 then (if m < 706 then (if m < 703 then (if m < 701 then 2833 else (if m = 701 then 0 else 540)) else (if m < 704 then 2845 else (if m = 704 then 1036 else 4641))) else (if m < 709 then (if m < 707 then 17991 else (if m = 707 then 5408 else 4387)) else (if m < 710 then 0 else (if m = 710 then 4884 else 3868)))) else (if m < 718 then (if m < 715 then (if m < 713 then 8997 else (if m = 713 then 784 else 268)) else (if m < 716 then 4115 else (if m = 716 then 15175 else 13108))) else (if m < 721 then (if m < 719 then 18248 else (if m = 719 then 0 else 524)) else (if m < 723 then (if m = 721 then 4129 else 3091) else (if m = 723 then 12086 else 16707))))) else (if m < 737 then (if m < 731 then (if m < 728 then (if m < 726 then 272 else (if m = 726 then 3351 else 0)) else (if m < 729 then 528 else (if m = 729 then 4123 else 4631))) else (if m < 734 then (if m < 732 then 4908 else (if m = 732 then 6431 else 0)) else (if m < 735 then 18505 else (if m = 735 then 6685 else 3088)))) else (if m < 743 then (if m < 740 then (if m < 738 then 6701 else (if m = 738 then 4639 else 0)) else (if m < 741 then 3353 else (if m = 741 then 5919 else 5155))) else (if m < 746 then (if m < 744 then 0 else (if m = 744 then 3349 else 7717)) else (if m < 748 then (if m = 746 then 18762 else 4911) else (if m = 748 then 1558 else 9007)))))) else (if m < 775 then (if m < 762 then (if m < 756 then (if m < 753 then (if m < 751 then 1567 else (if m = 751 then 0 else 6170)) else (if m < 754 then 10815 else (if m = 754 then 1294 else 2613))) else (if m < 759 then (if m < 757 then 1046 else (if m = 757 then 0 else 19019)) else (if m < 760 then 4629 else (if m = 760 then 534 else 0)))) else (if m < 768 then (if m < 765 then (if m < 763 then 7462 else (if m = 763 then 5924 else 16201)) else (if m < 766 then 2836 else (if m = 766 then 19276 else 9527))) else (if m < 771 then (if m < 769 then 2321 else (if m = 769 then 0 else 1049)) else (if m < 773 then (if m = 771 then 13114 else 17221) else (if m = 773 then 0 else 535))))) else (if m < 787 then (if m < 781 then (if m < 778 then (if m < 776 then 3356 else (if m = 776 then 9513 else 1298)) else (if m < 779 then 19533 else (if m = 779 then 1306 else 4634))) else (if m < 784 then (if m < 782 then 3097 else (if m = 782 then 4642 else 285)) else (if m < 785 then 2062 else (if m = 785 then 8998 else 7968)))) else (if m < 793 then (if m < 790 then (if m < 788 then 0 else (if m = 788 then 16205 else 11078)) else (if m < 791 then 4121 else (if m = 791 then 4396 else 2066))) else (if m < 796 then (if m < 794 then 290 else (if m = 794 then 19790 else 794)) else (if m < 798 then (if m = 796 then 17225 else 0) else (if m = 798 then 277 else 282)))))))

private def wit08 (m : ℕ) : ℕ :=
  (if m < 850 then (if m < 825 then (if m < 812 then (if m < 806 then (if m < 803 then (if m < 801 then 3602 else (if m = 801 then 5402 else 20047)) else (if m < 804 then 2595 else (if m = 804 then 3371 else 6944))) else (if m < 809 then (if m < 807 then 2839 else (if m = 807 then 12863 else 9005)) else (if m < 810 then 0 else (if m = 810 then 2832 else 0)))) else (if m < 818 then (if m < 815 then (if m < 813 then 542 else (if m = 813 then 13885 else 799)) else (if m < 816 then 3127 else (if m = 816 then 1554 else 1580))) else (if m < 821 then (if m < 819 then 20304 else (if m = 819 then 1571 else 3869)) else (if m < 823 then (if m = 821 then 0 else 8225) else (if m = 823 then 0 else 7987))))) else (if m < 837 then (if m < 831 then (if m < 828 then (if m < 826 then 786 else (if m = 826 then 3860 else 0)) else (if m < 829 then 5411 else (if m = 829 then 0 else 5655))) else (if m < 834 then (if m < 832 then 14397 else (if m = 832 then 1550 else 2324)) else (if m < 835 then 7203 else (if m = 835 then 9767 else 4122)))) else (if m < 843 then (if m < 840 then (if m < 838 then 274 else (if m = 838 then 20561 else 0)) else (if m < 841 then 1293 else (if m = 841 then 4653 else 20818))) else (if m < 846 then (if m < 844 then 10823 else (if m = 844 then 15195 else 3862)) else (if m < 848 then (if m = 846 then 4893 else 5143) else (if m = 848 then 6686 else 15421)))))) else (if m < 875 then (if m < 862 then (if m < 856 then (if m < 853 then (if m < 851 then 782 else (if m = 851 then 2332 else 7459)) else (if m < 854 then 0 else (if m = 854 then 3879 else 2577))) else (if m < 859 then (if m < 857 then 10539 else (if m = 857 then 0 else 2330)) else (if m < 860 then 0 else (if m = 860 then 5148 else 5930)))) else (if m < 868 then (if m < 865 then (if m < 863 then 21075 else (if m = 863 then 0 else 1038)) else (if m < 866 then 4663 else (if m = 866 then 21332 else 13112))) else (if m < 871 then (if m < 869 then 1329 else (if m = 869 then 9271 else 2061)) else (if m < 873 then (if m = 871 then 4117 else 10541) else (if m = 873 then 5916 else 270))))) else (if m < 887 then (if m < 881 then (if m < 878 then (if m < 876 then 5412 else (if m = 876 then 7969 else 0)) else (if m < 879 then 21589 else (if m = 879 then 14911 else 526))) else (if m < 884 then (if m < 882 then 0 else (if m = 882 then 2077 else 0)) else (if m < 885 then 3357 else (if m = 885 then 2073 else 21846)))) else (if m < 893 then (if m < 890 then (if m < 888 then 0 else (if m = 888 then 3353 else 4400)) else (if m < 891 then 4382 else (if m = 891 then 6171 else 18769))) else (if m < 896 then (if m < 894 then 1561 else (if m = 894 then 7978 else 10281)) else (if m < 898 then (if m = 896 then 2325 else 4904) else (if m = 898 then 22103 else 4384)))))))

private def wit09 (m : ℕ) : ℕ :=
  (if m < 950 then (if m < 925 then (if m < 912 then (if m < 906 then (if m < 903 then (if m < 901 then 281 else (if m = 901 then 537 else 4639)) else (if m < 904 then 5159 else (if m = 904 then 8505 else 7215))) else (if m < 909 then (if m < 907 then 8996 else (if m = 907 then 0 else 18261)) else (if m < 910 then 11832 else (if m = 910 then 4892 else 0)))) else (if m < 918 then (if m < 915 then (if m < 913 then 4375 else (if m = 913 then 3113 else 22360)) else (if m < 916 then 1308 else (if m = 916 then 19793 else 561))) else (if m < 921 then (if m < 919 then 1549 else (if m = 919 then 0 else 1299)) else (if m < 923 then (if m = 921 then 14403 else 22617) else (if m = 923 then 6194 else 3861))))) else (if m < 937 then (if m < 931 then (if m < 928 then (if m < 926 then 3101 else (if m = 926 then 22874 else 4900)) else (if m < 929 then 2584 else (if m = 929 then 0 else 2067))) else (if m < 934 then (if m < 932 then 796 else (if m = 932 then 22632 else 16192)) else (if m < 935 then 23131 else (if m = 935 then 284 else 781)))) else (if m < 943 then (if m < 940 then (if m < 938 then 0 else (if m = 938 then 3107 else 15427)) else (if m < 941 then 293 else (if m = 941 then 0 else 9253))) else (if m < 946 then (if m < 944 then 4135 else (if m = 944 then 7712 else 1812)) else (if m < 948 then (if m = 946 then 2320 else 0) else (if m = 948 then 8242 else 3376)))))) else (if m < 975 then (if m < 962 then (if m < 956 then (if m < 953 then (if m < 951 then 1037 else (if m = 951 then 2665 else 787)) else (if m < 954 then 0 else (if m = 954 then 2581 else 8751))) else (if m < 959 then (if m < 957 then 20309 else (if m = 957 then 4890 else 23388)) else (if m < 960 then 2362 else (if m = 960 then 269 else 24172)))) else (if m < 968 then (if m < 965 then (if m < 963 then 531 else (if m = 963 then 1579 else 20819)) else (if m < 966 then 6711 else (if m = 966 then 525 else 0))) else (if m < 971 then (if m < 969 then 3351 else (if m = 969 then 1051 else 3617)) else (if m < 973 then (if m = 971 then 0 else 6178) else (if m = 973 then 1075 else 23645))))) else (if m < 987 then (if m < 981 then (if m < 978 then (if m < 976 then 2065 else (if m = 976 then 7716 else 0)) else (if m < 979 then 9510 else (if m = 979 then 4141 else 3610))) else (if m < 984 then (if m < 982 then 4392 else (if m = 982 then 23902 else 0)) else (if m < 985 then 4887 else (if m = 985 then 11309 else 1570)))) else (if m < 993 then (if m < 990 then (if m < 988 then 4641 else (if m = 988 then 2072 else 2589)) else (if m < 991 then 3611 else (if m = 991 then 0 else 6943))) else (if m < 996 then (if m < 994 then 16963 else (if m = 994 then 4374 else 10546)) else (if m < 998 then (if m = 996 then 4911 else 0) else (if m = 998 then 24159 else 1553)))))))

private def wit10 (m : ℕ) : ℕ :=
  (if m < 1050 then (if m < 1025 then (if m < 1012 then (if m < 1006 then (if m < 1003 then (if m < 1001 then 1560 else (if m = 1001 then 4376 else 7986)) else (if m < 1004 then 3603 else (if m = 1004 then 20827 else 3107))) else (if m < 1009 then (if m < 1007 then 24416 else (if m = 1007 then 12857 else 785)) else (if m < 1010 then 0 else (if m = 1010 then 4898 else 17220)))) else (if m < 1018 then (if m < 1015 then (if m < 1013 then 536 else (if m = 1013 then 0 else 2575)) else (if m < 1016 then 1041 else (if m = 1016 then 11573 else 6432))) else (if m < 1021 then (if m < 1019 then 24673 else (if m = 1019 then 0 else 273)) else (if m < 1023 then (if m = 1021 then 0 else 5141) else (if m = 1023 then 529 else 1301))))) else (if m < 1037 then (if m < 1031 then (if m < 1028 then (if m < 1026 then 1300 else (if m = 1026 then 2341 else 9785)) else (if m < 1029 then 21849 else (if m = 1029 then 2077 else 6683))) else (if m < 1034 then (if m < 1032 then 0 else (if m = 1032 then 2335 else 0)) else (if m < 1035 then 2834 else (if m = 1035 then 1822 else 1827)))) else (if m < 1043 then (if m < 1040 then (if m < 1038 then 3350 else (if m = 1038 then 8235 else 0)) else (if m < 1041 then 2068 else (if m = 1041 then 16206 else 24930))) else (if m < 1046 then (if m < 1044 then 7717 else (if m = 1044 then 285 else 541)) else (if m < 1048 then (if m = 1046 then 25187 else 13905) else (if m = 1048 then 11065 else 0)))))) else (if m < 1075 then (if m < 1062 then (if m < 1056 then (if m < 1053 then (if m < 1051 then 1557 else (if m = 1051 then 0 else 21853)) else (if m < 1054 then 6946 else (if m = 1054 then 1060 else 11823))) else (if m < 1059 then (if m < 1057 then 789 else (if m = 1057 then 8996 else 9525)) else (if m < 1060 then 17991 else (if m = 1060 then 10029 else 0)))) else (if m < 1068 then (if m < 1065 then (if m < 1063 then 2073 else (if m = 1063 then 0 else 1807)) else (if m < 1066 then 7459 else (if m = 1066 then 533 else 3617))) else (if m < 1071 then (if m < 1069 then 8997 else (if m = 1069 then 0 else 3619)) else (if m < 1073 then (if m = 1071 then 4658 else 8742) else (if m = 1073 then 788 else 8500))))) else (if m < 1087 then (if m < 1081 then (if m < 1078 then (if m < 1076 then 6440 else (if m = 1076 then 20839 else 18248)) else (if m < 1079 then 1049 else (if m = 1079 then 3360 else 3345))) else (if m < 1084 then (if m < 1082 then 3373 else (if m = 1082 then 25444 else 3091)) else (if m < 1085 then 21859 else (if m = 1085 then 276 else 9261)))) else (if m < 1093 then (if m < 1090 then (if m < 1088 then 0 else (if m = 1088 then 532 else 7460)) else (if m < 1091 then 6430 else (if m = 1091 then 0 else 5923))) else (if m < 1096 then (if m < 1094 then 0 else (if m = 1094 then 25701 else 4631)) else (if m < 1098 then (if m = 1096 then 13109 else 0) else (if m = 1098 then 1308 else 8231)))))))

private def wit11 (m : ℕ) : ℕ :=
  (if m < 1150 then (if m < 1125 then (if m < 1112 then (if m < 1106 then (if m < 1103 then (if m < 1101 then 5407 else (if m = 1101 then 10339 else 5672)) else (if m < 1104 then 0 else (if m = 1104 then 5401 else 4133))) else (if m < 1109 then (if m < 1107 then 3358 else (if m = 1107 then 3625 else 23393)) else (if m < 1110 then 0 else (if m = 1110 then 3353 else 6173)))) else (if m < 1118 then (if m < 1115 then (if m < 1113 then 12089 else (if m = 1113 then 3882 else 25958)) else (if m < 1116 then 10807 else (if m = 1116 then 3349 else 0))) else (if m < 1121 then (if m < 1119 then 4402 else (if m = 1119 then 17234 else 2576)) else (if m < 1123 then (if m = 1121 then 2856 else 284) else (if m = 1123 then 0 else 23905))))) else (if m < 1137 then (if m < 1131 then (if m < 1128 then (if m < 1126 then 6689 else (if m = 1126 then 26215 else 6699)) else (if m < 1129 then 4893 else (if m = 1129 then 0 else 3904))) else (if m < 1134 then (if m < 1132 then 7205 else (if m = 1132 then 22889 else 7987)) else (if m < 1135 then 2840 else (if m = 1135 then 9787 else 9256)))) else (if m < 1143 then (if m < 1140 then (if m < 1138 then 16977 else (if m = 1138 then 26472 else 10295)) else (if m < 1141 then 3365 else (if m = 1141 then 9510 else 26729))) else (if m < 1146 then (if m < 1144 then 4400 else (if m = 1144 then 2847 else 12594)) else (if m < 1148 then (if m = 1146 then 10795 else 5414) else (if m = 1148 then 558 else 18511)))))) else (if m < 1175 then (if m < 1162 then (if m < 1156 then (if m < 1153 then (if m < 1151 then 3866 else (if m = 1151 then 0 else 4373)) else (if m < 1154 then 0 else (if m = 1154 then 26986 else 2336))) else (if m < 1159 then (if m < 1157 then 10547 else (if m = 1157 then 1832 else 10285)) else (if m < 1160 then 3605 else (if m = 1160 then 3094 else 2335)))) else (if m < 1168 then (if m < 1165 then (if m < 1163 then 4888 else (if m = 1163 then 0 else 3391)) else (if m < 1166 then 9833 else (if m = 1166 then 3601 else 19023))) else (if m < 1171 then (if m < 1169 then 9260 else (if m = 1169 then 12615 else 1808)) else (if m < 1173 then (if m = 1171 then 0 else 25445) else (if m = 1173 then 6435 else 27243))))) else (if m < 1187 then (if m < 1181 then (if m < 1178 then (if m < 1176 then 5667 else (if m = 1176 then 2074 else 3884)) else (if m < 1179 then 2583 else (if m = 1179 then 7968 else 5674))) else (if m < 1184 then (if m < 1182 then 0 else (if m = 1182 then 8243 else 5657)) else (if m < 1185 then 4632 else (if m = 1185 then 2597 else 27500)))) else (if m < 1193 then (if m < 1190 then (if m < 1188 then 0 else (if m = 1188 then 2323 else 1823)) else (if m < 1191 then 2841 else (if m = 1191 then 12391 else 10055))) else (if m < 1196 then (if m < 1194 then 0 else (if m = 1194 then 11566 else 6484)) else (if m < 1198 then (if m = 1196 then 1050 else 2838) else (if m = 1198 then 27757 else 4902)))))))

private def wit12 (m : ℕ) : ℕ :=
  (if m < 1250 then (if m < 1225 then (if m < 1212 then (if m < 1206 then (if m < 1203 then (if m < 1201 then 538 else (if m = 1201 then 0 else 28014)) else (if m < 1204 then 20047 else (if m = 1204 then 4638 else 13365))) else (if m < 1209 then (if m < 1207 then 4627 else (if m = 1207 then 4119 else 14141)) else (if m < 1210 then 5404 else (if m = 1210 then 3348 else 8498)))) else (if m < 1218 then (if m < 1215 then (if m < 1213 then 9005 else (if m = 1213 then 0 else 28271)) else (if m < 1216 then 2850 else (if m = 1216 then 3355 else 0))) else (if m < 1221 then (if m < 1219 then 5147 else (if m = 1219 then 1312 else 3879)) else (if m < 1223 then (if m = 1221 then 799 else 1315) else (if m = 1223 then 0 else 1295))))) else (if m < 1237 then (if m < 1231 then (if m < 1228 then (if m < 1226 then 8227 else (if m = 1226 then 28528 else 16987)) else (if m < 1229 then 24943 else (if m = 1229 then 0 else 3869))) else (if m < 1234 then (if m < 1232 then 0 else (if m = 1232 then 2590 else 563)) else (if m < 1235 then 28785 else (if m = 1235 then 800 else 7987)))) else (if m < 1243 then (if m < 1240 then (if m < 1238 then 0 else (if m = 1238 then 29042 else 3093)) else (if m < 1241 then 544 else (if m = 1241 then 5430 else 4633))) else (if m < 1246 then (if m < 1244 then 2864 else (if m = 1244 then 26477 else 810)) else (if m < 1248 then (if m = 1246 then 2593 else 3364) else (if m = 1248 then 1303 else 0)))))) else (if m < 1275 then (if m < 1262 then (if m < 1256 then (if m < 1253 then (if m < 1251 then 14652 else (if m = 1251 then 7470 else 25969)) else (if m < 1254 then 5950 else (if m = 1254 then 2063 else 13622))) else (if m < 1259 then (if m < 1257 then 15165 else (if m = 1257 then 18521 else 2071)) else (if m < 1260 then 0 else (if m = 1260 then 3863 else 2348)))) else (if m < 1268 then (if m < 1265 then (if m < 1263 then 29299 else (if m = 1263 then 20818 else 10284)) else (if m < 1266 then 2326 else (if m = 1266 then 11823 else 6195))) else (if m < 1271 then (if m < 1269 then 27501 else (if m = 1269 then 5673 else 7462)) else (if m < 1273 then (if m = 1271 then 3636 else 4648) else (if m = 1273 then 9781 else 1559))))) else (if m < 1287 then (if m < 1281 then (if m < 1278 then (if m < 1276 then 2579 else (if m = 1276 then 2837 else 0)) else (if m < 1279 then 3354 else (if m = 1279 then 0 else 791))) else (if m < 1284 then (if m < 1282 then 10540 else (if m = 1282 then 29556 else 0)) else (if m < 1285 then 9007 else (if m = 1285 then 13114 else 29813)))) else (if m < 1293 then (if m < 1290 then (if m < 1288 then 8745 else (if m = 1288 then 279 else 0)) else (if m < 1291 then 535 else (if m = 1291 then 0 else 4383))) else (if m < 1296 then (if m < 1294 then 18525 else (if m = 1294 then 30070 else 823)) else (if m < 1298 then (if m = 1296 then 3604 else 0) else (if m = 1298 then 286 else 19547)))))))

private def wit13 (m : ℕ) : ℕ :=
  (if m < 1350 then (if m < 1325 then (if m < 1312 then (if m < 1306 then (if m < 1303 then (if m < 1301 then 1811 else (if m = 1301 then 0 else 1551)) else (if m < 1304 then 0 else (if m = 1304 then 13635 else 2612))) else (if m < 1309 then (if m < 1307 then 30327 else (if m = 1307 then 0 else 12858)) else (if m < 1310 then 6948 else (if m = 1310 then 1071 else 4643)))) else (if m < 1318 then (if m < 1315 then (if m < 1313 then 5146 else (if m = 1313 then 5918 else 2595)) else (if m < 1316 then 14136 else (if m = 1316 then 5403 else 17507))) else (if m < 1321 then (if m < 1319 then 30584 else (if m = 1319 then 0 else 783)) else (if m < 1323 then (if m = 1321 then 0 else 30841) else (if m = 1323 then 3361 else 28019))))) else (if m < 1337 then (if m < 1331 then (if m < 1328 then (if m < 1326 then 3375 else (if m = 1326 then 3089 else 0)) else (if m < 1329 then 9776 else (if m = 1329 then 20318 else 1296))) else (if m < 1334 then (if m < 1332 then 5928 else (if m = 1332 then 7461 else 11077)) else (if m < 1335 then 1039 else (if m = 1335 then 1330 else 13125)))) else (if m < 1343 then (if m < 1340 then (if m < 1338 then 15183 else (if m = 1338 then 12080 else 4390)) else (if m < 1341 then 7720 else (if m = 1341 then 7978 else 5678))) else (if m < 1346 then (if m < 1344 then 6198 else (if m = 1344 then 271 else 12863)) else (if m < 1348 then (if m = 1346 then 31098 else 21593) else (if m = 1348 then 29045 else 3864)))))) else (if m < 1375 then (if m < 1362 then (if m < 1356 then (if m < 1353 then (if m < 1351 then 527 else (if m = 1351 then 9263 else 2582)) else (if m < 1354 then 4639 else (if m = 1354 then 31355 else 13885))) else (if m < 1359 then (if m < 1357 then 11842 else (if m = 1357 then 12859 else 6169)) else (if m < 1360 then 3900 else (if m = 1360 then 2064 else 0)))) else (if m < 1368 then (if m < 1365 then (if m < 1363 then 8518 else (if m = 1363 then 2849 else 815)) else (if m < 1366 then 4892 else (if m = 1366 then 31612 else 0))) else (if m < 1371 then (if m < 1369 then 2341 else (if m = 1369 then 19794 else 8225)) else (if m < 1373 then (if m = 1371 then 22107 else 3624) else (if m = 1373 then 0 else 11574))))) else (if m < 1387 then (if m < 1381 then (if m < 1378 then (if m < 1376 then 2603 else (if m = 1376 then 8487 else 1814)) else (if m < 1379 then 4138 else (if m = 1379 then 11309 else 1299))) else (if m < 1384 then (if m < 1382 then 0 else (if m = 1382 then 31869 else 22617)) else (if m < 1385 then 16193 else (if m = 1385 then 14907 else 1819)))) else (if m < 1393 then (if m < 1390 then (if m < 1388 then 1316 else (if m = 1388 then 30071 else 19557)) else (if m < 1391 then 4139 else (if m = 1391 then 3619 else 1564))) else (if m < 1396 then (if m < 1394 then 10036 else (if m = 1394 then 1810 else 2067)) else (if m < 1398 then (if m = 1396 then 29563 else 11573) else (if m = 1398 then 12851 else 0)))))))

private def wit14 (m : ℕ) : ℕ :=
  (if m < 1450 then (if m < 1425 then (if m < 1412 then (if m < 1406 then (if m < 1403 then (if m < 1401 then 2833 else (if m = 1401 then 19049 else 32126)) else (if m < 1404 then 804 else (if m = 1404 then 540 else 13634))) else (if m < 1409 then (if m < 1407 then 2845 else (if m = 1407 then 3107 else 1552)) else (if m < 1410 then 0 else (if m = 1410 then 4641 else 6462)))) else (if m < 1418 then (if m < 1415 then (if m < 1413 then 30587 else (if m = 1413 then 9253 else 5408)) else (if m < 1416 then 14144 else (if m = 1416 then 4387 else 822))) else (if m < 1421 then (if m < 1419 then 32383 else (if m = 1419 then 1555 else 7459)) else (if m < 1423 then (if m = 1421 then 4915 else 3868) else (if m = 1423 then 0 else 11824))))) else (if m < 1437 then (if m < 1431 then (if m < 1428 then (if m < 1426 then 2865 else (if m = 1426 then 784 else 0)) else (if m < 1429 then 787 else (if m = 1429 then 0 else 4115))) else (if m < 1434 then (if m < 1432 then 2581 else (if m = 1432 then 15175 else 0)) else (if m < 1435 then 13108 else (if m = 1435 then 1043 else 28039)))) else (if m < 1443 then (if m < 1440 then (if m < 1438 then 22878 else (if m = 1438 then 32640 else 0)) else (if m < 1441 then 1040 else (if m = 1441 then 18262 else 4129))) else (if m < 1446 then (if m < 1444 then 531 else (if m = 1444 then 3102 else 13112)) else (if m < 1448 then (if m = 1446 then 12086 else 0) else (if m = 1448 then 16707 else 5411)))))) else (if m < 1475 then (if m < 1462 then (if m < 1456 then (if m < 1453 then (if m < 1451 then 272 else (if m = 1451 then 0 else 3351)) else (if m < 1454 then 0 else (if m = 1454 then 32897 else 3878))) else (if m < 1459 then (if m < 1457 then 528 else (if m = 1457 then 1302 else 4123)) else (if m < 1460 then 0 else (if m = 1460 then 8750 else 23392)))) else (if m < 1468 then (if m < 1465 then (if m < 1463 then 4908 else (if m = 1463 then 1589 else 6431)) else (if m < 1466 then 14401 else (if m = 1466 then 33154 else 9000))) else (if m < 1471 then (if m < 1469 then 34440 else (if m = 1469 then 6988 else 6685)) else (if m < 1473 then (if m = 1471 then 0 else 2070) else (if m = 1473 then 23902 else 6701))))) else (if m < 1487 then (if m < 1481 then (if m < 1478 then (if m < 1476 then 5157 else (if m = 1476 then 803 else 11568)) else (if m < 1479 then 33411 else (if m = 1479 then 547 else 3353))) else (if m < 1484 then (if m < 1482 then 0 else (if m = 1482 then 5919 else 0)) else (if m < 1485 then 809 else (if m = 1485 then 1065 else 33668)))) else (if m < 1493 then (if m < 1490 then (if m < 1488 then 0 else (if m = 1488 then 2586 else 0)) else (if m < 1491 then 7717 else (if m = 1491 then 4662 else 31109))) else (if m < 1496 then (if m < 1494 then 0 else (if m = 1494 then 4911 else 3607)) else (if m < 1498 then (if m = 1496 then 1558 else 23394) else (if m = 1498 then 9007 else 0)))))))

private def wit15 (m : ℕ) : ℕ :=
  (if m < 1550 then (if m < 1525 then (if m < 1512 then (if m < 1506 then (if m < 1503 then (if m < 1501 then 1584 else (if m = 1501 then 3379 else 33925)) else (if m < 1504 then 7986 else (if m = 1504 then 9511 else 790))) else (if m < 1509 then (if m < 1507 then 10815 else (if m = 1507 then 4945 else 6182)) else (if m < 1510 then 22633 else (if m = 1510 then 2613 else 0)))) else (if m < 1518 then (if m < 1515 then (if m < 1513 then 1046 else (if m = 1513 then 3103 else 34182)) else (if m < 1516 then 9005 else (if m = 1516 then 32643 else 278))) else (if m < 1521 then (if m < 1519 then 4629 else (if m = 1519 then 3366 else 534)) else (if m < 1523 then (if m = 1521 then 6436 else 34439) else (if m = 1523 then 0 else 13382))))) else (if m < 1537 then (if m < 1531 then (if m < 1528 then (if m < 1526 then 12361 else (if m = 1526 then 5924 else 18553)) else (if m < 1529 then 16201 else (if m = 1529 then 7203 else 2836))) else (if m < 1534 then (if m < 1532 then 0 else (if m = 1532 then 33155 else 15436)) else (if m < 1535 then 9527 else (if m = 1535 then 15174 else 2321)))) else (if m < 1543 then (if m < 1540 then (if m < 1538 then 10302 else (if m = 1538 then 34696 else 5671)) else (if m < 1541 then 2590 else (if m = 1541 then 3352 else 13114))) else (if m < 1546 then (if m < 1544 then 0 else (if m = 1544 then 17221 else 2360)) else (if m < 1548 then (if m = 1546 then 34953 else 4133) else (if m = 1548 then 2335 else 0)))))) else (if m < 1575 then (if m < 1562 then (if m < 1556 then (if m < 1553 then (if m < 1551 then 3356 else (if m = 1551 then 2069 else 11318)) else (if m < 1554 then 0 else (if m = 1554 then 1298 else 13893))) else (if m < 1559 then (if m < 1557 then 33159 else (if m = 1557 then 575 else 1306)) else (if m < 1560 then 0 else (if m = 1560 then 4634 else 4946)))) else (if m < 1568 then (if m < 1565 then (if m < 1563 then 3097 else (if m = 1563 then 24169 else 4642)) else (if m < 1566 then 16449 else (if m = 1566 then 285 else 0))) else (if m < 1571 then (if m < 1569 then 2074 else (if m = 1569 then 25187 else 8998)) else (if m < 1573 then (if m = 1571 then 0 else 14402) else (if m = 1573 then 312 else 35210))))) else (if m < 1587 then (if m < 1581 then (if m < 1578 then (if m < 1576 then 1557 else (if m = 1576 then 16205 else 2591)) else (if m < 1579 then 11078 else (if m = 1579 then 0 else 5688))) else (if m < 1584 then (if m < 1582 then 8229 else (if m = 1582 then 4396 else 0)) else (if m < 1585 then 2066 else (if m = 1585 then 11345 else 290)))) else (if m < 1593 then (if m < 1590 then (if m < 1588 then 25189 else (if m = 1588 then 33165 else 1613)) else (if m < 1591 then 794 else (if m = 1591 then 1045 else 17225))) else (if m < 1596 then (if m < 1594 then 4387 else (if m = 1594 then 35467 else 2342)) else (if m < 1598 then (if m = 1596 then 277 else 0) else (if m = 1598 then 282 else 533)))))))

private def wit16 (m : ℕ) : ℕ :=
  (if m < 1650 then (if m < 1625 then (if m < 1612 then (if m < 1606 then (if m < 1603 then (if m < 1601 then 538 else (if m = 1601 then 0 else 5402)) else (if m < 1604 then 12594 else (if m = 1604 then 33679 else 4659))) else (if m < 1609 then (if m < 1607 then 2595 else (if m = 1607 then 0 else 3371)) else (if m < 1610 then 0 else (if m = 1610 then 6944 else 8500)))) else (if m < 1618 then (if m < 1615 then (if m < 1613 then 2839 else (if m = 1613 then 0 else 12863)) else (if m < 1616 then 5145 else (if m = 1616 then 11832 else 2079))) else (if m < 1621 then (if m < 1619 then 35724 else (if m = 1619 then 0 else 1054)) else (if m < 1623 then (if m = 1621 then 0 else 35981) else (if m = 1623 then 25444 else 542))))) else (if m < 1637 then (if m < 1631 then (if m < 1628 then (if m < 1626 then 1567 else (if m = 1626 then 13885 else 0)) else (if m < 1629 then 799 else (if m = 1629 then 9008 else 3127))) else (if m < 1634 then (if m < 1632 then 2643 else (if m = 1632 then 1554 else 543)) else (if m < 1635 then 1580 else (if m = 1635 then 4392 else 35215)))) else (if m < 1643 then (if m < 1640 then (if m < 1638 then 0 else (if m = 1638 then 1571 else 1352)) else (if m < 1641 then 3869 else (if m = 1641 then 25701 else 36238))) else (if m < 1646 then (if m < 1644 then 4675 else (if m = 1644 then 11581 else 4641)) else (if m < 1648 then (if m = 1646 then 36495 else 5177) else (if m = 1648 then 11324 else 5406)))))) else (if m < 1675 then (if m < 1662 then (if m < 1656 then (if m < 1653 then (if m < 1651 then 786 else (if m = 1651 then 7711 else 2867)) else (if m < 1654 then 6716 else (if m = 1654 then 36752 else 16963))) else (if m < 1659 then (if m < 1657 then 5411 else (if m = 1657 then 0 else 37009)) else (if m < 1660 then 2597 else (if m = 1660 then 4911 else 7980)))) else (if m < 1668 then (if m < 1665 then (if m < 1663 then 14397 else (if m = 1663 then 0 else 1042)) else (if m < 1666 then 6691 else (if m = 1666 then 2324 else 0))) else (if m < 1671 then (if m < 1669 then 8519 else (if m = 1669 then 0 else 9767)) else (if m < 1673 then (if m = 1671 then 19077 else 4122) else (if m = 1673 then 12343 else 274))))) else (if m < 1687 then (if m < 1681 then (if m < 1678 then (if m < 1676 then 806 else (if m = 1676 then 35996 else 4402)) else (if m < 1679 then 37266 else (if m = 1679 then 294 else 530))) else (if m < 1684 then (if m < 1682 then 21360 else (if m = 1682 then 4653 else 2085)) else (if m < 1685 then 34199 else (if m = 1685 then 14923 else 10823)))) else (if m < 1693 then (if m < 1690 then (if m < 1688 then 13365 else (if m = 1688 then 15195 else 23922)) else (if m < 1691 then 3862 else (if m = 1691 then 1061 else 4893))) else (if m < 1696 then (if m < 1694 then 0 else (if m = 1694 then 5143 else 3904)) else (if m < 1698 then (if m = 1696 then 6686 else 0) else (if m = 1698 then 15421 else 0)))))))

private def wit17 (m : ℕ) : ℕ :=
  (if m < 1750 then (if m < 1725 then (if m < 1712 then (if m < 1706 then (if m < 1703 then (if m < 1701 then 3873 else (if m = 1701 then 2840 else 2332)) else (if m < 1704 then 3129 else (if m = 1704 then 7459 else 5677))) else (if m < 1709 then (if m < 1707 then 37523 else (if m = 1707 then 24185 else 3879)) else (if m < 1710 then 0 else (if m = 1710 then 2577 else 6193)))) else (if m < 1718 then (if m < 1715 then (if m < 1713 then 12344 else (if m = 1713 then 25709 else 37780)) else (if m < 1716 then 8747 else (if m = 1716 then 5413 else 9057))) else (if m < 1721 then (if m < 1719 then 38037 else (if m = 1719 then 3135 else 5148)) else (if m < 1723 then (if m = 1721 then 0 else 5930) else (if m = 1723 then 0 else 36247))))) else (if m < 1737 then (if m < 1731 then (if m < 1728 then (if m < 1726 then 3866 else (if m = 1726 then 38294 else 4655)) else (if m < 1729 then 2843 else (if m = 1729 then 3627 else 4663))) else (if m < 1734 then (if m < 1732 then 25966 else (if m = 1732 then 37781 else 0)) else (if m < 1735 then 13112 else (if m = 1735 then 14927 else 1329)))) else (if m < 1743 then (if m < 1740 then (if m < 1738 then 9263 else (if m = 1738 then 9271 else 4394)) else (if m < 1741 then 10290 else (if m = 1741 then 0 else 4117))) else (if m < 1746 then (if m < 1744 then 7219 else (if m = 1744 then 12858 else 12885)) else (if m < 1748 then (if m = 1746 then 5916 else 0) else (if m = 1748 then 4132 else 8743)))))) else (if m < 1775 then (if m < 1762 then (if m < 1756 then (if m < 1753 then (if m < 1751 then 5412 else (if m = 1751 then 3880 else 7969)) else (if m < 1754 then 0 else (if m = 1754 then 38551 else 4901))) else (if m < 1759 then (if m < 1757 then 39580 else (if m = 1757 then 6488 else 14911)) else (if m < 1760 then 0 else (if m = 1760 then 1809 else 18314)))) else (if m < 1768 then (if m < 1765 then (if m < 1763 then 38808 else (if m = 1763 then 5422 else 7455)) else (if m < 1766 then 10845 else (if m = 1766 then 39065 else 2583))) else (if m < 1771 then (if m < 1769 then 3357 else (if m = 1769 then 2328 else 2073)) else (if m < 1773 then (if m = 1771 then 3111 else 36763) else (if m = 1773 then 8506 else 39322))))) else (if m < 1787 then (if m < 1781 then (if m < 1778 then (if m < 1776 then 3642 else (if m = 1776 then 2592 else 0)) else (if m < 1779 then 4400 else (if m = 1779 then 26994 else 5696))) else (if m < 1784 then (if m < 1782 then 14947 else (if m = 1782 then 6171 else 0)) else (if m < 1785 then 18769 else (if m = 1785 then 4380 else 1561)))) else (if m < 1793 then (if m < 1790 then (if m < 1788 then 0 else (if m = 1788 then 13906 else 0)) else (if m < 1791 then 10281 else (if m = 1791 then 9014 else 1815))) else (if m < 1796 then (if m < 1794 then 1870 else (if m = 1794 then 4904 else 18248)) else (if m < 1798 then (if m = 1796 then 38809 else 22910) else (if m = 1798 then 4384 else 12604)))))))

private def wit18 (m : ℕ) : ℕ :=
  (if m < 1850 then (if m < 1825 then (if m < 1812 then (if m < 1806 then (if m < 1803 then (if m < 1801 then 281 else (if m = 1801 then 0 else 537)) else (if m < 1804 then 28014 else (if m = 1804 then 3106 else 4894))) else (if m < 1809 then (if m < 1807 then 5159 else (if m = 1807 then 8482 else 11842)) else (if m < 1810 then 8239 else (if m = 1810 then 7215 else 0)))) else (if m < 1818 then (if m < 1815 then (if m < 1813 then 16458 else (if m = 1813 then 1827 else 39579)) else (if m < 1816 then 3368 else (if m = 1816 then 18261 else 7465))) else (if m < 1821 then (if m < 1819 then 11832 else (if m = 1819 then 7485 else 5923)) else (if m < 1823 then (if m = 1821 then 28271 else 39836) else (if m = 1823 then 0 else 4375))))) else (if m < 1837 then (if m < 1831 then (if m < 1828 then (if m < 1826 then 8516 else (if m = 1826 then 3113 else 5147)) else (if m < 1829 then 35237 else (if m = 1829 then 10805 else 1308))) else (if m < 1834 then (if m < 1832 then 0 else (if m = 1832 then 19793 else 1315)) else (if m < 1835 then 561 else (if m = 1835 then 17995 else 2080)))) else (if m < 1843 then (if m < 1840 then (if m < 1838 then 3651 else (if m = 1838 then 40093 else 28528)) else (if m < 1841 then 2580 else (if m = 1841 then 12094 else 14403))) else (if m < 1846 then (if m < 1844 then 551 else (if m = 1844 then 36771 else 803)) else (if m < 1848 then (if m = 1846 then 6194 else 0) else (if m = 1848 then 3861 else 9023)))))) else (if m < 1875 then (if m < 1862 then (if m < 1856 then (if m < 1853 then (if m < 1851 then 3101 else (if m = 1851 then 22673 else 38813)) else (if m < 1854 then 1842 else (if m = 1854 then 4900 else 3882))) else (if m < 1859 then (if m < 1857 then 2584 else (if m = 1857 then 28020 else 40350)) else (if m < 1860 then 7723 else (if m = 1860 then 544 else 0)))) else (if m < 1868 then (if m < 1865 then (if m < 1863 then 796 else (if m = 1863 then 4633 else 22632)) else (if m < 1866 then 16728 else (if m = 1866 then 16192 else 0))) else (if m < 1871 then (if m < 1869 then 38815 else (if m = 1869 then 2593 else 284)) else (if m < 1873 then (if m = 1871 then 0 else 1303) else (if m = 1873 then 0 else 40607))))) else (if m < 1887 then (if m < 1881 then (if m < 1878 then (if m < 1876 then 15438 else (if m = 1876 then 4393 else 0)) else (if m < 1879 then 15427 else (if m = 1879 then 0 else 293))) else (if m < 1884 then (if m < 1882 then 1816 else (if m = 1882 then 40864 else 5201)) else (if m < 1885 then 11079 else (if m = 1885 then 7205 else 4135)))) else (if m < 1893 then (if m < 1890 then (if m < 1888 then 2071 else (if m = 1888 then 5674 else 0)) else (if m < 1891 then 1812 else (if m = 1891 then 2344 else 4379))) else (if m < 1896 then (if m < 1894 then 28789 else (if m = 1894 then 41121 else 18509)) else (if m < 1898 then (if m = 1896 then 8242 else 12608) else (if m = 1898 then 3376 else 11823)))))))

private def wit19 (m : ℕ) : ℕ :=
  (if m < 1948 then (if m < 1924 then (if m < 1912 then (if m < 1906 then (if m < 1903 then (if m < 1901 then 2594 else (if m = 1901 then 0 else 2665)) else (if m < 1904 then 9516 else (if m = 1904 then 1313 else 7462))) else (if m < 1909 then (if m < 1907 then 41378 else (if m = 1907 then 0 else 3132)) else (if m < 1910 then 2081 else (if m = 1910 then 8751 else 1559)))) else (if m < 1918 then (if m < 1915 then (if m < 1913 then 20309 else (if m = 1913 then 0 else 4890)) else (if m < 1916 then 10857 else (if m = 1916 then 43178 else 3354))) else (if m < 1921 then (if m < 1919 then 2362 else (if m = 1919 then 3370 else 1297)) else (if m < 1922 then 1069 else (if m = 1922 then 24172 else 29305))))) else (if m < 1936 then (if m < 1930 then (if m < 1927 then (if m < 1925 then 289 else (if m = 1925 then 545 else 1579)) else (if m < 1928 then 1047 else (if m = 1928 then 20819 else 29813))) else (if m < 1933 then (if m < 1931 then 6711 else (if m = 1931 then 0 else 279)) else (if m < 1934 then 0 else (if m = 1934 then 41635 else 535)))) else (if m < 1942 then (if m < 1939 then (if m < 1937 then 5160 else (if m = 1937 then 6725 else 1051)) else (if m < 1940 then 14907 else (if m = 1940 then 9513 else 22922))) else (if m < 1945 then (if m < 1943 then 41892 else (if m = 1943 then 4903 else 6178)) else (if m < 1946 then 19533 else (if m = 1946 then 1075 else 3877)))))) else (if m < 1972 then (if m < 1960 then (if m < 1954 then (if m < 1951 then (if m < 1949 then 37297 else (if m = 1949 then 0 else 2065)) else (if m < 1952 then 0 else (if m = 1952 then 7716 else 572))) else (if m < 1957 then (if m < 1955 then 42149 else (if m = 1955 then 1320 else 17998)) else (if m < 1958 then 7227 else (if m = 1958 then 4141 else 29309)))) else (if m < 1966 then (if m < 1963 then (if m < 1961 then 3610 else (if m = 1961 then 1304 else 4392)) else (if m < 1964 then 7472 else (if m = 1964 then 39845 else 4426))) else (if m < 1969 then (if m < 1967 then 42406 else (if m = 1967 then 23905 else 4636)) else (if m < 1970 then 4665 else (if m = 1970 then 11309 else 808))))) else (if m < 1984 then (if m < 1978 then (if m < 1975 then (if m < 1973 then 1570 else (if m = 1973 then 0 else 4641)) else (if m < 1976 then 4121 else (if m = 1976 then 2072 else 23946))) else (if m < 1981 then (if m < 1979 then 2589 else (if m = 1979 then 0 else 1058)) else (if m < 1982 then 8269 else (if m = 1982 then 42663 else 27520)))) else (if m < 1990 then (if m < 1987 then (if m < 1985 then 6943 else (if m = 1985 then 18003 else 16963)) else (if m < 1988 then 0 else (if m = 1988 then 4662 else 7719))) else (if m < 1993 then (if m < 1991 then 10546 else (if m = 1991 then 19834 else 4911)) else (if m < 1995 then (if m = 1993 then 0 else 42920) else (if m = 1995 then 3365 else 41379)))))))

private def wit (m : ℕ) : ℕ :=
  match m / 100 with
  | 0 => wit00 m
  | 1 => wit01 m
  | 2 => wit02 m
  | 3 => wit03 m
  | 4 => wit04 m
  | 5 => wit05 m
  | 6 => wit06 m
  | 7 => wit07 m
  | 8 => wit08 m
  | 9 => wit09 m
  | 10 => wit10 m
  | 11 => wit11 m
  | 12 => wit12 m
  | 13 => wit13 m
  | 14 => wit14 m
  | 15 => wit15 m
  | 16 => wit16 m
  | 17 => wit17 m
  | 18 => wit18 m
  | 19 => wit19 m
  | _ => 0

private def checkM (m : ℕ) : Bool :=
  isPrimeB m || m == 1 || m == 4 || m == 9 || m == 25 ||
    (let w := wit m
     let i := w / 256
     let j := w % 256
     decide (1 ≤ i ∧ i < j ∧ j ≤ 301 ∧ pVal j ≤ m ∧
       (2 * sVal i * sVal i) % m = (2 * sVal j * sVal j) % m))

private lemma checkM_ok_00 : allRange checkM 7 1 100 = true := by decide
private lemma checkM_ok_01 : allRange checkM 7 100 200 = true := by decide
private lemma checkM_ok_02 : allRange checkM 7 200 300 = true := by decide
private lemma checkM_ok_03 : allRange checkM 7 300 400 = true := by decide
private lemma checkM_ok_04 : allRange checkM 7 400 500 = true := by decide
private lemma checkM_ok_05 : allRange checkM 7 500 600 = true := by decide
private lemma checkM_ok_06 : allRange checkM 7 600 700 = true := by decide
private lemma checkM_ok_07 : allRange checkM 7 700 800 = true := by decide
private lemma checkM_ok_08 : allRange checkM 7 800 900 = true := by decide
private lemma checkM_ok_09 : allRange checkM 7 900 1000 = true := by decide
private lemma checkM_ok_10 : allRange checkM 7 1000 1100 = true := by decide
private lemma checkM_ok_11 : allRange checkM 7 1100 1200 = true := by decide
private lemma checkM_ok_12 : allRange checkM 7 1200 1300 = true := by decide
private lemma checkM_ok_13 : allRange checkM 7 1300 1400 = true := by decide
private lemma checkM_ok_14 : allRange checkM 7 1400 1500 = true := by decide
private lemma checkM_ok_15 : allRange checkM 7 1500 1600 = true := by decide
private lemma checkM_ok_16 : allRange checkM 7 1600 1700 = true := by decide
private lemma checkM_ok_17 : allRange checkM 7 1700 1800 = true := by decide
private lemma checkM_ok_18 : allRange checkM 7 1800 1900 = true := by decide
private lemma checkM_ok_19 : allRange checkM 7 1900 1997 = true := by decide

private lemma checkM_all {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 1997) : checkM m = true := by
  by_cases hc00 : m < 100
  · exact allRange_sound 7 1 100 (by norm_num) checkM_ok_00 m (by omega) hc00
  by_cases hc01 : m < 200
  · exact allRange_sound 7 100 200 (by norm_num) checkM_ok_01 m (by omega) hc01
  by_cases hc02 : m < 300
  · exact allRange_sound 7 200 300 (by norm_num) checkM_ok_02 m (by omega) hc02
  by_cases hc03 : m < 400
  · exact allRange_sound 7 300 400 (by norm_num) checkM_ok_03 m (by omega) hc03
  by_cases hc04 : m < 500
  · exact allRange_sound 7 400 500 (by norm_num) checkM_ok_04 m (by omega) hc04
  by_cases hc05 : m < 600
  · exact allRange_sound 7 500 600 (by norm_num) checkM_ok_05 m (by omega) hc05
  by_cases hc06 : m < 700
  · exact allRange_sound 7 600 700 (by norm_num) checkM_ok_06 m (by omega) hc06
  by_cases hc07 : m < 800
  · exact allRange_sound 7 700 800 (by norm_num) checkM_ok_07 m (by omega) hc07
  by_cases hc08 : m < 900
  · exact allRange_sound 7 800 900 (by norm_num) checkM_ok_08 m (by omega) hc08
  by_cases hc09 : m < 1000
  · exact allRange_sound 7 900 1000 (by norm_num) checkM_ok_09 m (by omega) hc09
  by_cases hc10 : m < 1100
  · exact allRange_sound 7 1000 1100 (by norm_num) checkM_ok_10 m (by omega) hc10
  by_cases hc11 : m < 1200
  · exact allRange_sound 7 1100 1200 (by norm_num) checkM_ok_11 m (by omega) hc11
  by_cases hc12 : m < 1300
  · exact allRange_sound 7 1200 1300 (by norm_num) checkM_ok_12 m (by omega) hc12
  by_cases hc13 : m < 1400
  · exact allRange_sound 7 1300 1400 (by norm_num) checkM_ok_13 m (by omega) hc13
  by_cases hc14 : m < 1500
  · exact allRange_sound 7 1400 1500 (by norm_num) checkM_ok_14 m (by omega) hc14
  by_cases hc15 : m < 1600
  · exact allRange_sound 7 1500 1600 (by norm_num) checkM_ok_15 m (by omega) hc15
  by_cases hc16 : m < 1700
  · exact allRange_sound 7 1600 1700 (by norm_num) checkM_ok_16 m (by omega) hc16
  by_cases hc17 : m < 1800
  · exact allRange_sound 7 1700 1800 (by norm_num) checkM_ok_17 m (by omega) hc17
  by_cases hc18 : m < 1900
  · exact allRange_sound 7 1800 1900 (by norm_num) checkM_ok_18 m (by omega) hc18
  exact allRange_sound 7 1900 1997 (by norm_num) checkM_ok_19 m (by omega) h2

private lemma collide_of_mod_eq {n m i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n)
    (hn : n ≤ 301) (hmod : (2 * sVal i * sVal i) % m = (2 * sVal j * sVal j) % m) :
    ¬ Separates n m := by
  intro sep
  apply sep i j hi hij hjn
  rw [s_eq_sVal i hi (by omega), s_eq_sVal j (by omega) (by omega)]
  have hnat : 2 * sVal i * sVal i ≡ 2 * sVal j * sVal j [MOD m] := hmod
  have hint : ((2 * sVal i * sVal i : ℕ) : ℤ) ≡ ((2 * sVal j * sVal j : ℕ) : ℤ) [ZMOD (m : ℤ)] :=
    Int.natCast_modEq_iff.mpr hnat
  simpa [sq, mul_assoc] using hint

private lemma not_sep_special {n m : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 301)
    (hex : ¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9)) (hlt : m < p (n + 1))
    (hm : m = 1 ∨ m = 4 ∨ m = 9 ∨ m = 25) : ¬ Separates n m := by
  have hp_lt : p (n + 1) = pVal (n + 1) := p_eq_pVal (n + 1) (by omega) (by omega)
  rw [hp_lt] at hlt
  rcases hm with rfl | rfl | rfl | rfl
  · have hge2 : 2 ≤ n := by omega
    exact collide_of_mod_eq (i := 1) (j := 2) (by decide) (by decide) hge2 hn2 (by decide)
  · have hge3 : 3 ≤ n := by
      by_contra h
      have hne1 : n ≠ 1 := fun hx => hex (Or.inl hx)
      have hne2 : n ≠ 2 := fun hx => hex (Or.inr (Or.inl hx))
      omega
    exact collide_of_mod_eq (i := 1) (j := 3) (by decide) (by decide) hge3 hn2 (by decide)
  · have hge5 : 5 ≤ n := by
      have hge4 : 4 ≤ n := by
        by_contra h
        have : pVal (n + 1) ≤ pVal 4 := by
          have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl | rfl <;> decide
        have : pVal 4 = 7 := by decide
        omega
      have hne4 : n ≠ 4 := fun hx => hex (Or.inr (Or.inr (Or.inl hx)))
      omega
    exact collide_of_mod_eq (i := 2) (j := 5) (by decide) (by decide) hge5 hn2 (by decide)
  · have hge10 : 10 ≤ n := by
      have hge9 : 9 ≤ n := by
        by_contra h
        have : pVal (n + 1) ≤ pVal 9 := by
          have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have : pVal 9 = 23 := by decide
        omega
      have hne9 : n ≠ 9 := fun hx => hex (Or.inr (Or.inr (Or.inr hx)))
      omega
    exact collide_of_mod_eq (i := 7) (j := 10) (by decide) (by decide) hge10 hn2 (by decide)

end OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a181901_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 hex hnp
  by_contra hlt
  push Not at hlt
  have hmem : 0 < OMA.S_oeis_a181901.a n ∧ OMA.S_oeis_a181901.Separates n (OMA.S_oeis_a181901.a n) :=
    csInf_mem (OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.set_nonempty hn1 hn2)
  set m := OMA.S_oeis_a181901.a n
  have hsep : OMA.S_oeis_a181901.Separates n m := hmem.2
  have hm1 : 1 ≤ m := hmem.1
  have hp302 : OMA.S_oeis_a181901.p 302 = 1997 := by
    rw [OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.p_eq_pVal 302 (by omega) (by omega)]
    decide
  have hple : OMA.S_oeis_a181901.p (n + 1) ≤ OMA.S_oeis_a181901.p 302 :=
    (Nat.nth_le_nth OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.prime_inf).mpr (by omega)
  have hm1997 : m < 1997 := by omega
  have hchk := OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.checkM_all hm1 hm1997
  unfold OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.checkM at hchk
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ((((hpr | hm_1) | hm_4) | hm_9) | hm_25) | ⟨hi, hij, hj301, hpj, hmod⟩
  · exact hnp (OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.prime_of_isPrimeB (by omega) hpr)
  · exact OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.not_sep_special hn1 hn2 hex hlt (Or.inl hm_1) hsep
  · exact OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.not_sep_special hn1 hn2 hex hlt (Or.inr (Or.inl hm_4)) hsep
  · exact OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.not_sep_special hn1 hn2 hex hlt (Or.inr (Or.inr (Or.inl hm_9))) hsep
  · exact OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.not_sep_special hn1 hn2 hex hlt (Or.inr (Or.inr (Or.inr hm_25))) hsep
  · have hjp : OMA.S_oeis_a181901.p (OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.wit m % 256) < OMA.S_oeis_a181901.p (n + 1) := by
      rw [OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.p_eq_pVal _ (by omega) (by omega)]
      exact lt_of_le_of_lt hpj hlt
    have hjn : OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.wit m % 256 ≤ n := by
      have := (Nat.nth_lt_nth OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.prime_inf).mp (by simpa [OMA.S_oeis_a181901.p] using hjp)
      omega
    exact OMA.P_oeis_a181901_R1_H2_R1_H2_R1_H1.collide_of_mod_eq hi hij hjn hn2 hmod hsep
