import OMAReductions.R_oeis_a269304_R3_H1_R1_H2_R1

-- Credit: @vavo

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open OMA.S_oeis_a269304

private def reach (x y : ℕ) : Prop := ∃ i : ℕ, step^[i] x = y

private lemma advance {x y z : ℕ} (e : step x = y) (h : reach y z) : reach x z := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, e, hi]⟩

private lemma stopAt (x : ℕ) : reach x x := ⟨0, rfl⟩

private lemma meet {x y z : ℕ} (a : reach x z) (b : reach y z) :
    ∃ i j : ℕ, step^[i] x = step^[j] y := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨i,j,hi.trans hj.symm⟩


private lemma pf1 : (1 : ℕ).primeFactors.sup id = 0 := by simp

private lemma factor (p q a b : ℕ) (hp : p.Prime) (hq : q ≠ 0)
    (ha : q.primeFactors.sup id = a) (hb : max p a = b) :
    (p*q).primeFactors.sup id = b := by
  rw [Nat.primeFactors_mul hp.ne_zero hq, Finset.sup_union, hp.primeFactors,
    Finset.sup_singleton, ha]
  exact hb

private lemma pf2 : (Nat.primeFactors 2).sup id = 2 := factor 2 1 0 2 (by norm_num) (by decide) pf1 (by decide)
private lemma pf4 : (Nat.primeFactors 4).sup id = 2 := factor 2 2 2 2 (by norm_num) (by decide) pf2 (by decide)
private lemma pf8 : (Nat.primeFactors 8).sup id = 2 := factor 2 4 2 2 (by norm_num) (by decide) pf4 (by decide)
private lemma e8 : step 8 = 13 := by unfold step; rw [pf8]; decide
private lemma pf3 : (Nat.primeFactors 3).sup id = 3 := factor 3 1 0 3 (by norm_num) (by decide) pf1 (by decide)
private lemma pf9 : (Nat.primeFactors 9).sup id = 3 := factor 3 3 3 3 (by norm_num) (by decide) pf3 (by decide)
private lemma e9 : step 9 = 13 := by unfold step; rw [pf9]; decide
private lemma pf16 : (Nat.primeFactors 16).sup id = 2 := factor 2 8 2 2 (by norm_num) (by decide) pf8 (by decide)
private lemma e16 : step 16 = 25 := by unfold step; rw [pf16]; decide
private lemma pf17 : (Nat.primeFactors 17).sup id = 17 := factor 17 1 0 17 (by norm_num) (by decide) pf1 (by decide)
private lemma e17 : step 17 = 19 := by unfold step; rw [pf17]; decide
private lemma pf19 : (Nat.primeFactors 19).sup id = 19 := factor 19 1 0 19 (by norm_num) (by decide) pf1 (by decide)
private lemma e19 : step 19 = 21 := by unfold step; rw [pf19]; decide
private lemma pf21 : (Nat.primeFactors 21).sup id = 7 := factor 7 3 3 7 (by norm_num) (by decide) pf3 (by decide)
private lemma e21 : step 21 = 25 := by unfold step; rw [pf21]; decide
private lemma pf24 : (Nat.primeFactors 24).sup id = 3 := factor 3 8 2 3 (by norm_num) (by decide) pf8 (by decide)
private lemma e24 : step 24 = 33 := by unfold step; rw [pf24]; decide
private lemma pf5 : (Nat.primeFactors 5).sup id = 5 := factor 5 1 0 5 (by norm_num) (by decide) pf1 (by decide)
private lemma pf25 : (Nat.primeFactors 25).sup id = 5 := factor 5 5 5 5 (by norm_num) (by decide) pf5 (by decide)
private lemma e25 : step 25 = 31 := by unfold step; rw [pf25]; decide
private lemma pf31 : (Nat.primeFactors 31).sup id = 31 := factor 31 1 0 31 (by norm_num) (by decide) pf1 (by decide)
private lemma e31 : step 31 = 33 := by unfold step; rw [pf31]; decide
private lemma pf32 : (Nat.primeFactors 32).sup id = 2 := factor 2 16 2 2 (by norm_num) (by decide) pf16 (by decide)
private lemma e32 : step 32 = 49 := by unfold step; rw [pf32]; decide
private lemma pf33 : (Nat.primeFactors 33).sup id = 11 := factor 11 3 3 11 (by norm_num) (by decide) pf3 (by decide)
private lemma e33 : step 33 = 37 := by unfold step; rw [pf33]; decide
private lemma pf37 : (Nat.primeFactors 37).sup id = 37 := factor 37 1 0 37 (by norm_num) (by decide) pf1 (by decide)
private lemma e37 : step 37 = 39 := by unfold step; rw [pf37]; decide
private lemma pf39 : (Nat.primeFactors 39).sup id = 13 := factor 13 3 3 13 (by norm_num) (by decide) pf3 (by decide)
private lemma e39 : step 39 = 43 := by unfold step; rw [pf39]; decide
private lemma pf40 : (Nat.primeFactors 40).sup id = 5 := factor 5 8 2 5 (by norm_num) (by decide) pf8 (by decide)
private lemma e40 : step 40 = 49 := by unfold step; rw [pf40]; decide
private lemma pf41 : (Nat.primeFactors 41).sup id = 41 := factor 41 1 0 41 (by norm_num) (by decide) pf1 (by decide)
private lemma e41 : step 41 = 43 := by unfold step; rw [pf41]; decide
private lemma pf43 : (Nat.primeFactors 43).sup id = 43 := factor 43 1 0 43 (by norm_num) (by decide) pf1 (by decide)
private lemma e43 : step 43 = 45 := by unfold step; rw [pf43]; decide
private lemma pf45 : (Nat.primeFactors 45).sup id = 5 := factor 5 9 3 5 (by norm_num) (by decide) pf9 (by decide)
private lemma e45 : step 45 = 55 := by unfold step; rw [pf45]; decide
private lemma pf48 : (Nat.primeFactors 48).sup id = 3 := factor 3 16 2 3 (by norm_num) (by decide) pf16 (by decide)
private lemma e48 : step 48 = 65 := by unfold step; rw [pf48]; decide
private lemma pf7 : (Nat.primeFactors 7).sup id = 7 := factor 7 1 0 7 (by norm_num) (by decide) pf1 (by decide)
private lemma pf49 : (Nat.primeFactors 49).sup id = 7 := factor 7 7 7 7 (by norm_num) (by decide) pf7 (by decide)
private lemma e49 : step 49 = 57 := by unfold step; rw [pf49]; decide
private lemma pf55 : (Nat.primeFactors 55).sup id = 11 := factor 11 5 5 11 (by norm_num) (by decide) pf5 (by decide)
private lemma e55 : step 55 = 61 := by unfold step; rw [pf55]; decide
private lemma pf56 : (Nat.primeFactors 56).sup id = 7 := factor 7 8 2 7 (by norm_num) (by decide) pf8 (by decide)
private lemma e56 : step 56 = 65 := by unfold step; rw [pf56]; decide
private lemma pf57 : (Nat.primeFactors 57).sup id = 19 := factor 19 3 3 19 (by norm_num) (by decide) pf3 (by decide)
private lemma e57 : step 57 = 61 := by unfold step; rw [pf57]; decide
private lemma pf61 : (Nat.primeFactors 61).sup id = 61 := factor 61 1 0 61 (by norm_num) (by decide) pf1 (by decide)
private lemma e61 : step 61 = 63 := by unfold step; rw [pf61]; decide
private lemma pf63 : (Nat.primeFactors 63).sup id = 7 := factor 7 9 3 7 (by norm_num) (by decide) pf9 (by decide)
private lemma e63 : step 63 = 73 := by unfold step; rw [pf63]; decide
private lemma pf64 : (Nat.primeFactors 64).sup id = 2 := factor 2 32 2 2 (by norm_num) (by decide) pf32 (by decide)
private lemma e64 : step 64 = 97 := by unfold step; rw [pf64]; decide
private lemma pf65 : (Nat.primeFactors 65).sup id = 13 := factor 13 5 5 13 (by norm_num) (by decide) pf5 (by decide)
private lemma e65 : step 65 = 71 := by unfold step; rw [pf65]; decide
private lemma pf71 : (Nat.primeFactors 71).sup id = 71 := factor 71 1 0 71 (by norm_num) (by decide) pf1 (by decide)
private lemma e71 : step 71 = 73 := by unfold step; rw [pf71]; decide
private lemma pf72 : (Nat.primeFactors 72).sup id = 3 := factor 3 24 3 3 (by norm_num) (by decide) pf24 (by decide)
private lemma e72 : step 72 = 97 := by unfold step; rw [pf72]; decide
private lemma pf73 : (Nat.primeFactors 73).sup id = 73 := factor 73 1 0 73 (by norm_num) (by decide) pf1 (by decide)
private lemma e73 : step 73 = 75 := by unfold step; rw [pf73]; decide
private lemma pf15 : (Nat.primeFactors 15).sup id = 5 := factor 5 3 3 5 (by norm_num) (by decide) pf3 (by decide)
private lemma pf75 : (Nat.primeFactors 75).sup id = 5 := factor 5 15 5 5 (by norm_num) (by decide) pf15 (by decide)
private lemma e75 : step 75 = 91 := by unfold step; rw [pf75]; decide
private lemma pf80 : (Nat.primeFactors 80).sup id = 5 := factor 5 16 2 5 (by norm_num) (by decide) pf16 (by decide)
private lemma e80 : step 80 = 97 := by unfold step; rw [pf80]; decide
private lemma pf27 : (Nat.primeFactors 27).sup id = 3 := factor 3 9 3 3 (by norm_num) (by decide) pf9 (by decide)
private lemma pf81 : (Nat.primeFactors 81).sup id = 3 := factor 3 27 3 3 (by norm_num) (by decide) pf27 (by decide)
private lemma e81 : step 81 = 109 := by unfold step; rw [pf81]; decide
private lemma pf88 : (Nat.primeFactors 88).sup id = 11 := factor 11 8 2 11 (by norm_num) (by decide) pf8 (by decide)
private lemma e88 : step 88 = 97 := by unfold step; rw [pf88]; decide
private lemma pf89 : (Nat.primeFactors 89).sup id = 89 := factor 89 1 0 89 (by norm_num) (by decide) pf1 (by decide)
private lemma e89 : step 89 = 91 := by unfold step; rw [pf89]; decide
private lemma pf91 : (Nat.primeFactors 91).sup id = 13 := factor 13 7 7 13 (by norm_num) (by decide) pf7 (by decide)
private lemma e91 : step 91 = 99 := by unfold step; rw [pf91]; decide
private lemma pf96 : (Nat.primeFactors 96).sup id = 3 := factor 3 32 2 3 (by norm_num) (by decide) pf32 (by decide)
private lemma e96 : step 96 = 129 := by unfold step; rw [pf96]; decide
private lemma pf97 : (Nat.primeFactors 97).sup id = 97 := factor 97 1 0 97 (by norm_num) (by decide) pf1 (by decide)
private lemma e97 : step 97 = 99 := by unfold step; rw [pf97]; decide
private lemma pf99 : (Nat.primeFactors 99).sup id = 11 := factor 11 9 3 11 (by norm_num) (by decide) pf9 (by decide)
private lemma e99 : step 99 = 109 := by unfold step; rw [pf99]; decide
private lemma pf104 : (Nat.primeFactors 104).sup id = 13 := factor 13 8 2 13 (by norm_num) (by decide) pf8 (by decide)
private lemma e104 : step 104 = 113 := by unfold step; rw [pf104]; decide
private lemma pf105 : (Nat.primeFactors 105).sup id = 7 := factor 7 15 5 7 (by norm_num) (by decide) pf15 (by decide)
private lemma e105 : step 105 = 121 := by unfold step; rw [pf105]; decide
private lemma pf109 : (Nat.primeFactors 109).sup id = 109 := factor 109 1 0 109 (by norm_num) (by decide) pf1 (by decide)
private lemma e109 : step 109 = 111 := by unfold step; rw [pf109]; decide
private lemma pf111 : (Nat.primeFactors 111).sup id = 37 := factor 37 3 3 37 (by norm_num) (by decide) pf3 (by decide)
private lemma e111 : step 111 = 115 := by unfold step; rw [pf111]; decide
private lemma pf112 : (Nat.primeFactors 112).sup id = 7 := factor 7 16 2 7 (by norm_num) (by decide) pf16 (by decide)
private lemma e112 : step 112 = 129 := by unfold step; rw [pf112]; decide
private lemma pf113 : (Nat.primeFactors 113).sup id = 113 := factor 113 1 0 113 (by norm_num) (by decide) pf1 (by decide)
private lemma e113 : step 113 = 115 := by unfold step; rw [pf113]; decide
private lemma pf115 : (Nat.primeFactors 115).sup id = 23 := factor 23 5 5 23 (by norm_num) (by decide) pf5 (by decide)
private lemma e115 : step 115 = 121 := by unfold step; rw [pf115]; decide
private lemma pf120 : (Nat.primeFactors 120).sup id = 5 := factor 5 24 3 5 (by norm_num) (by decide) pf24 (by decide)
private lemma e120 : step 120 = 145 := by unfold step; rw [pf120]; decide
private lemma pf11 : (Nat.primeFactors 11).sup id = 11 := factor 11 1 0 11 (by norm_num) (by decide) pf1 (by decide)
private lemma pf121 : (Nat.primeFactors 121).sup id = 11 := factor 11 11 11 11 (by norm_num) (by decide) pf11 (by decide)
private lemma e121 : step 121 = 133 := by unfold step; rw [pf121]; decide
private lemma pf128 : (Nat.primeFactors 128).sup id = 2 := factor 2 64 2 2 (by norm_num) (by decide) pf64 (by decide)
private lemma e128 : step 128 = 193 := by unfold step; rw [pf128]; decide
private lemma pf129 : (Nat.primeFactors 129).sup id = 43 := factor 43 3 3 43 (by norm_num) (by decide) pf3 (by decide)
private lemma e129 : step 129 = 133 := by unfold step; rw [pf129]; decide
private lemma pf133 : (Nat.primeFactors 133).sup id = 19 := factor 19 7 7 19 (by norm_num) (by decide) pf7 (by decide)
private lemma e133 : step 133 = 141 := by unfold step; rw [pf133]; decide
private lemma pf136 : (Nat.primeFactors 136).sup id = 17 := factor 17 8 2 17 (by norm_num) (by decide) pf8 (by decide)
private lemma e136 : step 136 = 145 := by unfold step; rw [pf136]; decide
private lemma pf137 : (Nat.primeFactors 137).sup id = 137 := factor 137 1 0 137 (by norm_num) (by decide) pf1 (by decide)
private lemma e137 : step 137 = 139 := by unfold step; rw [pf137]; decide
private lemma pf139 : (Nat.primeFactors 139).sup id = 139 := factor 139 1 0 139 (by norm_num) (by decide) pf1 (by decide)
private lemma e139 : step 139 = 141 := by unfold step; rw [pf139]; decide
private lemma pf141 : (Nat.primeFactors 141).sup id = 47 := factor 47 3 3 47 (by norm_num) (by decide) pf3 (by decide)
private lemma e141 : step 141 = 145 := by unfold step; rw [pf141]; decide
private lemma pf144 : (Nat.primeFactors 144).sup id = 3 := factor 3 48 3 3 (by norm_num) (by decide) pf48 (by decide)
private lemma e144 : step 144 = 193 := by unfold step; rw [pf144]; decide
private lemma pf145 : (Nat.primeFactors 145).sup id = 29 := factor 29 5 5 29 (by norm_num) (by decide) pf5 (by decide)
private lemma e145 : step 145 = 151 := by unfold step; rw [pf145]; decide
private lemma pf151 : (Nat.primeFactors 151).sup id = 151 := factor 151 1 0 151 (by norm_num) (by decide) pf1 (by decide)
private lemma e151 : step 151 = 153 := by unfold step; rw [pf151]; decide
private lemma pf152 : (Nat.primeFactors 152).sup id = 19 := factor 19 8 2 19 (by norm_num) (by decide) pf8 (by decide)
private lemma e152 : step 152 = 161 := by unfold step; rw [pf152]; decide
private lemma pf153 : (Nat.primeFactors 153).sup id = 17 := factor 17 9 3 17 (by norm_num) (by decide) pf9 (by decide)
private lemma e153 : step 153 = 163 := by unfold step; rw [pf153]; decide
private lemma pf160 : (Nat.primeFactors 160).sup id = 5 := factor 5 32 2 5 (by norm_num) (by decide) pf32 (by decide)
private lemma e160 : step 160 = 193 := by unfold step; rw [pf160]; decide
private lemma pf161 : (Nat.primeFactors 161).sup id = 23 := factor 23 7 7 23 (by norm_num) (by decide) pf7 (by decide)
private lemma e161 : step 161 = 169 := by unfold step; rw [pf161]; decide
private lemma pf163 : (Nat.primeFactors 163).sup id = 163 := factor 163 1 0 163 (by norm_num) (by decide) pf1 (by decide)
private lemma e163 : step 163 = 165 := by unfold step; rw [pf163]; decide
private lemma pf165 : (Nat.primeFactors 165).sup id = 11 := factor 11 15 5 11 (by norm_num) (by decide) pf15 (by decide)
private lemma e165 : step 165 = 181 := by unfold step; rw [pf165]; decide
private lemma pf168 : (Nat.primeFactors 168).sup id = 7 := factor 7 24 3 7 (by norm_num) (by decide) pf24 (by decide)
private lemma e168 : step 168 = 193 := by unfold step; rw [pf168]; decide
private lemma pf13 : (Nat.primeFactors 13).sup id = 13 := factor 13 1 0 13 (by norm_num) (by decide) pf1 (by decide)
private lemma pf169 : (Nat.primeFactors 169).sup id = 13 := factor 13 13 13 13 (by norm_num) (by decide) pf13 (by decide)
private lemma e169 : step 169 = 183 := by unfold step; rw [pf169]; decide
private lemma pf176 : (Nat.primeFactors 176).sup id = 11 := factor 11 16 2 11 (by norm_num) (by decide) pf16 (by decide)
private lemma e176 : step 176 = 193 := by unfold step; rw [pf176]; decide
private lemma pf177 : (Nat.primeFactors 177).sup id = 59 := factor 59 3 3 59 (by norm_num) (by decide) pf3 (by decide)
private lemma e177 : step 177 = 181 := by unfold step; rw [pf177]; decide
private lemma pf181 : (Nat.primeFactors 181).sup id = 181 := factor 181 1 0 181 (by norm_num) (by decide) pf1 (by decide)
private lemma e181 : step 181 = 183 := by unfold step; rw [pf181]; decide
private lemma pf183 : (Nat.primeFactors 183).sup id = 61 := factor 61 3 3 61 (by norm_num) (by decide) pf3 (by decide)
private lemma e183 : step 183 = 187 := by unfold step; rw [pf183]; decide
private lemma pf184 : (Nat.primeFactors 184).sup id = 23 := factor 23 8 2 23 (by norm_num) (by decide) pf8 (by decide)
private lemma e184 : step 184 = 193 := by unfold step; rw [pf184]; decide
private lemma pf185 : (Nat.primeFactors 185).sup id = 37 := factor 37 5 5 37 (by norm_num) (by decide) pf5 (by decide)
private lemma e185 : step 185 = 191 := by unfold step; rw [pf185]; decide
private lemma pf187 : (Nat.primeFactors 187).sup id = 17 := factor 17 11 11 17 (by norm_num) (by decide) pf11 (by decide)
private lemma e187 : step 187 = 199 := by unfold step; rw [pf187]; decide
private lemma pf191 : (Nat.primeFactors 191).sup id = 191 := factor 191 1 0 191 (by norm_num) (by decide) pf1 (by decide)
private lemma e191 : step 191 = 193 := by unfold step; rw [pf191]; decide
private lemma pf192 : (Nat.primeFactors 192).sup id = 3 := factor 3 64 2 3 (by norm_num) (by decide) pf64 (by decide)
private lemma e192 : step 192 = 257 := by unfold step; rw [pf192]; decide
private lemma pf193 : (Nat.primeFactors 193).sup id = 193 := factor 193 1 0 193 (by norm_num) (by decide) pf1 (by decide)
private lemma e193 : step 193 = 195 := by unfold step; rw [pf193]; decide
private lemma pf195 : (Nat.primeFactors 195).sup id = 13 := factor 13 15 5 13 (by norm_num) (by decide) pf15 (by decide)
private lemma e195 : step 195 = 211 := by unfold step; rw [pf195]; decide
private lemma pf199 : (Nat.primeFactors 199).sup id = 199 := factor 199 1 0 199 (by norm_num) (by decide) pf1 (by decide)
private lemma e199 : step 199 = 201 := by unfold step; rw [pf199]; decide
private lemma pf200 : (Nat.primeFactors 200).sup id = 5 := factor 5 40 5 5 (by norm_num) (by decide) pf40 (by decide)
private lemma e200 : step 200 = 241 := by unfold step; rw [pf200]; decide
private lemma pf201 : (Nat.primeFactors 201).sup id = 67 := factor 67 3 3 67 (by norm_num) (by decide) pf3 (by decide)
private lemma e201 : step 201 = 205 := by unfold step; rw [pf201]; decide
private lemma pf205 : (Nat.primeFactors 205).sup id = 41 := factor 41 5 5 41 (by norm_num) (by decide) pf5 (by decide)
private lemma e205 : step 205 = 211 := by unfold step; rw [pf205]; decide
private lemma pf208 : (Nat.primeFactors 208).sup id = 13 := factor 13 16 2 13 (by norm_num) (by decide) pf16 (by decide)
private lemma e208 : step 208 = 225 := by unfold step; rw [pf208]; decide
private lemma pf209 : (Nat.primeFactors 209).sup id = 19 := factor 19 11 11 19 (by norm_num) (by decide) pf11 (by decide)
private lemma e209 : step 209 = 221 := by unfold step; rw [pf209]; decide
private lemma pf211 : (Nat.primeFactors 211).sup id = 211 := factor 211 1 0 211 (by norm_num) (by decide) pf1 (by decide)
private lemma e211 : step 211 = 213 := by unfold step; rw [pf211]; decide
private lemma pf213 : (Nat.primeFactors 213).sup id = 71 := factor 71 3 3 71 (by norm_num) (by decide) pf3 (by decide)
private lemma e213 : step 213 = 217 := by unfold step; rw [pf213]; decide
private lemma pf216 : (Nat.primeFactors 216).sup id = 3 := factor 3 72 3 3 (by norm_num) (by decide) pf72 (by decide)
private lemma e216 : step 216 = 289 := by unfold step; rw [pf216]; decide
private lemma pf217 : (Nat.primeFactors 217).sup id = 31 := factor 31 7 7 31 (by norm_num) (by decide) pf7 (by decide)
private lemma e217 : step 217 = 225 := by unfold step; rw [pf217]; decide
private lemma pf221 : (Nat.primeFactors 221).sup id = 17 := factor 17 13 13 17 (by norm_num) (by decide) pf13 (by decide)
private lemma e221 : step 221 = 235 := by unfold step; rw [pf221]; decide
private lemma pf224 : (Nat.primeFactors 224).sup id = 7 := factor 7 32 2 7 (by norm_num) (by decide) pf32 (by decide)
private lemma e224 : step 224 = 257 := by unfold step; rw [pf224]; decide
private lemma pf225 : (Nat.primeFactors 225).sup id = 5 := factor 5 45 5 5 (by norm_num) (by decide) pf45 (by decide)
private lemma e225 : step 225 = 271 := by unfold step; rw [pf225]; decide
private lemma pf232 : (Nat.primeFactors 232).sup id = 29 := factor 29 8 2 29 (by norm_num) (by decide) pf8 (by decide)
private lemma e232 : step 232 = 241 := by unfold step; rw [pf232]; decide
private lemma pf233 : (Nat.primeFactors 233).sup id = 233 := factor 233 1 0 233 (by norm_num) (by decide) pf1 (by decide)
private lemma e233 : step 233 = 235 := by unfold step; rw [pf233]; decide
private lemma pf235 : (Nat.primeFactors 235).sup id = 47 := factor 47 5 5 47 (by norm_num) (by decide) pf5 (by decide)
private lemma e235 : step 235 = 241 := by unfold step; rw [pf235]; decide
private lemma pf240 : (Nat.primeFactors 240).sup id = 5 := factor 5 48 3 5 (by norm_num) (by decide) pf48 (by decide)
private lemma e240 : step 240 = 289 := by unfold step; rw [pf240]; decide
private lemma pf241 : (Nat.primeFactors 241).sup id = 241 := factor 241 1 0 241 (by norm_num) (by decide) pf1 (by decide)
private lemma e241 : step 241 = 243 := by unfold step; rw [pf241]; decide
private lemma pf243 : (Nat.primeFactors 243).sup id = 3 := factor 3 81 3 3 (by norm_num) (by decide) pf81 (by decide)
private lemma e243 : step 243 = 325 := by unfold step; rw [pf243]; decide
private lemma pf248 : (Nat.primeFactors 248).sup id = 31 := factor 31 8 2 31 (by norm_num) (by decide) pf8 (by decide)
private lemma e248 : step 248 = 257 := by unfold step; rw [pf248]; decide
private lemma pf249 : (Nat.primeFactors 249).sup id = 83 := factor 83 3 3 83 (by norm_num) (by decide) pf3 (by decide)
private lemma e249 : step 249 = 253 := by unfold step; rw [pf249]; decide
private lemma pf253 : (Nat.primeFactors 253).sup id = 23 := factor 23 11 11 23 (by norm_num) (by decide) pf11 (by decide)
private lemma e253 : step 253 = 265 := by unfold step; rw [pf253]; decide
private lemma pf256 : (Nat.primeFactors 256).sup id = 2 := factor 2 128 2 2 (by norm_num) (by decide) pf128 (by decide)
private lemma e256 : step 256 = 385 := by unfold step; rw [pf256]; decide
private lemma pf257 : (Nat.primeFactors 257).sup id = 257 := factor 257 1 0 257 (by norm_num) (by decide) pf1 (by decide)
private lemma e257 : step 257 = 259 := by unfold step; rw [pf257]; decide
private lemma pf259 : (Nat.primeFactors 259).sup id = 37 := factor 37 7 7 37 (by norm_num) (by decide) pf7 (by decide)
private lemma e259 : step 259 = 267 := by unfold step; rw [pf259]; decide
private lemma pf264 : (Nat.primeFactors 264).sup id = 11 := factor 11 24 3 11 (by norm_num) (by decide) pf24 (by decide)
private lemma e264 : step 264 = 289 := by unfold step; rw [pf264]; decide
private lemma pf265 : (Nat.primeFactors 265).sup id = 53 := factor 53 5 5 53 (by norm_num) (by decide) pf5 (by decide)
private lemma e265 : step 265 = 271 := by unfold step; rw [pf265]; decide
private lemma pf267 : (Nat.primeFactors 267).sup id = 89 := factor 89 3 3 89 (by norm_num) (by decide) pf3 (by decide)
private lemma e267 : step 267 = 271 := by unfold step; rw [pf267]; decide
private lemma pf271 : (Nat.primeFactors 271).sup id = 271 := factor 271 1 0 271 (by norm_num) (by decide) pf1 (by decide)
private lemma e271 : step 271 = 273 := by unfold step; rw [pf271]; decide
private lemma pf272 : (Nat.primeFactors 272).sup id = 17 := factor 17 16 2 17 (by norm_num) (by decide) pf16 (by decide)
private lemma e272 : step 272 = 289 := by unfold step; rw [pf272]; decide
private lemma pf273 : (Nat.primeFactors 273).sup id = 13 := factor 13 21 7 13 (by norm_num) (by decide) pf21 (by decide)
private lemma e273 : step 273 = 295 := by unfold step; rw [pf273]; decide
private lemma pf280 : (Nat.primeFactors 280).sup id = 7 := factor 7 40 5 7 (by norm_num) (by decide) pf40 (by decide)
private lemma e280 : step 280 = 321 := by unfold step; rw [pf280]; decide
private lemma pf281 : (Nat.primeFactors 281).sup id = 281 := factor 281 1 0 281 (by norm_num) (by decide) pf1 (by decide)
private lemma e281 : step 281 = 283 := by unfold step; rw [pf281]; decide
private lemma pf283 : (Nat.primeFactors 283).sup id = 283 := factor 283 1 0 283 (by norm_num) (by decide) pf1 (by decide)
private lemma e283 : step 283 = 285 := by unfold step; rw [pf283]; decide
private lemma pf285 : (Nat.primeFactors 285).sup id = 19 := factor 19 15 5 19 (by norm_num) (by decide) pf15 (by decide)
private lemma e285 : step 285 = 301 := by unfold step; rw [pf285]; decide
private lemma pf288 : (Nat.primeFactors 288).sup id = 3 := factor 3 96 3 3 (by norm_num) (by decide) pf96 (by decide)
private lemma e288 : step 288 = 385 := by unfold step; rw [pf288]; decide
private lemma pf289 : (Nat.primeFactors 289).sup id = 17 := factor 17 17 17 17 (by norm_num) (by decide) pf17 (by decide)
private lemma e289 : step 289 = 307 := by unfold step; rw [pf289]; decide
private lemma pf295 : (Nat.primeFactors 295).sup id = 59 := factor 59 5 5 59 (by norm_num) (by decide) pf5 (by decide)
private lemma e295 : step 295 = 301 := by unfold step; rw [pf295]; decide
private lemma pf296 : (Nat.primeFactors 296).sup id = 37 := factor 37 8 2 37 (by norm_num) (by decide) pf8 (by decide)
private lemma e296 : step 296 = 305 := by unfold step; rw [pf296]; decide
private lemma pf297 : (Nat.primeFactors 297).sup id = 11 := factor 11 27 3 11 (by norm_num) (by decide) pf27 (by decide)
private lemma e297 : step 297 = 325 := by unfold step; rw [pf297]; decide
private lemma pf301 : (Nat.primeFactors 301).sup id = 43 := factor 43 7 7 43 (by norm_num) (by decide) pf7 (by decide)
private lemma e301 : step 301 = 309 := by unfold step; rw [pf301]; decide
private lemma pf304 : (Nat.primeFactors 304).sup id = 19 := factor 19 16 2 19 (by norm_num) (by decide) pf16 (by decide)
private lemma e304 : step 304 = 321 := by unfold step; rw [pf304]; decide
private lemma pf305 : (Nat.primeFactors 305).sup id = 61 := factor 61 5 5 61 (by norm_num) (by decide) pf5 (by decide)
private lemma e305 : step 305 = 311 := by unfold step; rw [pf305]; decide
private lemma pf307 : (Nat.primeFactors 307).sup id = 307 := factor 307 1 0 307 (by norm_num) (by decide) pf1 (by decide)
private lemma e307 : step 307 = 309 := by unfold step; rw [pf307]; decide
private lemma pf309 : (Nat.primeFactors 309).sup id = 103 := factor 103 3 3 103 (by norm_num) (by decide) pf3 (by decide)
private lemma e309 : step 309 = 313 := by unfold step; rw [pf309]; decide
private lemma pf311 : (Nat.primeFactors 311).sup id = 311 := factor 311 1 0 311 (by norm_num) (by decide) pf1 (by decide)
private lemma e311 : step 311 = 313 := by unfold step; rw [pf311]; decide
private lemma pf313 : (Nat.primeFactors 313).sup id = 313 := factor 313 1 0 313 (by norm_num) (by decide) pf1 (by decide)
private lemma e313 : step 313 = 315 := by unfold step; rw [pf313]; decide
private lemma pf315 : (Nat.primeFactors 315).sup id = 7 := factor 7 45 5 7 (by norm_num) (by decide) pf45 (by decide)
private lemma e315 : step 315 = 361 := by unfold step; rw [pf315]; decide
private lemma pf321 : (Nat.primeFactors 321).sup id = 107 := factor 107 3 3 107 (by norm_num) (by decide) pf3 (by decide)
private lemma e321 : step 321 = 325 := by unfold step; rw [pf321]; decide
private lemma pf325 : (Nat.primeFactors 325).sup id = 13 := factor 13 25 5 13 (by norm_num) (by decide) pf25 (by decide)
private lemma e325 : step 325 = 351 := by unfold step; rw [pf325]; decide
private lemma pf351 : (Nat.primeFactors 351).sup id = 13 := factor 13 27 3 13 (by norm_num) (by decide) pf27 (by decide)
private lemma e351 : step 351 = 379 := by unfold step; rw [pf351]; decide
private lemma pf361 : (Nat.primeFactors 361).sup id = 19 := factor 19 19 19 19 (by norm_num) (by decide) pf19 (by decide)
private lemma e361 : step 361 = 381 := by unfold step; rw [pf361]; decide
private lemma pf379 : (Nat.primeFactors 379).sup id = 379 := factor 379 1 0 379 (by norm_num) (by decide) pf1 (by decide)
private lemma e379 : step 379 = 381 := by unfold step; rw [pf379]; decide
private lemma pf381 : (Nat.primeFactors 381).sup id = 127 := factor 127 3 3 127 (by norm_num) (by decide) pf3 (by decide)
private lemma e381 : step 381 = 385 := by unfold step; rw [pf381]; decide

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a269304_R3_H1_R1_H2_R1.H1 := by
  intro m lo hi hm _ _
  obtain ⟨k, rfl⟩ := hm
  have hk : 1 ≤ k := by omega
  have h : k ≤ 38 := by omega
  clear lo hi
  interval_cases k
  · exact meet (advance e8 (stopAt 13))
      (advance e9 (stopAt 13))
  · exact meet (advance e16 (stopAt 25))
      (advance e17 (advance e19 (advance e21 (stopAt 25))))
  · exact meet (advance e24 (stopAt 33))
      (advance e25 (advance e31 (stopAt 33)))
  · exact meet (advance e32 (advance e49 (advance e57 (stopAt 61))))
      (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (stopAt 61)))))))
  · exact meet (advance e40 (advance e49 (advance e57 (stopAt 61))))
      (advance e41 (advance e43 (advance e45 (advance e55 (stopAt 61)))))
  · exact meet (advance e48 (advance e65 (advance e71 (stopAt 73))))
      (advance e49 (advance e57 (advance e61 (advance e63 (stopAt 73)))))
  · exact meet (advance e56 (advance e65 (advance e71 (stopAt 73))))
      (advance e57 (advance e61 (advance e63 (stopAt 73))))
  · exact meet (advance e64 (advance e97 (stopAt 99)))
      (advance e65 (advance e71 (advance e73 (advance e75 (advance e91 (stopAt 99))))))
  · exact meet (advance e72 (advance e97 (stopAt 99)))
      (advance e73 (advance e75 (advance e91 (stopAt 99))))
  · exact meet (advance e80 (advance e97 (advance e99 (stopAt 109))))
      (advance e81 (stopAt 109))
  · exact meet (advance e88 (advance e97 (stopAt 99)))
      (advance e89 (advance e91 (stopAt 99)))
  · exact meet (advance e96 (advance e129 (stopAt 133)))
      (advance e97 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (stopAt 133)))))))
  · exact meet (advance e104 (advance e113 (advance e115 (stopAt 121))))
      (advance e105 (stopAt 121))
  · exact meet (advance e112 (advance e129 (stopAt 133)))
      (advance e113 (advance e115 (advance e121 (stopAt 133))))
  · exact meet (advance e120 (stopAt 145))
      (advance e121 (advance e133 (advance e141 (stopAt 145))))
  · exact meet (advance e128 (advance e193 (advance e195 (stopAt 211))))
      (advance e129 (advance e133 (advance e141 (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211)))))))))))))))
  · exact meet (advance e136 (stopAt 145))
      (advance e137 (advance e139 (advance e141 (stopAt 145))))
  · exact meet (advance e144 (advance e193 (advance e195 (stopAt 211))))
      (advance e145 (advance e151 (advance e153 (advance e163 (advance e165 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211))))))))))))
  · exact meet (advance e152 (advance e161 (advance e169 (stopAt 183))))
      (advance e153 (advance e163 (advance e165 (advance e181 (stopAt 183)))))
  · exact meet (advance e160 (advance e193 (advance e195 (stopAt 211))))
      (advance e161 (advance e169 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211))))))))
  · exact meet (advance e168 (advance e193 (advance e195 (stopAt 211))))
      (advance e169 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211)))))))
  · exact meet (advance e176 (advance e193 (advance e195 (stopAt 211))))
      (advance e177 (advance e181 (advance e183 (advance e187 (advance e199 (advance e201 (advance e205 (stopAt 211))))))))
  · exact meet (advance e184 (stopAt 193))
      (advance e185 (advance e191 (stopAt 193)))
  · exact meet (advance e192 (advance e257 (advance e259 (advance e267 (stopAt 271)))))
      (advance e193 (advance e195 (advance e211 (advance e213 (advance e217 (advance e225 (stopAt 271)))))))
  · exact meet (advance e200 (advance e241 (advance e243 (advance e325 (advance e351 (advance e379 (stopAt 381)))))))
      (advance e201 (advance e205 (advance e211 (advance e213 (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))))))))))
  · exact meet (advance e208 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))))))
      (advance e209 (advance e221 (advance e235 (advance e241 (advance e243 (advance e325 (advance e351 (advance e379 (stopAt 381)))))))))
  · exact meet (advance e216 (advance e289 (advance e307 (stopAt 309))))
      (advance e217 (advance e225 (advance e271 (advance e273 (advance e295 (advance e301 (stopAt 309)))))))
  · exact meet (advance e224 (advance e257 (advance e259 (advance e267 (stopAt 271)))))
      (advance e225 (stopAt 271))
  · exact meet (advance e232 (stopAt 241))
      (advance e233 (advance e235 (stopAt 241)))
  · exact meet (advance e240 (advance e289 (advance e307 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381))))))))
      (advance e241 (advance e243 (advance e325 (advance e351 (advance e379 (stopAt 381))))))
  · exact meet (advance e248 (advance e257 (advance e259 (advance e267 (stopAt 271)))))
      (advance e249 (advance e253 (advance e265 (stopAt 271))))
  · exact meet (advance e256 (stopAt 385))
      (advance e257 (advance e259 (advance e267 (advance e271 (advance e273 (advance e295 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (advance e381 (stopAt 385)))))))))))))
  · exact meet (advance e264 (advance e289 (advance e307 (stopAt 309))))
      (advance e265 (advance e271 (advance e273 (advance e295 (advance e301 (stopAt 309))))))
  · exact meet (advance e272 (advance e289 (advance e307 (stopAt 309))))
      (advance e273 (advance e295 (advance e301 (stopAt 309))))
  · exact meet (advance e280 (advance e321 (advance e325 (advance e351 (advance e379 (stopAt 381))))))
      (advance e281 (advance e283 (advance e285 (advance e301 (advance e309 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))))
  · exact meet (advance e288 (stopAt 385))
      (advance e289 (advance e307 (advance e309 (advance e313 (advance e315 (advance e361 (advance e381 (stopAt 385))))))))
  · exact meet (advance e296 (advance e305 (advance e311 (advance e313 (advance e315 (advance e361 (stopAt 381)))))))
      (advance e297 (advance e325 (advance e351 (advance e379 (stopAt 381)))))
  · exact meet (advance e304 (advance e321 (advance e325 (advance e351 (advance e379 (stopAt 381))))))
      (advance e305 (advance e311 (advance e313 (advance e315 (advance e361 (stopAt 381))))))
