import OMAReductions.R_oeis_a187563_R1_H1_R1

/-!
Prove `OMA.R_oeis_a187563_R1_H1_R1.H1`:
among primes `p ≤ 300`, only `{5, 11, 13, 31, 37, 53, 61, 73, 79, 97, 127}` fail to have
`k < p` with both `p * (p - k) - 1` and `p * (p - k) + 1` prime.
-/

namespace OMA_a187563_R1_H1_R1_H1

private def hasSmallDiv (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any fun d => d < p && d ∣ p

private lemma not_hasSmallDiv_of_prime {p : ℕ} (hp : p.Prime) : hasSmallDiv p = false := by
  unfold hasSmallDiv
  rw [List.any_eq_false]
  intro d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro hlt hdvd
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · omega

private def isExc (p : ℕ) : Bool :=
  p == 5 || p == 11 || p == 13 || p == 31 || p == 37 || p == 53 ||
  p == 61 || p == 73 || p == 79 || p == 97 || p == 127

private def isGood (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 7 || p == 17 || p == 19 || p == 23 || p == 29 || p == 41 || p == 43 || p == 47 || p == 59 || p == 67 || p == 71 || p == 83 || p == 89 || p == 101 || p == 103 || p == 107 || p == 109 || p == 113 || p == 131 || p == 137 || p == 139 || p == 149 || p == 151 || p == 157 || p == 163 || p == 167 || p == 173 || p == 179 || p == 181 || p == 191 || p == 193 || p == 197 || p == 199 || p == 211 || p == 223 || p == 227 || p == 229 || p == 233 || p == 239 || p == 241 || p == 251 || p == 257 || p == 263 || p == 269 || p == 271 || p == 277 || p == 281 || p == 283 || p == 293

private def checkP (p : ℕ) : Bool :=
  !(2 ≤ p && !hasSmallDiv p && !isExc p) || isGood p

private lemma checkP_0_100 : (List.range' 0 100).all checkP = true := by decide
private lemma checkP_100_200 : (List.range' 100 100).all checkP = true := by decide
private lemma checkP_200_301 : (List.range' 200 101).all checkP = true := by decide

private lemma classify_good {p : ℕ} (hle : p ≤ 300) (hp : p.Prime) (hne : isExc p = false) :
    isGood p = true := by
  have hc : checkP p = true := by
    by_cases h1 : p < 100
    · exact List.all_eq_true.mp checkP_0_100 p (by simp; omega)
    · by_cases h2 : p < 200
      · exact List.all_eq_true.mp checkP_100_200 p (by simp; omega)
      · exact List.all_eq_true.mp checkP_200_301 p (by simp; omega)
  have hnd : hasSmallDiv p = false := not_hasSmallDiv_of_prime hp
  have hge : 2 ≤ p := hp.two_le
  unfold checkP at hc
  simp only [hge, hnd, hne, decide_true, Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.false_or] at hc
  exact hc

end OMA_a187563_R1_H1_R1_H1

open OMA_a187563_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a187563_R1_H1_R1.H1 := by
  intro p hle ⟨hp, hno⟩
  by_contra hnot
  have hne : isExc p = false := by
    unfold isExc
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    push Not at hnot
    tauto
  have hg := classify_good hle hp hne
  unfold isGood at hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with ((((((((((((((((((((((((((((((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact hno ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨169, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨199, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨203, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨179, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨209, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨259, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨269, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exact hno ⟨233, by norm_num, by norm_num, by norm_num⟩
