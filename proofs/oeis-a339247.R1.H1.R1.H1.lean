import OMAReductions.R_oeis_a339247_R1_H1_R1

/-!
Prove `OMA.R_oeis_a339247_R1_H1_R1.H1`:
for every prime `q` with `13 ≤ q ≤ 300` and `q % 3 = 1`, there exists a prime `p`
whose bitwise inversion equals `2 * q`.

There are 27 such primes `q`, each given an explicit prime witness `p ≤ 65257`.
-/

namespace OMA_a339247_R1_H1_R1_H1

open OMA.S_oeis_a339247

private def hasSmallDiv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any fun d => d < q && d ∣ q

private lemma not_hasSmallDiv_of_prime {q : ℕ} (hp : q.Prime) : hasSmallDiv q = false := by
  unfold hasSmallDiv
  rw [List.any_eq_false]
  intro d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro hlt hdvd
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · omega

private def isTarget (q : ℕ) : Bool :=
  q == 13 || q == 19 || q == 31 || q == 37 || q == 43 || q == 61 || q == 67 ||
  q == 73 || q == 79 || q == 97 || q == 103 || q == 109 || q == 127 || q == 139 ||
  q == 151 || q == 157 || q == 163 || q == 181 || q == 193 || q == 199 || q == 211 ||
  q == 223 || q == 229 || q == 241 || q == 271 || q == 277 || q == 283

private def checkQ (q : ℕ) : Bool :=
  !(13 ≤ q && q % 3 == 1 && !hasSmallDiv q) || isTarget q

private lemma checkQ_0_100 : (List.range' 0 100).all checkQ = true := by decide
private lemma checkQ_100_200 : (List.range' 100 100).all checkQ = true := by decide
private lemma checkQ_200_301 : (List.range' 200 101).all checkQ = true := by decide

private lemma classify_q {q : ℕ} (hle : q ≤ 300) (hp : q.Prime) (hmod : q % 3 = 1) (hge : 13 ≤ q) :
    isTarget q = true := by
  have hc : checkQ q = true := by
    by_cases h1 : q < 100
    · exact List.all_eq_true.mp checkQ_0_100 q (by simp; omega)
    · by_cases h2 : q < 200
      · exact List.all_eq_true.mp checkQ_100_200 q (by simp; omega)
      · exact List.all_eq_true.mp checkQ_200_301 q (by simp; omega)
  have hnd : hasSmallDiv q = false := not_hasSmallDiv_of_prime hp
  unfold checkQ at hc
  simp only [hge, hmod, hnd, decide_true, beq_self_eq_true, Bool.not_false, Bool.and_self,
    Bool.not_true, Bool.false_or] at hc
  exact hc

end OMA_a339247_R1_H1_R1_H1

open OMA_a339247_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a339247_R1_H1_R1.H1 := by
  intro q hle hp hmod hge
  have ht := classify_q hle hp hmod hge
  unfold isTarget at ht
  simp only [Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ((((((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact ⟨37, by norm_num, by decide⟩
  · exact ⟨89, by norm_num, by decide⟩
  · exact ⟨193, by norm_num, by decide⟩
  · exact ⟨181, by norm_num, by decide⟩
  · exact ⟨937, by norm_num, by decide⟩
  · exact ⟨389, by norm_num, by decide⟩
  · exact ⟨1913, by norm_num, by decide⟩
  · exact ⟨877, by norm_num, by decide⟩
  · exact ⟨353, by norm_num, by decide⟩
  · exact ⟨317, by norm_num, by decide⟩
  · exact ⟨3889, by norm_num, by decide⟩
  · exact ⟨293, by norm_num, by decide⟩
  · exact ⟨257, by norm_num, by decide⟩
  · exact ⟨65257, by norm_num, by decide⟩
  · exact ⟨3793, by norm_num, by decide⟩
  · exact ⟨709, by norm_num, by decide⟩
  · exact ⟨1721, by norm_num, by decide⟩
  · exact ⟨661, by norm_num, by decide⟩
  · exact ⟨3709, by norm_num, by decide⟩
  · exact ⟨3697, by norm_num, by decide⟩
  · exact ⟨601, by norm_num, by decide⟩
  · exact ⟨577, by norm_num, by decide⟩
  · exact ⟨3637, by norm_num, by decide⟩
  · exact ⟨541, by norm_num, by decide⟩
  · exact ⟨7649, by norm_num, by decide⟩
  · exact ⟨1493, by norm_num, by decide⟩
  · exact ⟨1481, by norm_num, by decide⟩
