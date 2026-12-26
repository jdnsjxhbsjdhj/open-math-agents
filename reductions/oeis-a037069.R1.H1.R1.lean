import OMAReductions.R_oeis_a037069_R1

-- Reduction oeis-a037069.R1.H1.R1 of step oeis-a037069.R1.H1
-- Credit: @marksbuild

namespace OMA.R_oeis_a037069_R1_H1_R1

open OMA.S_oeis_a037069 (countDigit IsLeastPrimeWithDigits)

/- Search at most 32*(n+1) explicitly given integers. There is no
minimality test and there are no digit conditions in this hypothesis. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ i d b : ℕ, i ≤ n ∧ 1 ≤ d ∧ d ≤ 8 ∧
    (b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 9) ∧
    Nat.Prime (10 * (8 * (10^(n+1) / 9) - d * 10^i) + b)

/- A bidirectional decimal lemma. The right side has no digit tests.
The leading eight may be replaced by zero. -/
def H2 : Prop :=
  ∀ n r : ℕ, r ≤ 8 * (10^(n+1) / 9) →
    (countDigit 8 r = n ↔
      ∃ i d : ℕ, i ≤ n ∧ 1 ≤ d ∧ d ≤ 8 ∧ r = 8 * (10^(n+1) / 9) - d * 10^i ∧
        d * 10^i ≤ 8 * (10^(n+1) / 9))

lemma fits (n i d : ℕ) (hi : i ≤ n) (hd : d ≤ 8) :
    d * 10^i ≤ 8 * (10^(n+1) / 9) := by
  apply Nat.mul_le_mul hd
  apply (Nat.pow_le_pow_right (by decide : 0 < 10) hi).trans
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 9), pow_succ]
  omega

lemma strip (q : ℕ) (h : q % 10 ≠ 8) : countDigit 8 q = countDigit 8 (q/10) := by
  by_cases he : q = 0
  · simp [he]
  simp [countDigit, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) he,
    h]

-- The cutoff argument adapts @julianibarz's reduction, now constructing
-- the least prime from an arbitrary successful candidate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe85fe0a757731705957084d5dfae1be0f1c563/reductions/oeis-a037069.R2.lean
theorem main : H1 → H2 → OMA.R_oeis_a037069_R1.H1 := by
  classical
  intro search digits n
  have two : countDigit 8 2 = 0 := by
    rw [countDigit, Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]
    simp
  by_cases hn : n = 0
  · subst n
    refine ⟨2,1,0,2,by decide,by decide,by decide,by decide,by decide,by decide,
      Nat.prime_two,two,?_⟩
    intro q hq hpr
    exact False.elim (hq.not_ge hpr.two_le)
  obtain ⟨i,d,b,hi,hd,hd8,hb,hpr⟩ := search n (by omega)
  let r := 8 * (10^(n+1) / 9) - d * 10^i
  have hr : r ≤ 8 * (10^(n+1) / 9) := Nat.sub_le _ _
  have cnt : countDigit 8 r = n := (digits n r hr).mpr ⟨i,d,hi,hd,hd8,rfl,fits n i d hi hd8⟩
  have hc : countDigit 8 (10*r+b) = n := by
    rw [strip _ (by omega), show (10*r+b)/10 = r by omega, cnt]
  have ex : ∃ q, Nat.Prime q ∧ countDigit 8 q = n := ⟨_,hpr,hc⟩
  let p := Nat.find ex
  have hp : IsLeastPrimeWithDigits 8 n p :=
    ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2, fun q hq pq eq => Nat.find_min ex hq ⟨pq,eq⟩⟩
  have le : p ≤ 10*r+b := Nat.find_min' ex ⟨hpr,hc⟩
  have ne : p ≠ 2 := fun e => hn (hp.2.1.symm.trans (e ▸ two))
  have odd := hp.1.eq_two_or_odd.resolve_left ne
  have pc := (strip p (by omega)).symm.trans hp.2.1
  obtain ⟨j,e,hj,he,he8,eq,hfit⟩ := (digits n (p/10) (by omega)).mp pc
  refine ⟨p%10,j+1,8-e,p,by omega,by omega,by omega,by omega,by omega,?_,hp⟩
  rw [pow_succ, Nat.sub_sub_self he8, ← Nat.mul_assoc]
  omega

end OMA.R_oeis_a037069_R1_H1_R1
