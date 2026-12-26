import OMAReductions.R_oeis_a062730_R1

-- Reduction oeis-a062730.R1.H2.R1 of step oeis-a062730.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Three divisor lists for progressions in a binomial row

Reflect into the increasing half. Fix the two gaps a = j-i, b = k-j
and x = r-2k, twice the distance of the last column from the center.
The progression forces r+s to divide the positive integer

    c * (x+s)(x+s+2)...(x+s+2(a+b-1)),

independent of the row. The pairs (s,c) are (1,4) for at least one odd
gap, (2,|a-b|) for distinct even gaps, and (3,2a²) for equal even gaps.
Thus for fixed a,b,x there are only finitely many rows to test. The lemma
shifted proves the underlying congruence for every shift, and transfer
removes i from the divisor test without assuming an odd modulus.

Given a divisor m, reconstruct the row and columns. The remaining exact
test consists of a+b divisibilities involving only short binomials.
By local_test these are equivalent to the progression, with no need to
compute row r at columns near the center. The converse and main lemmas
give both implications between the three questions and the assigned step.

The parameters a,b,x remain unbounded. The numerical lemma shiftedGain
demonstrates an exclusion beyond the listed preliminary filters of R3.H1.
-/

namespace OMA.R_oeis_a062730_R1_H2_R1



-- Reflection adapted from @UlteriorAI.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48f72fe18931a2e5a8c1789da3224ebe37516ee7/reductions/oeis-a062730.R2.lean#L154-L174
private lemma left_mono (r a b : ℕ) (h : a ≤ b) (hb : 2*b ≤ r) :
    r.choose a ≤ r.choose b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma left_value (r a : ℕ) (ha : a ≤ r) : r.choose (min a (r-a)) = r.choose a := by
  by_cases h : a ≤ r-a
  · simp [min_eq_left h]
  · simpa [min_eq_right (by omega : r-a ≤ a)] using Nat.choose_symm ha

-- Adjacent-coefficient argument adapted from @UlteriorAI and the merged R1.H1 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48f72fe18931a2e5a8c1789da3224ebe37516ee7/reductions/oeis-a062730.R2.lean#L207-L232
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/proofs/oeis-a062730.R1.H1.lean#L3-L18
private lemma consecutive_square (r i : ℕ) (hi : i+2 ≤ r)
    (hap : 2*r.choose (i+1) = r.choose i + r.choose (i+2)) : IsSquare (r+2) := by
  have e1 := Nat.choose_succ_right_eq r i
  have e2 := Nat.choose_succ_right_eq r (i+1)
  have hp : (r.choose (i+1):ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i+1 ≤ r)).ne'
  rw [← Int.isSquare_natCast_iff]
  refine ⟨(r : ℤ) - 2*i - 2, ?_⟩
  zify [(by omega : i ≤ r), (by omega : i+1 ≤ r)] at e1 e2 hap ⊢
  apply mul_left_cancel₀ hp
  linear_combination (-((i:ℤ)+2))*e1 + ((r:ℤ)-i)*e2 + ((r:ℤ)-i)*((i:ℤ)+2)*hap

private lemma step_two_square (r i : ℕ) (hi : i+4 ≤ r)
    (hap : 2*r.choose (i+2) = r.choose i + r.choose (i+4)) : IsSquare (r+4) := by
  apply consecutive_square (r+2) (i+2) (by omega)
  simp only [Nat.choose_succ_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Only the final index can lie to the right of the middle. Reflection
can turn a nonconsecutive triple into a consecutive one. -/
lemma normalize (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (h1 : r.choose i < r.choose j) (h2 : r.choose j < r.choose k)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (IsSquare (r+2) ∨ IsSquare (r+4)) ∨ ∃ l : ℕ, j < l ∧ 2*l ≤ r ∧
      r.choose j < r.choose l ∧ 2*r.choose j = r.choose i + r.choose l ∧
      (j-i = l-j → 3 ≤ j-i) := by
  let l := min k (r-k)
  have hl : 2*l ≤ r := by omega
  have he : r.choose l = r.choose k := left_value r k hkr
  rw [← he] at h2 hap
  have hjl : j < l := by
    by_contra! h
    have hm := left_mono r l (min j (r-j)) (by omega) (by omega)
    rw [left_value r j (by omega)] at hm
    exact h1.not_ge (by omega)
  by_cases h : j-i = l-j → 3 ≤ j-i
  · exact Or.inr ⟨l, hjl, hl, h2, hap, h⟩
  push Not at h
  rcases (show (j=i+1 ∧ l=i+2) ∨ (j=i+2 ∧ l=i+4) by omega) with h' | h'
  · rw [h'.1,h'.2] at hap
    exact Or.inl (Or.inl (consecutive_square r i (by omega) hap))
  · rw [h'.1,h'.2] at hap
    exact Or.inl (Or.inr (step_two_square r i (by omega) hap))


-- Reference by @yuka30240, A062730.R3, adjacent_dvd.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/reductions/oeis-a062730.R3.lean#L378-L395
/-- Subtracting consecutive reciprocals gives the next reciprocal.
All denominators here are multiplied by the lower binomial index. -/
lemma adjacent_dvd {n b t : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (hl : b * n.choose b ∣ t) (hr : b * (n+1).choose b ∣ t) :
    (b+1) * (n+1).choose (b+1) ∣ t := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  apply Nat.dvd_of_mul_dvd_mul_right hb
  have e1 : t*(n+1) = (n+1)*n.choose b*b*u := by rw [hu]; ring
  have e2 : t*(n+1-b) = (n+1)*n.choose b*b*v := by
    rw [hv]
    calc
      _ = (n+1).choose b * (n+1-b) * b * v := by ring
      _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring
  rw [show t*b = t*(n+1) - t*(n+1-b) by
    rw [← Nat.mul_sub, show n+1-(n+1-b)=b by omega],e1,e2]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

-- Reference by @yuka30240, A062730.R3, gcd_join and strip_gcd_dvd.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/reductions/oeis-a062730.R3.lean#L409-L438
lemma gcd_join {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h1 : a.gcd c ∣ t) (h2 : b.gcd c ∣ t) : (a.lcm b).gcd c ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ ha).ne' ht.ne',
      Nat.factorization_gcd ha.ne' hc.ne'] at h1
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hb).ne' ht.ne',
      Nat.factorization_gcd hb.ne' hc.ne'] at h2
  have hd := Nat.lcm_pos ha hb
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hd).ne' ht.ne',
      Nat.factorization_gcd hd.ne' hc.ne', Nat.factorization_lcm ha.ne' hb.ne']
  intro p
  specialize h1 p
  specialize h2 p
  simp only [Finsupp.sup_apply, Finsupp.inf_apply, inf_sup_right] at h1 h2 ⊢
  exact sup_le h1 h2

lemma strip_gcd_dvd {n b c t : ℕ} (hb : 0 < b) (hn : b ≤ n) (hc : 0 < c) (ht : 0 < t)
    (h : ∀ z : ℕ, n-b < z → z ≤ n → z.gcd c ∣ t) :
    (b * n.choose b).gcd c ∣ t := by
  induction b, hb using Nat.le_induction generalizing n with
  | base => simpa using h n (by omega) le_rfl
  | succ b hb ih =>
    obtain _|n := n
    · omega
    have hn' : b ≤ n := by omega
    have h1 := ih hn' (fun z hl hu => h z (by omega) (by omega))
    have h2 := ih (show b ≤ n+1 by omega) (fun z hl hu => h z (by omega) hu)
    have h3 := gcd_join (Nat.mul_pos hb (Nat.choose_pos hn'))
      (Nat.mul_pos hb (Nat.choose_pos (by omega : b ≤ n+1))) hc ht h1 h2
    exact (Nat.gcd_dvd_gcd_of_dvd_left c
      (adjacent_dvd hb hn' (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))).trans h3

/-- Recover a scaled short binomial divisor from local tests on its numerator strip. -/
lemma local_strip (n b c t : ℕ) (hb : 0 < b) (hn : b ≤ n) (hc : 0 < c) (ht : 0 < t) :
    c * n.choose b ∣ t ↔ ∀ z : ℕ, n-b < z → z ≤ n → c * Nat.gcd z (n.choose b) ∣ t := by
  constructor
  · exact fun h z _ _ => (Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right z _)).trans h
  intro h
  have hd : c ∣ t := (dvd_mul_right c _).trans (h n (by omega) le_rfl)
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left ht
  have hs := strip_gcd_dvd (n := n) (b := b) hb hn (Nat.choose_pos hn) hm
    (fun z hl hu => Nat.dvd_of_mul_dvd_mul_left hc (h z hl hu))
  rw [Nat.gcd_eq_right (dvd_mul_left _ _)] at hs
  exact Nat.mul_dvd_mul_left c hs

lemma single_multiple (M T : ℕ) (ht : 0 < T) (hu : T < 2*M) (h : M ∣ T) : T = M := by
  obtain ⟨n,rfl⟩ := h
  have hn : 0 < n := Nat.pos_of_mul_pos_left ht
  have hl : n < 2 := by
    by_contra! hn'
    exact (not_le_of_gt hu) (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hn')
  rw [show n = 1 by omega, mul_one]

-- The two short ratio identities here follow @yuka30240, A062730.R3, cross_products.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/reductions/oeis-a062730.R3.lean#L301-L312
lemma local_test (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (h1 : r.choose i < r.choose j) (h2 : r.choose j < r.choose k) :
    2*r.choose j = r.choose i + r.choose k ↔
    ∀ z : ℕ, r-k < z → z ≤ r-i →
      (k-i).choose (j-i) * Nat.gcd z ((r-i).choose (k-i)) ∣
        k.choose (k-j) * (2*(r-i).choose (j-i) - j.choose (j-i)) := by
  let A := (r-i).choose (j-i)
  let B := j.choose (j-i)
  let C := (r-j).choose (k-j)
  let D := k.choose (k-j)
  let c := (k-i).choose (j-i)
  let U := (r-i).choose (k-i)
  let T := D * (2*A-B)
  have hA : 0 < A := Nat.choose_pos (by omega)
  have hD : 0 < D := Nat.choose_pos (by omega)
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hj : 0 < r.choose j := Nat.choose_pos (by omega)
  have left : r.choose j * B = r.choose i * A := by
    dsimp [A,B]
    rw [Nat.choose_symm hij.le]
    exact Nat.choose_mul hij.le
  have right : r.choose k * D = r.choose j * C := by
    dsimp [C,D]
    rw [Nat.choose_symm hjk.le]
    exact Nat.choose_mul hjk.le
  have prod : c * U = A * C := by
    dsimp [A,C,c,U]
    rw [mul_comm, Nat.choose_mul (by omega : j-i ≤ k-i),
        show r-i-(j-i) = r-j by omega, show k-i-(j-i) = k-j by omega]
  have lo : r.choose j * T = (2*r.choose j - r.choose i) * (A*D) := by
    change r.choose j * (D * (2*A-B)) = _
    rw [mul_left_comm, Nat.mul_sub, left, Nat.mul_sub, Nat.sub_mul]
    congr 1 <;> ring
  have hi : r.choose j * (c*U) = r.choose k * (A*D) := by
    rw [prod, mul_left_comm, ← right]
    ring
  have ht : 0 < T := by
    have hp : 0 < r.choose j * T := lo.symm ▸
      Nat.mul_pos (show 0 < 2*r.choose j - r.choose i by omega) (Nat.mul_pos hA hD)
    exact Nat.pos_of_mul_pos_left hp
  have hu : T < 2*(c*U) := by
    apply Nat.lt_of_mul_lt_mul_left (a := r.choose j)
    rw [lo, mul_left_comm (r.choose j) 2, hi, ← mul_assoc 2 (r.choose k)]
    exact Nat.mul_lt_mul_of_pos_right (show 2*r.choose j - r.choose i < 2*r.choose k by omega)
      (Nat.mul_pos hA hD)
  rw [show r-k = r-i-(k-i) by omega,
      ← local_strip (r-i) (k-i) c T (by omega) (by omega) hc ht]
  constructor
  · intro he
    have e : T = c*U := by
      apply Nat.eq_of_mul_eq_mul_left hj
      rw [lo, hi, show 2*r.choose j - r.choose i = r.choose k by omega]
    exact dvd_of_eq e.symm
  · intro hd
    have e := single_multiple _ _ ht hu hd
    rw [e, hi] at lo
    have h := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hA hD) lo
    omega



lemma shiftRatio (r i d : ℕ) :
    r.choose (i+d) * (i+1).ascFactorial d = r.choose i * (r-i).descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.ascFactorial_succ, Nat.descFactorial_succ, ← Nat.add_assoc i d 1,
      show i+1+d = i+d+1 by omega, ← mul_assoc, Nat.choose_succ_right_eq,
      show r-i-d = r-(i+d) by omega, mul_right_comm, ih]
    ring

lemma shiftProduct (r i d s : ℕ) (hd : i+d ≤ r) :
    ((r-i).descFactorial d : ℤ) ≡
      (-1:ℤ)^d * ↑((i+1+s).ascFactorial d) [ZMOD (↑r + ↑s + 1 : ℤ)] := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : ((r-i-d : ℕ) : ℤ) ≡ -(↑(i+1+s+d : ℕ) : ℤ) [ZMOD (↑r + ↑s + 1 : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by omega⟩
    rw [Nat.descFactorial_succ, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
    exact (step.mul (ih (by omega))).trans (by ring_nf; rfl)

lemma shiftWeight (r i d s : ℕ) (hd : i+d ≤ r) :
    (↑((i+1).ascFactorial s) : ℤ) * ↑((r-i).descFactorial d) ≡
      ↑((i+1).ascFactorial d) * ((-1:ℤ)^d * ↑((i+d+1).ascFactorial s))
        [ZMOD (↑r + ↑s + 1 : ℤ)] := by
  have hx : (i+1).ascFactorial s * (i+1+s).ascFactorial d =
      (i+1).ascFactorial d * (i+d+1).ascFactorial s := by
    rw [show i+d+1 = i+1+d by omega, Nat.ascFactorial_mul_ascFactorial,
      Nat.ascFactorial_mul_ascFactorial, Nat.add_comm s d]
  have hx' := congrArg (Nat.cast : ℕ → ℤ) hx
  push_cast at hx'
  refine ((shiftProduct r i d s hd).mul_left ↑((i+1).ascFactorial s)).trans ?_
  rw [mul_left_comm, hx', mul_left_comm]

lemma shifted (r i j k s : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (↑r + ↑s + 1 : ℤ) ∣ (↑((i+1).ascFactorial (k-i)) : ℤ) *
      (2 * (-1:ℤ)^(j-i) * ↑((j+1).ascFactorial s) - ↑((i+1).ascFactorial s) -
        (-1:ℤ)^(k-i) * ↑((k+1).ascFactorial s)) := by
  have spl : (i+1).ascFactorial (j-i) * (j+1).ascFactorial (k-j) =
      (i+1).ascFactorial (k-i) := by
    rw [show j+1 = i+1+(j-i) by omega, Nat.ascFactorial_mul_ascFactorial,
      show j-i+(k-j)=k-i by omega]
  have hj := shiftRatio r i (j-i)
  have hk := shiftRatio r i (k-i)
  rw [show i+(j-i)=j by omega] at hj
  rw [show i+(k-i)=k by omega] at hk
  have clearAP : 2 * (r-i).descFactorial (j-i) * (j+1).ascFactorial (k-j) =
      (i+1).ascFactorial (k-i) + (r-i).descFactorial (k-i) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show i ≤ r by omega))
    calc
      _ = 2 * (r.choose i * (r-i).descFactorial (j-i)) * (j+1).ascFactorial (k-j) := by ring
      _ = 2 * r.choose j * (i+1).ascFactorial (k-i) := by rw [← hj, ← spl]; ring
      _ = _ := by rw [hap, mul_add (r.choose i), ← hk]; ring
  have ap := congrArg (Nat.cast : ℕ → ℤ) clearAP
  have cut := congrArg (Nat.cast : ℕ → ℤ) spl
  push_cast at ap cut
  have hj' := shiftWeight r i (j-i) s (by omega)
  have hk' := shiftWeight r i (k-i) s (by omega)
  rw [show i+(j-i)=j by omega] at hj'
  rw [show i+(k-i)=k by omega] at hk'
  have eqn := (((hj'.mul_right ↑((j+1).ascFactorial (k-j))).mul_left 2).sub_right
    (↑((i+1).ascFactorial s) * ↑((i+1).ascFactorial (k-i)))).sub hk'
  have z := eqn.dvd
  convert z using 1
  linear_combination
    (↑((i+1).ascFactorial s) : ℤ) * ap - 2 * (-1:ℤ)^(j-i) * ↑((j+1).ascFactorial s) * cut


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/reductions/oeis-a062730.R3.lean#L1267-L1276 (via LTS Wiki)
-- Reference by @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34b1a4643e88e5983e7f71087483e2746501e9b4/reductions/oeis-a062730.R2.H2.R1.lean#L36-L39 (via LTS Wiki)
-- Reference by @kimihiro64
set_option maxRecDepth 4000 in
/-- A numerical candidate surviving the listed R3.H1 filters and the right
product filter, but excluded by the shifted congruence. No AP is assumed. -/
lemma shiftedGain :
    let r : ℕ := 97326
    let i : ℕ := 48494
    let j : ℕ := 48502
    let k : ℕ := 48510
    24 ≤ r ∧ i < j ∧ j < k ∧ 2*k ≤ r ∧
    4 ≤ k-j ∧ j-i = k-j ∧ (k-j)*(r-j-k) < k ∧
    (r-2*k+2)^2 ≤ r+2 ∧ r+2 ≤ (r-2*i-2)^2 ∧
    k-j < 2*Nat.primeCounting (r-i-j-1) ∧
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) ∧
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) ∧
    (r+1-k)^(k-j) < 2*k^(k-j) ∧
    ¬ (r+3) ∣ 2*(k-j)^2 * (∏ t ∈ Finset.range (k-i), (r-2*k+3+2*t)) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, by decide, by decide +kernel⟩
  · exact lt_of_lt_of_le (show 8 < 2*Nat.primeCounting 11 by decide +kernel)
      (Nat.mul_le_mul_left 2 (Nat.monotone_primeCounting (show 11 ≤ 329 by decide)))
  · let s : Finset ℕ := {8,49,13,19,23,37,41,43,47,67,79,89,109,179,181,271,307}
    have hs : s ⊆ Finset.Icc 1 329 := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      omega
    have hd : s.lcm id ∣ Nat.lcmUpto 329 := by
      exact Finset.lcm_dvd (fun _ hu => Finset.dvd_lcm (f := id) (hs hu))
    apply dvd_trans _ (Nat.mul_dvd_mul_right hd (Nat.choose 15 8))
    rw [Nat.choose_eq_descFactorial_div_factorial 48510]
    unfold s
    decide +kernel
  · intro p lo hi
    change 48824 < p at lo
    change p ≤ 48832 at hi
    interval_cases p
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 157) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

/-- With an odd spacing the constant at row -1 is ±2 or -4. -/
lemma odd_shift (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (ho : Odd (j-i) ∨ Odd (k-j)) :
    r+1 ∣ 4*(i+1).ascFactorial (k-i) := by
  obtain ⟨w,hw⟩ := shifted r i j k 0 hij hjk hkr hap
  rw [show k-i = (j-i)+(k-j) by omega, pow_add] at hw
  rw [← Int.natCast_dvd_natCast, show k-i = (j-i)+(k-j) by omega]
  push_cast
  simp only [Nat.ascFactorial_zero, Nat.cast_one, Nat.cast_zero] at hw
  rcases Nat.even_or_odd (j-i) with ha | ha
  · have hb := ho.resolve_left (Nat.not_odd_iff_even.mpr ha)
    rw [ha.neg_one_pow, hb.neg_one_pow] at hw
    exact ⟨2*w, by linear_combination 2*hw⟩
  · rw [ha.neg_one_pow] at hw
    rcases Nat.even_or_odd (k-j) with hb | hb
    · rw [hb.neg_one_pow] at hw
      exact ⟨-2*w, by linear_combination -2*hw⟩
    · rw [hb.neg_one_pow] at hw
      exact ⟨-w, by linear_combination -hw⟩

/-- For even spacings the residual at row -2 is their difference. -/
lemma unequal_shift (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (ha : Even (j-i)) (hb : Even (k-j)) :
    r+2 ∣ (i+1).ascFactorial (k-i) * Nat.dist (j-i) (k-j) := by
  obtain ⟨w,hw⟩ := shifted r i j k 1 hij hjk hkr hap
  have he : Even (k-i) := by rw [show k-i = (j-i)+(k-j) by omega]; exact ha.add hb
  rw [ha.neg_one_pow, he.neg_one_pow] at hw
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero] at hw
  push_cast at hw
  rw [← Int.natCast_dvd_natCast]
  rcases le_total (k-j) (j-i) with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_mul,
      Int.natCast_sub h, Int.natCast_sub hij.le, Int.natCast_sub hjk.le]
    push_cast
    exact ⟨w, by linear_combination hw⟩
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_mul,
      Int.natCast_sub h, Int.natCast_sub hij.le, Int.natCast_sub hjk.le]
    push_cast
    exact ⟨-w, by linear_combination -hw⟩

/-- Equal even spacings have a nonzero quadratic residual at row -3. -/
lemma equal_shift (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (ha : Even (j-i)) (he : j-i = k-j) :
    r+3 ∣ (i+1).ascFactorial (k-i) * (2*(j-i)^2) := by
  obtain ⟨w,hw⟩ := shifted r i j k 2 hij hjk hkr hap
  have ht : Even (k-i) := by rw [show k-i = (j-i)+(j-i) by omega]; exact ha.add ha
  rw [ha.neg_one_pow, ht.neg_one_pow] at hw
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero] at hw
  push_cast at hw
  have hk : (k : ℤ) = 2*j-i := by omega
  rw [← Int.natCast_dvd_natCast]
  push_cast [Int.natCast_sub hij.le]
  refine ⟨-w, ?_⟩
  generalize ((i+1).ascFactorial (k-i) : ℤ) = D at hw ⊢
  rw [hk] at hw
  linear_combination -hw

/-- Eliminate the starting column from the divisor test. The factor at the
    rightmost column is replaced by x, then the next by x+2, and so on.
    No cancellation modulo an even number is needed. -/
lemma transfer (m i d x c : ℕ) (hm : m = 2*(i+d)+x)
    (hd : m ∣ c*(i+1).ascFactorial d) :
    m ∣ c * ∏ t ∈ Finset.range d, (x+2*t) := by
  induction d generalizing x c with
  | zero => simpa using hd
  | succ d ih =>
    rw [Nat.ascFactorial_succ] at hd
    have hs : m ∣ (c*x)*(i+1).ascFactorial d := by
      have hm' : m ∣ (2 * (c * ((i+1+d)*(i+1).ascFactorial d))) +
          (c*x)*(i+1).ascFactorial d := by
        refine ⟨c*(i+1).ascFactorial d, ?_⟩
        rw [hm]
        ring
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp hm'
    rw [Finset.prod_range_succ']
    simp only [mul_zero, add_zero]
    simp_rw [show ∀ t : ℕ, x+2*(t+1) = x+2+2*t by intro t; omega]
    rw [mul_comm _ x, ← mul_assoc]
    exact ih (x+2) (c*x) (by omega) hs

/-- Every shifted product used below is positive. -/
lemma positive_window (x d c : ℕ) (hx : 0 < x) (hc : 0 < c) :
    0 < c * ∏ t ∈ Finset.range d, (x+2*t) :=
  Nat.mul_pos hc (Finset.prod_pos fun _ _ => by omega)

/-- At least one odd gap. Take m = r+1. -/
def H1 : Prop :=
  ∀ a b x m : ℕ, 0 < a → 0 < b → (Odd a ∨ Odd b) → (a = b → 3 ≤ a) →
    25 ≤ m → 2*(a+b) + x + 1 ≤ m → Even (m-(x+1)) →
    m ∣ 4 * (∏ t ∈ Finset.range (a+b), (x+1+2*t)) →
    let r := m-1
    let k := (r-x)/2
    let j := k-b
    let i := j-a
    (∀ z : ℕ, r-k < z → z ≤ r-i →
      (a+b).choose a * Nat.gcd z ((r-i).choose (a+b)) ∣
        k.choose b * (2*(r-i).choose a - j.choose a)) →
    IsSquare (m+1) ∨ IsSquare (m+3)

/-- Unequal even gaps. Take m = r+2. -/
def H2 : Prop :=
  ∀ a b x m : ℕ, 0 < a → 0 < b → Even a → Even b → a ≠ b →
    26 ≤ m → 2*(a+b) + x + 2 ≤ m → Even (m-(x+2)) →
    m ∣ Nat.dist a b * (∏ t ∈ Finset.range (a+b), (x+2+2*t)) →
    let r := m-2
    let k := (r-x)/2
    let j := k-b
    let i := j-a
    (∀ z : ℕ, r-k < z → z ≤ r-i →
      (a+b).choose a * Nat.gcd z ((r-i).choose (a+b)) ∣
        k.choose b * (2*(r-i).choose a - j.choose a)) →
    IsSquare m ∨ IsSquare (m+2)

/-- Equal even gaps. Take m = r+3. -/
def H3 : Prop :=
  ∀ a x m : ℕ, 0 < a → Even a → 3 ≤ a →
    27 ≤ m → 2*(a+a) + x + 3 ≤ m → Even (m-(x+3)) →
    m ∣ 2*a^2 * (∏ t ∈ Finset.range (a+a), (x+3+2*t)) →
    let r := m-3
    let k := (r-x)/2
    let j := k-a
    let i := j-a
    (∀ z : ℕ, r-k < z → z ≤ r-i →
      (a+a).choose a * Nat.gcd z ((r-i).choose (a+a)) ∣
        k.choose a * (2*(r-i).choose a - j.choose a)) →
    IsSquare (m-1) ∨ IsSquare (m+1)

lemma left_strict (r i j : ℕ) (hij : i < j) (hj : 2*j ≤ r) :
    r.choose i < r.choose j := by
  refine lt_of_lt_of_le ?_ (left_mono r (i+1) j hij hj)
  apply Nat.lt_of_mul_lt_mul_right (a := i+1)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

/-- On each divisor list, the local divisibilities reconstruct the original
    progression, including strictness. -/
lemma recover (h : OMA.R_oeis_a062730_R1.H2) (a b x m s : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : 3 ≤ a+b) (hm : 24+s ≤ m)
    (hx : 2*(a+b)+x+s ≤ m) (hp : Even (m-(x+s))) :
    let r := m-s
    let k := (r-x)/2
    let j := k-b
    let i := j-a
    (∀ z : ℕ, r-k < z → z ≤ r-i →
      (a+b).choose a * Nat.gcd z ((r-i).choose (a+b)) ∣
        k.choose b * (2*(r-i).choose a - j.choose a)) →
    IsSquare (m-s+2) ∨ IsSquare (m-s+4) := by
  intro r k j i ht
  obtain ⟨u,hu⟩ := hp
  have hij : i < j := by omega
  have hjk : j < k := by omega
  have hk : 2*k ≤ r := by omega
  have hi := left_strict r i j hij (by omega)
  have hj := left_strict r j k hjk hk
  apply h r i j k (by omega) hij hjk (by omega) (by omega) hi hj
  apply (local_test r i j k hij hjk hk hi hj).mpr
  rwa [show k-i = a+b by omega, show j-i = a by omega, show k-j = b by omega]

lemma converse (h : OMA.R_oeis_a062730_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b x m ha hb _ hs hm hx hp _
    have hh := recover h a b x m 1 ha hb (by omega) hm hx hp
    rw [show m-1+2 = m+1 by omega, show m-1+4 = m+3 by omega] at hh
    exact hh
  · intro a b x m ha hb _ _ hn hm hx hp _
    have hh := recover h a b x m 2 ha hb (by omega) hm hx hp
    rw [show m-2+2 = m by omega, show m-2+4 = m+2 by omega] at hh
    exact hh
  · intro a x m ha _ hs hm hx hp _
    have hh := recover h a a x m 3 ha ha (by omega) hm hx hp
    rw [show m-3+2 = m-1 by omega, show m-3+4 = m+1 by omega] at hh
    exact hh

theorem main : H1 → H2 → H3 → OMA.R_oeis_a062730_R1.H2 := by
  intro h1 h2 h3 r i j l hr hij hjl _ hl hi hj hap
  rcases normalize r i j l hij hjl hl hi hj hap with done | ⟨k,hjk,hk,hjk',hap',hsmall⟩
  · exact done
  have ht := (local_test r i j k hij hjk hk hi hjk').mp hap'
  by_cases ho : Odd (j-i) ∨ Odd (k-j)
  · have hd := transfer (r+1) i (k-i) (r-2*k+1) 4 (by omega)
      (odd_shift r i j k hij hjk (by omega) hap' ho)
    have hs := h1 (j-i) (k-j) (r-2*k) (r+1) (by omega) (by omega) ho hsmall
      (by omega) (by omega) ⟨k, by omega⟩
    dsimp only at hs
    rw [show r+1-1 = r by omega, show (r-(r-2*k))/2 = k by omega,
      show k-(k-j) = j by omega, show j-(j-i) = i by omega,
      show j-i+(k-j) = k-i by omega] at hs
    exact hs hd ht
  push Not at ho
  have ha := Nat.not_odd_iff_even.mp ho.1
  have hb := Nat.not_odd_iff_even.mp ho.2
  by_cases hne : j-i ≠ k-j
  · have hd := transfer (r+2) i (k-i) (r-2*k+2) (Nat.dist (j-i) (k-j)) (by omega)
      (by rw [mul_comm]; exact unequal_shift r i j k hij hjk (by omega) hap' ha hb)
    have hs := h2 (j-i) (k-j) (r-2*k) (r+2) (by omega) (by omega) ha hb hne
      (by omega) (by omega) ⟨k, by omega⟩
    dsimp only at hs
    rw [show r+2-2 = r by omega, show (r-(r-2*k))/2 = k by omega,
      show k-(k-j) = j by omega, show j-(j-i) = i by omega,
      show j-i+(k-j) = k-i by omega] at hs
    exact hs hd ht
  · have he := not_ne_iff.mp hne
    have hd := transfer (r+3) i (k-i) (r-2*k+3) (2*(j-i)^2) (by omega)
      (by rw [mul_comm]; exact equal_shift r i j k hij hjk (by omega) hap' ha he)
    have hs := h3 (j-i) (r-2*k) (r+3) (by omega) ha (hsmall he)
      (by omega) (by omega) ⟨k, by omega⟩
    dsimp only at hs
    rw [show r+3-3 = r by omega, show (r-(r-2*k))/2 = k by omega,
      show k-(j-i) = j by omega, show j-(j-i) = i by omega,
      show j-i+(j-i) = k-i by omega] at hs
    rw [he] at hs hd ht
    rw [show r+3-1 = r+2 by omega] at hs
    exact hs hd ht

end OMA.R_oeis_a062730_R1_H2_R1
