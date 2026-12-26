import OMAReductions.R_oeis_a282058_R2_H1_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/61fbbe4c219aa2709954c1f24ffa6231d2a696a6/reductions/OeisA281976.conjecture.R2.H2.R1.lean#L202-L273
-- Credit: @qadmium (zero_balance, divisor pairing idea), @eskrishnaram-ai (divisor character identities)
-- Credit: @AlbertYe2 (the imported conversion lemma)

/-!
Put D = 8n+1. For each x with D-x² = 16m and m = 1 mod 4, pair the
complementary divisors in the sum of the character modulo four. A failed
two-square condition gives exact cancellation. Reversing the summations
leaves a question about the counts of quadratic roots in initial intervals.
The period 32d works even for odd d, since shifting by 32 preserves x²
modulo 64. The cutoffs x²+16d²+t ≤ D for t=0,1 count each complementary
pair twice and a square's middle divisor once. Theorem score_iff proves
the exact positivity criterion for every n. What remains is to prove a
strict bias in these weighted counts for each of the two families.
-/

namespace OMA.R_oeis_a282058_R2_H1_R1_H2_R2
open OMA.S_oeis_a282058 Finset

/-- The case ramified at five. The two scores count the closed and open
intervals respectively, so a boundary point appears exactly once. -/
def H1 : Prop :=
  ∀ n : ℕ, 1029 < n → Squarefree (8*n+1) → (8*n+1)%5 = 0 →
  let D := 8*n+1
  let score (t : ℕ) := ∑ d ∈ Icc 1 (D.sqrt/4), ZMod.χ₄ d *
      ((∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
        ((D-(16*d*d+t)).sqrt+32*d-r)/(32*d) : ℕ) : ℤ)
  0 < score 0 + score 1

/-- The two nonsquare classes at five. -/
def H2 : Prop :=
  ∀ n : ℕ, 1029 < n → Squarefree (8*n+1) → ((8*n+1)%5 = 2 ∨ (8*n+1)%5 = 3) →
  let D := 8*n+1
  let score (t : ℕ) := ∑ d ∈ Icc 1 (D.sqrt/4), ZMod.χ₄ d *
      ((∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
        ((D-(16*d*d+t)).sqrt+32*d-r)/(32*d) : ℕ) : ℤ)
  0 < score 0 + score 1

theorem from_squares {n x m : ℕ} (e : 8*n+1 = x^2 + 16*m)
    (mod4 : m%4 = 1) (sum : ∃ a b : ℕ, m = a^2 + b^2) :
    IsTriPlusTwoOddSq n := by
  obtain ⟨a,b,rfl⟩ := sum
  have sq (y : ℕ) : y^2%4 = y%2 := by
    rw [sq, Nat.mul_mod]
    have t : ∀ i : Fin 4, i.val*i.val%4 = i.val%2 := by decide
    have := t ⟨y%4,by omega⟩
    simp only at this
    omega
  rw [Nat.add_mod, sq, sq] at mod4
  have odd : (x : ℤ)%2 = 1 := by have := sq x; omega
  have eq : (x:ℤ)^2 + (4*(a:ℤ))^2 + (4*(b:ℤ))^2 =
      (1:ℤ)^2 * (8*(n:ℤ)+1) := by
    have e' : 8*(n:ℤ)+1 = (x:ℤ)^2 + 16*((a:ℤ)^2+(b:ℤ)^2) := by exact_mod_cast e
    rw [e']
    ring
  suffices IsTriPlusTwoOddSq ((1^2*(8*n+1))/8) by
    rwa [show 1^2*(8*n+1)/8 = n by omega] at this
  by_cases ha : a%2 = 0
  · exact OMA.A282058.convert odd (by omega) (by omega) eq
  · apply OMA.A282058.convert (x := x) (y := 4*(b:ℤ)) (z := 4*(a:ℤ)) odd
      (by omega) (by omega)
    linear_combination eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a057655.R1.H1.lean#L39-L47 (via LTS Wiki)
private lemma divSumChi4_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    (∑ d ∈ (m*n).divisors, ZMod.χ₄ d) = (∑ d ∈ m.divisors, ZMod.χ₄ d) * (∑ d ∈ n.divisors, ZMod.χ₄ d) := by
  rw [hmn.divisors_mul, Finset.sum_map]
  change ∑ p ∈ (m.divisors ×ˢ n.divisors).attach, ZMod.χ₄ ((↑(p.1.1 * p.1.2) : ZMod 4)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors) (f := fun p => ZMod.χ₄ (↑(p.1 * p.2) : ZMod 4)),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.cast_mul, map_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a057655.R1.H1.lean#L49-L53 (via LTS Wiki)
private lemma divSumChi4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p^k).divisors, ZMod.χ₄ d) = ∑ j ∈ Finset.range (k + 1), (ZMod.χ₄ p) ^ j := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ZMod.χ₄ (↑(p^j) : ZMod 4) = (ZMod.χ₄ p)^j
  rw [Nat.cast_pow,map_pow]

private lemma zero_balance (r : ℕ) (h : ¬ ∃ x y : ℕ, r=x^2+y^2) :
    (∑ d ∈ r.divisors, ZMod.χ₄ d) = 0 := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  obtain ⟨pp,_,hr⟩ := Nat.mem_primeFactors.mp hp
  rw [← Nat.factorization_def r pp] at ho
  have ev : Even (r.factorization p + 1) := by rw [Nat.even_add_one]; exact ho
  have hm := divSumChi4_mul ((Nat.coprime_ordCompl pp hr).pow_left (r.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self, divSumChi4_prime_pow pp, ZMod.χ₄_nat_three_mod_four h4] at hm
  have he := geom_sum_mul (-1 : ℤ) (r.factorization p + 1)
  rw [ev.neg_one_pow] at he
  have hz : ∑ i ∈ Finset.range (r.factorization p + 1), (-1 : ℤ)^i = 0 := by omega
  rw [hm,hz,zero_mul]


theorem positive_balance (m : ℕ) (odd : m%2 = 1) (rep : ∃ x y : ℕ, m=x^2+y^2) :
    0 < ∑ d ∈ m.divisors, ZMod.χ₄ d := by
  have rep' : ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (m.factorization q) := by
    intro q hq h
    rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hq)]
    exact Nat.eq_sq_add_sq_iff.mp rep q hq h
  clear rep
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => simp
  | prime_pow_mul a p k hp nd hk ih =>
    have cop := (hp.coprime_iff_not_dvd.mpr nd).pow_left k
    have nz : p^k*a ≠ 0 := by omega
    have oa : a%2=1 := by
      rw [Nat.mul_mod] at odd
      by_contra h
      rw [show a%2=0 by omega, mul_zero] at odd
      omega
    have op : p%2=1 := by
      by_contra h
      have dv : 2 ∣ p^k*a := dvd_mul_of_dvd_left
        ((Nat.dvd_of_mod_eq_zero (by omega : p%2=0)).trans (dvd_pow_self p hk.ne')) _
      rw [Nat.mod_eq_zero_of_dvd dv] at odd
      omega
    have eq := Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega : a ≠ 0)
    have good : 0 < ∑ d ∈ a.divisors, ZMod.χ₄ d := by
      apply ih oa
      intro q hq h3
      have h := rep' q (Nat.primeFactors_mono (dvd_mul_left a (p^k)) nz hq) h3
      have nq : p ≠ q := by
        rintro rfl
        exact nd (Nat.dvd_of_mem_primeFactors hq)
      simpa [eq, hp.factorization_pow, nq, Ne.symm nq] using h
    rw [divSumChi4_mul cop, divSumChi4_prime_pow hp]
    apply mul_pos _ good
    rcases show p%4=1 ∨ p%4=3 by omega with h|h
    · simp [ZMod.χ₄_nat_one_mod_four h]
    have ev : Even k := by
      have hmem := Nat.mem_primeFactors.mpr
        ⟨hp,dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') a,nz⟩
      have h' := rep' p hmem h
      simpa [eq, hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd nd] using h'
    rw [ZMod.χ₄_nat_three_mod_four h]
    have e := geom_sum_mul (-1 : ℤ) (k+1)
    rw [pow_succ,ev.neg_one_pow] at e
    omega

theorem paired_divisors (r : ℕ) (hr : r%4=1) :
    (∑ d ∈ r.divisors with d*d ≤ r, ZMod.χ₄ d) +
    (∑ d ∈ r.divisors with d*d < r, ZMod.χ₄ d) =
    ∑ d ∈ r.divisors, ZMod.χ₄ d := by
  let f (d : ℕ) := if d*d < r then ZMod.χ₄ d else 0
  rw [sum_filter, sum_filter]
  change _ + r.divisors.sum f = _
  rw [← Nat.sum_div_divisors r f, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  have hdv := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have prod := Nat.div_mul_cancel hdv
  have comp : ZMod.χ₄ ((r/d : ℕ) : ZMod 4) = ZMod.χ₄ d := by
    have hh : r/d%4 = d%4 := by
      have h4 := congrArg (fun a : ℕ => a%4) prod
      change r/d*d%4 = r%4 at h4
      rw [Nat.mul_mod,hr] at h4
      have tab : ∀ x y : Fin 4, x.val * y.val % 4 = 1 → x.val = y.val := by decide
      exact tab ⟨_,Nat.mod_lt (r/d) (by decide)⟩ ⟨_,Nat.mod_lt d (by decide)⟩ h4
    rw [ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₄_nat_eq_if_mod_four,hh]
    have hp : r / d % 2 = d % 2 := by omega
    rw [hp]
  have pos : 0 < r/d := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hd0
  rcases le_or_gt d (r/d) with h|h
  · have a : d*d ≤ r := (Nat.mul_le_mul_right d h).trans_eq prod
    have b : ¬ (r/d)*(r/d) < r := not_lt.mpr (prod.symm.trans_le (Nat.mul_le_mul_left _ h))
    simp [a,f,b]
  · have a : ¬ d*d ≤ r := not_le.mpr (prod.symm.trans_lt (Nat.mul_lt_mul_of_pos_right h hd0))
    have b : (r/d)*(r/d) < r := (Nat.mul_lt_mul_of_pos_left h pos).trans_eq prod
    unfold f
    rw [if_neg a, if_pos b, zero_add, comp]

theorem row_sum {D x : ℕ} (hx : x^2 ≤ D) :
    let row (t : ℕ) := ∑ d ∈ Icc 1 (D.sqrt/4) with
      (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d) ∧ x^2+16*d*d+t ≤ D,
      ZMod.χ₄ d
    row 0 + row 1 = if (x^2+16)%64 = D%64 then
      ∑ d ∈ ((D-x^2)/16).divisors, ZMod.χ₄ (d : ℕ) else 0 := by
  intro row
  by_cases good : (x^2+16)%64 = D%64
  · let m := (D-x^2)/16
    have eq : D = x^2 + 16*m := by unfold m; omega
    have hm : m%4 = 1 := by unfold m; omega
    have filters (t : ℕ) (ht : t ≤ 1) : row t =
        ∑ d ∈ m.divisors with d*d+t ≤ m, ZMod.χ₄ d := by
      unfold row
      congr 1
      ext d
      have dvd : x^2%(16*d) = D%(16*d) ↔ d ∣ m := by
        change x^2 ≡ D [MOD 16*d] ↔ _
        rw [Nat.modEq_iff_dvd' hx, show D-x^2 = 16*m by omega,
          Nat.mul_dvd_mul_iff_left (by decide)]
      rw [mem_filter, mem_Icc, dvd, mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_,_,dv,bd⟩
        rw [mul_assoc 16] at bd
        exact ⟨⟨dv,by omega⟩,by omega⟩
      · rintro ⟨⟨dv, nz⟩,lt⟩
        have pd := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz)
        have bound : d*4 ≤ D.sqrt := Nat.le_sqrt.mpr (by nlinarith only [eq,lt,sq_nonneg x])
        exact ⟨⟨pd, (Nat.le_div_iff_mul_le (by decide)).mpr bound⟩,good,dv,
          by rw [mul_assoc 16]; omega⟩
    rw [filters 0 (by decide),filters 1 (by decide),if_pos good]
    exact paired_divisors m hm
  · simp [row,good]

theorem progression_count (N q r : ℕ) (hq : 0 < q) (hr : r < q) :
    ((range (N+1)).filter (fun x => x%q = r)).card = (N+q-r)/q := by
  rw [← card_range ((N+q-r)/q)]
  refine card_bij' (fun x _ => x/q) (fun i _ => r + i*q) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, er⟩ := mem_filter.mp hx
    rw [mem_range] at hx ⊢
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq]
    have := Nat.div_add_mod' x q
    rw [Nat.succ_mul]
    omega
  · intro i hi
    rw [mem_range] at hi
    have h := (Nat.le_div_iff_mul_le hq).mp (show i+1 ≤ (N+q-r)/q from hi)
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [add_mul, one_mul] at h; omega), by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · intro x hx
    rw [← (mem_filter.mp hx).2, add_comm]
    exact Nat.div_add_mod' _ _
  · intro i _
    rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr, zero_add]

theorem square_mod_64 (x d : ℕ) :
    ((x%(32*d))^2+16)%64 = (x^2+16)%64 := by
  let r := x % (32*d)
  let k := d * (x / (32*d))
  have de : x = r+32*k := by
    dsimp [r,k]
    rw [← mul_assoc]
    exact (Nat.mod_add_div _ _).symm
  have eq : x^2+16 = (r^2+16) + 64*(r*k+16*k^2) := by
    conv => lhs; rw [de]
    ring
  rw [eq, Nat.add_mul_mod_self_left]

theorem roots (D d N : ℕ) (hd : 0 < d) :
    ((range (N+1)).filter (fun x =>
      (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d))).card =
    ∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
      (N+32*d-r)/(32*d) := by
  let q := 32*d
  let P (x : ℕ) := (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d)
  have hq : 0 < q := by unfold q; omega
  have period (x : ℕ) : P (x%q) ↔ P x := by
    have same : x%q ≡ x [MOD 16*d] := Nat.mod_mod_of_dvd x
      (show 16*d ∣ q from ⟨2, by unfold q; omega⟩)
    have sq : (x%q)^2%(16*d) = x^2%(16*d) := same.pow 2
    dsimp only [P]
    rw [sq, show ((x%q)^2+16)%64 = (x^2+16)%64 from square_mod_64 x d]
  have maps : ∀ x ∈ (range (N+1)).filter P, x%q ∈ (range q).filter P :=
    fun x h => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      (period x).mpr (mem_filter.mp h).2⟩
  rw [card_eq_sum_card_fiberwise (f := fun x => x%q) maps]
  refine sum_congr rfl ?_
  intro r hr
  have e : (((range (N+1)).filter P).filter (fun x => x%q = r)) =
      (range (N+1)).filter (fun x => x%q = r) := by
    rw [filter_filter]
    refine filter_congr ?_
    intro x _
    exact and_iff_right_of_imp (fun h => (period x).mp (h.symm ▸ (mem_filter.mp hr).2))
  rw [e]
  exact progression_count N q r hq (mem_range.mp (mem_filter.mp hr).1)

theorem column (D t d : ℕ) (hd : d ∈ Icc 1 (D.sqrt/4)) (odd : D%2 = 1) (ht : t ≤ 1) :
    ((range (D.sqrt+1)).filter (fun x =>
      (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d) ∧ x^2+16*d*d+t ≤ D)).card =
    ∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
      ((D-(16*d*d+t)).sqrt+32*d-r)/(32*d) := by
  obtain ⟨pos, le⟩ := mem_Icc.mp hd
  have h := Nat.le_sqrt.mp ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp le)
  have bd : 16*d*d+t ≤ D := by
    have hh : 16*d*d ≤ D := by nlinarith
    rw [mul_assoc 16] at hh ⊢
    omega
  rw [← roots D d _ pos]
  congr 1
  ext x
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_sqrt, sq]
  omega

theorem score_rows {n D : ℕ} (e : D = 8*n+1)
    (t : ℕ) (ht : t ≤ 1) :
    (∑ d ∈ Icc 1 (D.sqrt/4), ZMod.χ₄ d *
      ((∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
        ((D-(16*d*d+t)).sqrt+32*d-r)/(32*d) : ℕ) : ℤ)) =
    ∑ x ∈ range (D.sqrt+1), ∑ d ∈ Icc 1 (D.sqrt/4) with
      (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d) ∧ x^2+16*d*d+t ≤ D,
      ZMod.χ₄ d := by
  let X := range (D.sqrt+1)
  let J := Icc 1 (D.sqrt/4)
  let f (d x : ℕ) : ℤ :=
    if (x^2+16)%64 = D%64 ∧ x^2%(16*d) = D%(16*d) ∧ x^2+16*d*d+t ≤ D
    then ZMod.χ₄ d else 0
  have z : (∑ d ∈ J, ∑ x ∈ X, f d x) = ∑ x ∈ X, ∑ d ∈ J, f d x := sum_comm
  refine Eq.trans ?_ (Eq.trans z ?_)
  · apply sum_congr rfl
    intro d hd
    rw [← column D t d hd (by omega) ht]
    dsimp only [f,X]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  · apply sum_congr rfl
    intro x _
    rw [sum_filter]

/-- Positivity characterizes representation, without any size, squarefreeness
or congruence assumptions on the input. -/
theorem score_iff (n : ℕ) :
    let D := 8*n+1
    let score (t : ℕ) := ∑ d ∈ Icc 1 (D.sqrt/4), ZMod.χ₄ d *
      ((∑ r ∈ range (32*d) with (r^2+16)%64 = D%64 ∧ r^2%(16*d) = D%(16*d),
        ((D-(16*d*d+t)).sqrt+32*d-r)/(32*d) : ℕ) : ℤ)
    0 < score 0 + score 1 ↔ IsTriPlusTwoOddSq n := by
  intro D score
  let X := range (D.sqrt+1)
  let f (x : ℕ) : ℤ := if (x^2+16)%64 = D%64 then
      ∑ d ∈ ((D-x^2)/16).divisors, ZMod.χ₄ (d : ℕ) else 0
  have le (x : ℕ) (hx : x ∈ X) : x^2 ≤ D := by
    rw [sq, ← Nat.le_sqrt]
    exact Nat.le_of_lt_succ (mem_range.mp hx)
  have eq : score 0 + score 1 = ∑ x ∈ X, f x := by
    unfold score
    rw [score_rows (n:=n) (D:=D) rfl 0 (by decide),
        score_rows (n:=n) (D:=D) rfl 1 (by decide), ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    exact row_sum (le x hx)
  rw [eq]
  constructor
  · intro pos
    by_contra bad
    have z : (∑ x ∈ X, f x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have := le x hx
      unfold f
      split
      · rename_i good
        exact zero_balance _ (fun rep => bad (from_squares (n:=n) (x:=x) (m:=(D-x^2)/16)
          (by change D = _; omega) (by omega) rep))
      · rfl
    omega
  · rintro ⟨k,i,j,he⟩
    apply sum_pos'
    · intro x hx
      have := le x hx
      unfold f
      split
      · rename_i good
        by_cases rep : ∃ a b : ℕ, (D-x^2)/16 = a^2+b^2
        · exact (positive_balance _ (by omega) rep).le
        exact (zero_balance _ rep).symm.le
      · exact le_refl _
    · let x := 2*k+1
      let w := i-j+(j-i)
      let m := (i+j+1)^2 + w^2
      have sqd : w^2 + 2*i*j = i^2+j^2 := by
        rcases le_total i j with h|h
        · have t : j = i+w := by unfold w; omega
          rw [t]; ring
        · have t : i = j+w := by unfold w; omega
          rw [t]; ring
      have odd (a : ℕ) : (2*a+1)^2 = 8*(a*(a+1)/2)+1 := by
        have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
        nlinarith
      have aux : 2*m = (2*i+1)^2+(2*j+1)^2 := by unfold m; nlinarith only [sqd]
      have e : D = x^2+16*m := by unfold D x; rw [he,odd k]; omega
      have hmod : m%4=1 := by have := odd i; have := odd j; omega
      refine ⟨x, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [← sq];omega))), ?_⟩
      unfold f
      rw [if_pos (by omega),show (D-x^2)/16 = m by omega]
      exact positive_balance m (by omega) ⟨i+j+1,w,rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a282058_R2_H1_R1.H2 := by
  intro h₁ h₂ n hn hs h₁' h₄'
  apply (score_iff n).mp
  by_cases h : (8*n+1)%5 = 0
  · exact h₁ n hn hs h
  · exact h₂ n hn hs (by omega)

end OMA.R_oeis_a282058_R2_H1_R1_H2_R2
