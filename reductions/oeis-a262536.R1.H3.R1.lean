import OMAReductions.R_oeis_a262536_R1

/-!
# Two finite tests per central power for Sun's difference conjecture

Factor the exponent first. For the remaining exponents, Bertrand's
postulate handles n ≥ 2z. For x > z the strict increment estimate
x^n - y^n > n(x-1)^(n-1) supplies a finite upper limit on x.

For each x in that range put r = floor((x^n-z^n)^(1/n)).
Only r and r+1 need testing. As y increases, x^n-y^n decreases,
so a single prime on each side of z^n suffices for all x and y.
The lower test also includes the preceding power to cover x < z.

Both prime existence tests are open. The reverse implication is proved
as necessary, so neither test adds a conjectural prime-gap bound.
-/

-- Reduction oeis-a262536.R1.H3.R1 of step oeis-a262536.R1.H3
-- Credit: @kumagi

namespace OMA.R_oeis_a262536_R1_H3_R1

open OMA.S_oeis_a262536 Finset

/-- One prime below the central power, above the preceding power and all
the lower boundary values. -/
def H1 : Prop := ∀ z n : ℕ, 2 ≤ z → 3 < n → n < 2*z →
    (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) →
    ∃ p : ℕ, p.Prime ∧ p < z^n ∧ (z-1)^n < p ∧
      ∀ x ∈ Ioc z (Nat.nthRoot (n-1) ((2*z^n-1)/n) + 1),
        x^n - (Nat.nthRoot n (x^n-z^n) + 1)^n < p

/-- One prime above the central power and below all upper boundary values.
The strict test also rules out equality of a difference and the central power. -/
def H2 : Prop := ∀ z n : ℕ, 2 ≤ z → 3 < n → n < 2*z →
    (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) →
    ∃ p : ℕ, p.Prime ∧ z^n < p ∧ p ≤ 2*z^n ∧
      ∀ x ∈ Ioc z (Nat.nthRoot (n-1) ((2*z^n-1)/n) + 1),
        p < x^n - (Nat.nthRoot n (x^n-z^n))^n

theorem exponent (m : ℕ) (hm : 3 < m) :
    ∃ n : ℕ, 3 < n ∧ (n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime) ∧ n ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases pr : m.Prime
    · exact ⟨m,hm,Or.inr (Or.inr (Or.inr pr)),dvd_refl _⟩
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp pr
    by_cases h : 3 < a
    · obtain ⟨n,hn,hn',hd⟩ := ih a ha h
      exact ⟨n,hn,hn',hd.trans ⟨b,hab.symm⟩⟩
    by_cases h' : 3 < b
    · obtain ⟨n,hn,hn',hd⟩ := ih b hb h'
      exact ⟨n,hn,hn',hd.trans ⟨a,by rw [mul_comm,hab]⟩⟩
    refine ⟨m,hm,?_,dvd_refl _⟩
    interval_cases a <;> interval_cases b <;> norm_num at hab <;> omega

private lemma increment (a n : ℕ) (hn : 2 ≤ n) :
    a^n + n*a^(n-1) < (a+1)^n := by
  induction n, hn using Nat.le_induction with
  | base => simp only [show 2-1 = 1 by decide, pow_one]; nlinarith
  | succ n hn ih =>
    have h : a^(n-1)*a = a^n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have aux := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < a+1)
    rw [pow_succ a n, pow_succ (a+1) n, Nat.add_sub_cancel]
    linarith only [aux,congrArg (fun v => n*v) h, Nat.zero_le (n*a^(n-1))]

private lemma large_gap {a b : ℕ} (ha : 0 < a) (h : 2*a < b) :
    PrimeBetween a b := by
  obtain ⟨p,pp,hp,hp'⟩ := Nat.exists_prime_lt_and_le_two_mul a ha.ne'
  exact ⟨p,pp,Or.inl ⟨hp,hp'.trans_lt h⟩⟩

private lemma restricted (lower : H1) (upper : H2)
    (n x y z : ℕ) (hn : 3 < n) (kind : n = 4 ∨ n = 6 ∨ n = 9 ∨ n.Prime)
    (hxy : y < x) (hz : 0 < z) (hxz : x ≠ z) :
    PrimeBetween (x^n-y^n) (z^n) := by
  have hn0 : n ≠ 0 := by omega
  rcases lt_or_gt_of_ne hxz with left | right
  · have hz2 : 2 ≤ z := by omega
    by_cases tiny : n < 2*z
    · obtain ⟨p,pp,hp,ht,_⟩ := lower z n hz2 hn tiny kind
      have le := Nat.pow_le_pow_left (show x ≤ z-1 by omega) n
      exact ⟨p,pp,Or.inl ⟨by omega,hp⟩⟩
    have gain := increment x n (by omega)
    have jump : x^n < n*x^(n-1) := by
      calc
        _ = x*x^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have next := Nat.pow_le_pow_left (show x+1 ≤ z by omega) n
    have pos := Nat.pow_lt_pow_left hxy hn0
    exact large_gap (by omega) (by omega)
  · by_cases far : 2*z^n < x^n-y^n
    · obtain ⟨p,pp,hp⟩ := large_gap (by positivity) far
      exact ⟨p,pp,hp.symm⟩
    have gain := increment (x-1) n (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at gain
    have ly := Nat.pow_le_pow_left (show y ≤ x-1 by omega) n
    have near : n*(x-1)^(n-1) < 2*z^n := by omega
    have tiny : n < 2*z := by
      by_contra! h
      have bound := Nat.mul_le_mul h
        (Nat.pow_le_pow_left (show z ≤ x-1 by omega) (n-1))
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)] at bound
      exact near.not_ge bound
    have hz2 : 2 ≤ z := by omega
    have mem : x ∈ Ioc z (Nat.nthRoot (n-1) ((2*z^n-1)/n) + 1) := by
      refine mem_Ioc.mpr ⟨right,?_⟩
      apply Nat.le_add_of_sub_le
      rw [Nat.le_nthRoot_iff (by omega), Nat.le_div_iff_mul_le (by omega), mul_comm]
      omega
    by_cases side : y ≤ Nat.nthRoot n (x^n-z^n)
    · obtain ⟨p,pp,hp,_,all⟩ := upper z n hz2 hn tiny kind
      exact ⟨p,pp,Or.inr ⟨hp,(all x mem).trans_le
        (Nat.sub_le_sub_left (Nat.pow_le_pow_left side n) _)⟩⟩
    · obtain ⟨p,pp,hp,_,all⟩ := lower z n hz2 hn tiny kind
      have hside : Nat.nthRoot n (x^n-z^n)+1 ≤ y := by omega
      exact ⟨p,pp,Or.inl ⟨lt_of_le_of_lt
        (Nat.sub_le_sub_left (Nat.pow_le_pow_left hside n) _) (all x mem),hp⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a262536_R1.H3 := by
  intro lower upper m x y z hm hxy hz hxz
  obtain ⟨n,hn,kind,k,hk⟩ := exponent m hm
  have kn : k ≠ 0 := by intro h; simp [h] at hk; omega
  rw [hk, mul_comm n k, pow_mul, pow_mul, pow_mul]
  exact restricted lower upper n (x^k) (y^k) (z^k) hn kind
    (Nat.pow_lt_pow_left hxy kn) (by positivity)
    (fun e => hxz (Nat.pow_left_injective kn e))

/-- Necessity of the simultaneous tests. For each central power use the
largest prime below it and the smallest prime above it. -/
theorem necessary (sol : OMA.R_oeis_a262536_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro z n hz hn _ _
    have hn0 : n ≠ 0 := by omega
    have hz0 : 0 < z := by omega
    have prev := Nat.pow_lt_pow_left (show z-1 < z by omega) hn0
    obtain ⟨a,pa,ha⟩ := sol n (z-1) 0 z hn (by omega) hz0 (by omega)
    rw [zero_pow hn0,Nat.sub_zero] at ha
    let S := (range (z^n)).filter Nat.Prime
    have ma : a ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),pa⟩
    have ne : S.Nonempty := ⟨a,ma⟩
    let p := S.max' ne
    have mp : p ∈ S := max'_mem S ne
    obtain ⟨bp,pp⟩ := mem_filter.mp mp
    refine ⟨p,pp,mem_range.mp bp,lt_of_lt_of_le (by omega : (z-1)^n < a)
      (le_max' S a ma),?_⟩
    intro x hx
    have less := (mem_Ioc.mp hx).1
    let y := Nat.nthRoot n (x^n-z^n) + 1
    change x^n-y^n < p
    by_cases hy : y < x
    · have below : x^n-y^n < z^n := by
        have : x^n-z^n < y^n := Nat.lt_pow_nthRoot_add_one hn0 _
        omega
      obtain ⟨q,pq,hq⟩ := sol n x y z hn hy hz0 less.ne'
      have mq : q ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),pq⟩
      exact lt_of_lt_of_le (by omega : x^n-y^n < q) (le_max' S q mq)
    · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (by omega : x ≤ y) n)]
      exact pp.pos
  · intro z n hz hn _ _
    have hn0 : n ≠ 0 := by omega
    have hz0 : 0 < z := by omega
    have pos : 0 < z^n := by positivity
    obtain ⟨a,pa,ha,cap⟩ := Nat.exists_prime_lt_and_le_two_mul (z^n) pos.ne'
    have ex : ∃ q : ℕ, q.Prime ∧ z^n < q := ⟨a,pa,ha⟩
    refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
      (Nat.find_min' ex ⟨pa,ha⟩).trans cap,?_⟩
    intro x hx
    have less := (mem_Ioc.mp hx).1
    let y := Nat.nthRoot n (x^n-z^n)
    have xp := Nat.pow_lt_pow_left less hn0
    have hy : y < x := (Nat.nthRoot_lt_iff hn0).mpr (by omega)
    have above : z^n ≤ x^n-y^n := by
      have : y^n ≤ x^n-z^n := Nat.pow_nthRoot_le (.inl hn0)
      omega
    obtain ⟨q,pq,hq⟩ := sol n x y z hn hy hz0 less.ne'
    exact lt_of_le_of_lt (Nat.find_min' ex (m := q) ⟨pq,by omega⟩)
      (by omega : q < x^n-y^n)


end OMA.R_oeis_a262536_R1_H3_R1
