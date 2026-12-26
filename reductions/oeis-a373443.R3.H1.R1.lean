import OMAReductions.R_oeis_a373443_R3
-- Reduction oeis-a373443.R3.H1.R1 of step oeis-a373443.R3.H1
-- Credit: @MonMothma1ABY

/-!
# From ordinary and twisted prime weights to the finiteness criterion for A373443

Source: https://oeis.org/A373443
Source: https://github.com/lefttosolve2/open-math-agents/pull/368903
Source: https://arxiv.org/abs/1002.0442
Source: https://arxiv.org/abs/1312.4463

Somu and Tran, Conjecture 13 for hexagonal numbers, and Duc Van Khanh Tran's
OEIS entry. Statement by darealpandaboi. The parent uses the multiplier method
of Ali Romman and congruence ideas of ddanila. See #362135, #367453 and #367472
for the earlier lifting and reflected-root arguments.

H1 is weaker than Dusart, Theorem 5.2. H2 bounds an ordinary sum of quadratic
characters over primes. A route to it on paper uses the real quadratic case
of Grenié and Molteni, Corollary 1.2. Both inequalities are explicit inputs.
We use neither as a theorem in this file.

For the primes in (x,16x/15] add their log weights to the character-weighted
sum. Nonsquares contribute zero, nonzero squares contribute twice their weight,
and primes dividing u cost at most log u in total. The endpoints are rounded
down in the natural numbers. An integer square u is handled by positivity.
-/

namespace OMA.R_oeis_a373443_R3_H1_R1
open Finset

/-- A uniform relative error bound on the ordinary Chebyshev function. -/
def H1 : Prop :=
  ∀ t : ℕ, 2^30 ≤ t → |Chebyshev.theta t - (t : ℝ)| ≤ (t : ℝ)/500

/-- A uniform bound on the twisted Chebyshev sum. The numerator of
the Jacobi symbol is nonsquare and can vary with the endpoint. -/
def H2 : Prop :=
  ∀ t u : ℕ, 2^30 ≤ t → u%8 = 1 → u ≤ 1024*t^6 → ¬ IsSquare u →
    |∑ p ∈ Nat.primesLE t, (jacobiSym (u : ℤ) p : ℝ)*Real.log p| ≤ (t : ℝ)/38

/-- Primes at which the character vanishes cost at most log u in total. -/
lemma zero_cost {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) {u : ℕ} (hu : 0 < u) :
    ∑ p ∈ P with jacobiSym (u : ℤ) p = 0, Real.log p ≤ Real.log u := by
  have sub : P.filter (fun p => jacobiSym (u : ℤ) p = 0) ⊆ u.primeFactors := by
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    let _ : Fact p.Prime := ⟨pr p mem⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff] at h
    refine Nat.mem_primeFactors.mpr ⟨pr p mem, ?_, hu.ne'⟩
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
  have pos : ∀ p ∈ u.primeFactors, 0 < (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  calc
    _ ≤ ∑ p ∈ u.primeFactors, Real.log p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (∏ p ∈ u.primeFactors, (p : ℝ)) :=
      (Real.log_prod (fun p hp => (pos p hp).ne')).symm
    _ ≤ Real.log u := by
      apply Real.log_le_log (prod_pos pos)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u)

/-- Splitting according to the three possible character values. -/
lemma three_values (P : Finset ℕ) (u : ℕ) :
    (∑ p ∈ P, Real.log p) + (∑ p ∈ P, (jacobiSym (u : ℤ) p : ℝ)*Real.log p) =
    2 * (∑ p ∈ P with jacobiSym (u : ℤ) p = 1, Real.log p) +
      ∑ p ∈ P with jacobiSym (u : ℤ) p = 0, Real.log p := by
  rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  rcases jacobiSym.trichotomy (u : ℤ) p with h|h|h <;> simp [h, two_mul]

/-- Lower bound for the combined weight on the short interval. The
principal character case is handled separately by positivity. -/
lemma interval_weight (hθ : H1) (hχ : H2) {x u : ℕ}
    (hx : 2^30 ≤ x) (hu : u%8 = 1) (cap : u ≤ 1024*x^6) :
    let P := Nat.primesLE (16*x/15) \ Nat.primesLE x
    (x : ℝ)/144 ≤ (∑ p ∈ P, Real.log p) +
      ∑ p ∈ P, (jacobiSym (u : ℤ) p : ℝ)*Real.log p := by
  let y := 16*x/15
  intro P
  have xy : x ≤ y := by unfold y; omega
  have inc := Nat.primesLE_mono xy
  have high : 16*(x:ℝ) ≤ 15*(y:ℝ)+14 := by
    exact_mod_cast (show 16*x ≤ 15*y+14 by unfold y; omega)
  have big : (2:ℝ)^30 ≤ (x:ℝ) := by exact_mod_cast hx
  have first : (y:ℝ) - (y:ℝ)/500 - ((x:ℝ)+(x:ℝ)/500) ≤ ∑ p ∈ P, Real.log p := by
    unfold P
    rw [sum_sdiff_eq_sub inc, ← Chebyshev.theta_eq_sum_primesLE_log,
      ← Chebyshev.theta_eq_sum_primesLE_log]
    linarith only [(abs_le.mp (hθ x hx)).2, (abs_le.mp (hθ y (hx.trans xy))).1]
  by_cases sq : IsSquare u
  · have hχ0 : 0 ≤ ∑ p ∈ P, (jacobiSym (u : ℤ) p : ℝ)*Real.log p := by
      obtain ⟨v,rfl⟩ := sq
      apply sum_nonneg
      intro p _
      apply mul_nonneg _ (Real.log_natCast_nonneg p)
      rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      exact mul_self_nonneg _
    linarith only [high,big,first,hχ0]
  have second : -((y:ℝ)/38) - (x:ℝ)/38 ≤
      ∑ p ∈ P, (jacobiSym (u : ℤ) p : ℝ)*Real.log p := by
    unfold P
    rw [sum_sdiff_eq_sub inc]
    have capy : u ≤ 1024*y^6 := cap.trans (by gcongr)
    linarith only [(abs_le.mp (hχ x u hx hu cap sq)).2,
      (abs_le.mp (hχ y u (hx.trans xy) hu capy sq)).1]
  linarith only [big,high,first,second]

/-- Lift a nonzero square by one prime power using a single linear correction. -/
theorem lift_square {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : ¬p ∣ u)
    (hs : IsSquare (u : ZMod p)) : IsSquare (u : ZMod (p^2)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx⟩ := hs
  let a := x.val
  have ha : ((a*a : ℕ) : ZMod p) = u := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx]
  have ca : a.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    apply hu
    rw [← ZMod.natCast_eq_zero_iff, ← ha]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left bad a)
  have cop : (2*a).Coprime (p^2) :=
    ((Nat.coprime_two_left.mpr ho).mul_left ca).pow_right _
  let w := ZMod.unitOfCoprime (2*a) cop
  let y : ZMod (p^2) := ↑w⁻¹
  have hy : 2*(a : ZMod (p^2))*y = 1 := by
    simpa only [w, y, ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_ofNat] using w.mul_inv
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp ha
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm)
  have h := congrArg (Int.cast : ℤ → ZMod (p^2)) hz
  push_cast at h
  have zero : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  refine ⟨a + p*z*y, ?_⟩
  linear_combination h - (p*z)*hy - (z*y)^2*zero

lemma log_budget {x : ℕ} (h : 2^30 ≤ x) :
    (8 * Real.sqrt x + 7) * Real.log (2 * (x : ℝ)) < (x : ℝ)/144 := by
  have hx : (2 : ℝ)^30 ≤ (x : ℝ) := by exact_mod_cast h
  have hs : 32768 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num at hx ⊢
    exact hx
  let z := Real.sqrt x / 32768
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32768)).2
    simpa using hs
  have zp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have factor : 2 * (x : ℝ) = (2 : ℝ)^31 * z^2 := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have budget : Real.log (2 * (x : ℝ)) ≤ 22 * z := by
    rw [factor, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos zp, hz]
  calc
    _ ≤ (8 * Real.sqrt x + 7) * (22 * z) :=
      mul_le_mul_of_nonneg_left budget (by positivity)
    _ < (x : ℝ)/144 := by
      rw [show Real.sqrt x = 32768 * z by dsimp [z]; ring]
      nlinarith only [factor, hz, sq_nonneg (z-1)]

lemma cap_log {u x : ℕ} (pos : 0 < u) (cap : u ≤ 1024*x^6) (hx : 2^30 ≤ x) :
    Real.log u ≤ 7*Real.log (2*(x:ℝ)) := by
  have hu : u ≤ (2*x)^7 := by
    calc
      u ≤ 1024*x^6 := cap
      _ ≤ (128*x)*x^6 := Nat.mul_le_mul_right _ (by omega)
      _ = (2*x)^7 := by ring
  have hreal : (u:ℝ) ≤ (2*(x:ℝ))^7 := by exact_mod_cast hu
  have h := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at h
  norm_num at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a373443_R3.H1 := by
  intro hθ hχ x u hx hu cap
  let P := Nat.primesLE (16*x/15) \ Nat.primesLE x
  let A := P.filter (fun p => jacobiSym (u:ℤ) p = 1)
  have pos : 0 < u := by omega
  have spec : ∀ p ∈ P, p.Prime ∧ x < p ∧ 15*p ≤ 16*x := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hm
    have gt : x < p :=
      lt_of_not_ge (fun he => hn (Nat.mem_primesLE.mpr ⟨he,pr⟩))
    exact ⟨pr,gt,by omega⟩
  refine ⟨A,?_,?_⟩
  · have bound := interval_weight hθ hχ hx hu cap
    change (x:ℝ)/144 ≤ (∑ p ∈ P, Real.log p) +
      ∑ p ∈ P, (jacobiSym (u:ℤ) p : ℝ)*Real.log p at bound
    rw [three_values] at bound
    have zero := zero_cost (P := P) (fun p h => (spec p h).1) pos
    have main_sum : ∑ p ∈ A, Real.log p ≤ A.card • Real.log (2*(x:ℝ)) := by
      apply sum_le_card_nsmul
      intro p hp
      obtain ⟨pr,_,h⟩ := spec p (mem_filter.mp hp).1
      apply Real.log_le_log (by exact_mod_cast pr.pos)
      exact_mod_cast (show p ≤ 2*x by omega)
    rw [nsmul_eq_mul] at main_sum
    by_contra! h
    have hc : (A.card:ℝ)^2 ≤ 16*(x:ℝ) := by exact_mod_cast h
    have count : (A.card:ℝ) ≤ 4 * Real.sqrt x := by
      have eq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) x)
      nlinarith [Real.sqrt_nonneg (x:ℝ)]
    have cost := cap_log pos cap hx
    have nonneg : 0 ≤ Real.log (2*(x:ℝ)) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 2*x by omega))
    have big := log_budget hx
    have cmp := mul_le_mul_of_nonneg_right count nonneg
    unfold A at main_sum cmp
    linarith only [bound,zero,cost,main_sum,cmp,big]
  · intro p hp
    obtain ⟨mem,one⟩ := mem_filter.mp hp
    obtain ⟨pr,gt,le⟩ := spec p mem
    let _ : Fact p.Prime := ⟨pr⟩
    have odd := pr.odd_of_ne_two (by omega)
    refine ⟨odd,gt,le,lift_square pr odd ?_ ?_⟩
    · intro h
      have z : jacobiSym (u:ℤ) p = 0 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
        simpa using (ZMod.natCast_eq_zero_iff u p).mpr h
      omega
    · simpa using ZMod.isSquare_of_jacobiSym_eq_one one

end OMA.R_oeis_a373443_R3_H1_R1
