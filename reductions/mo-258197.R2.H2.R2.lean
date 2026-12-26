import OMAReductions.R_mo_258197_R2

-- Reduction mo-258197.R2.H2.R2 of step mo-258197.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_mo_258197_R2_H2_R2

open Finset
open ArithmeticFunction

/- The sufficient lower bound is expressed using only the two least common
multiples at the ends of the interval. Apart from the log of the upper
endpoint it costs just a harmonic sum up to the binary logarithm. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let U := n^2+n
    let L := n^2-n
    Real.log (U : ℝ) + (∑ e ∈ Ioc 1 (Nat.log 2 U), Real.log (U : ℝ) / (e:ℝ)) <
      Real.log (Nat.lcmUpto U : ℝ) - Real.log (Nat.lcmUpto L : ℝ)

/- The correction for proper prime powers. This part is proved below. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let U := n^2+n
    (∑ x ∈ Ioc (n^2-n) U with ¬ x.Prime, vonMangoldt x) ≤
      ∑ e ∈ Ioc 1 (Nat.log 2 U), Real.log (U : ℝ) / (e:ℝ)


theorem power_unique {n e a b : ℕ} (hn : 2 ≤ n) (he : 2 ≤ e)
    (ha : n^2-n < a^e) (ha' : a^e ≤ n^2+n)
    (hb : n^2-n < b^e) (hb' : b^e ≤ n^2+n) : a = b := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d+2 := ⟨e-2, by omega⟩
  have gap (x y : ℕ) (hx : n^2-n < x^(d+2)) (hy : y^(d+2) ≤ n^2+n)
      (hxy : x < y) : False := by
    have xpos : 0 < x := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hx
    have hsq : x^(d+2) ≤ (x^(d+1))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right xpos (by omega)
    have hlow : n ≤ x^(d+1) := by
      by_contra! h
      have hh : (x^(d+1))^2 + n ≤ n^2 := by
        nlinarith only [Nat.mul_le_mul_right n (show x^(d+1)+1 ≤ n from h),
          Nat.mul_le_mul_left (x^(d+1)) h.le]
      omega
    have hstep : x^(d+2) + 2 * x^(d+1) ≤ y^(d+2) := by
      calc
        _ ≤ x^d * (x+1)^2 := by
          rw [pow_add x d 2, pow_succ x d]
          nlinarith only [Nat.zero_le (x^d)]
        _ ≤ y^d * y^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _)
          (Nat.pow_le_pow_left hxy _)
        _ = y^(d+2) := (pow_add y d 2).symm
    have : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n hn
    omega
  exact le_antisymm (le_of_not_gt (gap b a hb ha')) (le_of_not_gt (gap a b ha hb'))

theorem row_embed (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.Ioc (n^2-n) (n^2+n)).filter Nat.Prime).card ≤
      ((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card := by
  have hsq : n + 2 ≤ n^2 := by nlinarith
  have hpar : n^2 % 2 = n % 2 := by
    rw [Nat.pow_mod]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun i : ℕ => n^2-n+1+2*i))
  intro p hp
  obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  have he : n^2-n+1+2*((p-(n^2-n))/2) = p := by omega
  exact Finset.mem_image.mpr ⟨(p-(n^2-n))/2,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he.symm ▸ hprime⟩, he⟩

theorem proper_powers : H2 := by
  classical
  intro n hn
  let U := n^2+n
  let L := n^2-n
  let A := (Ioc L U).filter (fun x => ¬x.Prime)
  let B := A.filter (fun x => vonMangoldt x ≠ 0)
  have hU : 1 ≤ (U : ℝ) := by
    exact_mod_cast (show 1 ≤ U by unfold U; omega)
  have repr (x : ℕ) (hx : x ∈ B) :
      ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e = x := by
    obtain ⟨hx',hv⟩ := mem_filter.mp hx
    have hnp := (mem_filter.mp hx').2
    obtain ⟨p,e,hp,he,hpx⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_ne_zero_iff.mp hv)
    refine ⟨p,e,hp,?_,hpx⟩
    by_contra! h
    rw [show e=1 by omega, pow_one] at hpx
    exact hnp (hpx ▸ hp)
  choose! p e hp he hpx using repr
  have limits {x : ℕ} (hx : x ∈ B) : L < (p x)^(e x) ∧ (p x)^(e x) ≤ U := by
    rw [hpx x hx]
    exact mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have inj : Set.InjOn e ↑B := by
    intro x hx y hy heq
    have ly := limits hy
    rw [← heq] at ly
    have hbase := power_unique hn (he x hx) (limits hx).1 (limits hx).2 ly.1 ly.2
    exact (hpx x hx).symm.trans (by rw [hbase,heq,hpx y hy])
  have sub : B.image e ⊆ Ioc 1 (Nat.log 2 U) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine mem_Ioc.mpr ⟨he x hx,Nat.le_log_of_pow_le (by decide) ?_⟩
    exact (Nat.pow_le_pow_left (hp x hx).two_le _).trans (limits hx).2
  have logpos : 0 ≤ Real.log (U:ℝ) := Real.log_nonneg hU
  change (∑ x ∈ A, vonMangoldt x) ≤ _
  calc
    _ = ∑ x ∈ B, vonMangoldt x :=
      (sum_filter_of_ne (p := fun x => vonMangoldt x ≠ 0) (fun _ _ h => h)).symm
    _ ≤ ∑ x ∈ B, Real.log (U:ℝ) / (e x : ℝ) := by
      apply sum_le_sum
      intro x hx
      have hpos : 0 < (e x : ℝ) := by exact_mod_cast (show 0 < e x from lt_of_lt_of_le (by decide) (he x hx))
      have ep : e x ≠ 0 := by have := he x hx; omega
      have pp : 0 < (p x : ℝ) := by exact_mod_cast (hp x hx).pos
      have hu := Real.log_le_log (pow_pos pp (e x)) (show (p x:ℝ)^(e x) ≤ (U:ℝ) by
        exact_mod_cast (limits hx).2)
      rw [Real.log_pow] at hu
      have hv : vonMangoldt x = Real.log (p x : ℝ) := by
        nth_rw 1 [← hpx x hx]
        rw [vonMangoldt_apply_pow ep,
          vonMangoldt_apply_prime (hp x hx)]
      rw [le_div_iff₀ hpos, hv, mul_comm]
      exact hu
    _ = ∑ i ∈ B.image e, Real.log (U:ℝ) / (i:ℝ) := (sum_image (f := fun i : ℕ => Real.log (U:ℝ) / (i:ℝ)) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => div_nonneg logpos (Nat.cast_nonneg _))

theorem row_mass (cost : H2) (n : ℕ) (hn : 2 ≤ n) :
    Chebyshev.psi ((n^2+n : ℕ) : ℝ) - Chebyshev.psi ((n^2-n : ℕ) : ℝ) ≤
      (((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card : ℝ) *
        Real.log ((n^2+n : ℕ) : ℝ) +
      (∑ e ∈ Ioc 1 (Nat.log 2 (n^2+n)), Real.log ((n^2+n : ℕ) : ℝ) / (e:ℝ)) := by
  let U := n^2+n
  let L := n^2-n
  have hLU : L ≤ U := by unfold L U; omega
  have hU : 1 ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by unfold U; omega)
  have split : Chebyshev.psi (U : ℝ) - Chebyshev.psi (L : ℝ) = ∑ x ∈ Ioc L U, vonMangoldt x := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast,
      ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLU, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact add_sub_cancel_left _ _
  rw [split, ← sum_filter_add_sum_filter_not (Ioc L U) Nat.Prime vonMangoldt]
  refine add_le_add ?_ (cost n hn)
  have h := sum_le_card_nsmul ((Ioc L U).filter Nat.Prime) (fun x => vonMangoldt x)
    (Real.log (U:ℝ)) (by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      rw [vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hx).2))
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast row_embed n hn) (Real.log_nonneg hU))

theorem main : H1 → H2 → OMA.R_mo_258197_R2.H2 := by
  intro lower cost n hn
  have inc := lower n hn
  dsimp only at inc
  rw [← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto] at inc
  have h := inc.trans_le (row_mass cost n (by omega))
  by_contra! hsmall
  have hcard : (((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card : ℝ) ≤ 1 := by
    exact_mod_cast (Nat.le_of_lt_succ hsmall)
  have hlog := Real.log_nonneg (show 1 ≤ ((n^2+n : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ n^2+n by omega))
  have hm := mul_le_mul_of_nonneg_right hcard hlog
  linarith


theorem rich_rows (N : ℕ) :
    ∃ n : ℕ, N < n ∧ (n : ℝ) < Chebyshev.psi ((n^2+n : ℕ) : ℝ) -
      Chebyshev.psi ((n^2-n : ℕ) : ℝ) := by
  by_contra! h
  let C := Chebyshev.psi ((N^2+N : ℕ) : ℝ)
  -- The left endpoint of each row is the right endpoint of the previous row.
  have upper (n : ℕ) (hn : N ≤ n) :
      Chebyshev.psi ((n^2+n : ℕ) : ℝ) ≤ C + ((n : ℝ)^2 + n) / 2 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have step := h (n+1) (by omega)
      have join : (n+1)^2 - (n+1) = n^2+n := Nat.sub_eq_of_eq_add (by ring)
      rw [join] at step
      push_cast at ih step ⊢
      linarith only [ih, step]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (max 30 C))
  obtain ⟨hnN, hn'⟩ := max_lt_iff.mp hn
  obtain ⟨hn30, hnC⟩ := max_lt_iff.mp hn'
  have hu := upper n (le_of_lt (by exact_mod_cast hnN))
  have hl := Chebyshev.psi_ge (n^2+n)
  push_cast at hu hl
  have hlog : Real.log ((n : ℝ)^2 + n + 1) ≤ 2 * n := by
    calc
      _ ≤ Real.log (((n : ℝ) + 1)^2) :=
        Real.log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ 2 * n := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  have hmain := mul_le_mul_of_nonneg_left
    (show (0.6 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ (n : ℝ)^2 + n by positivity)
  have hlarge := mul_le_mul_of_nonneg_right hn30.le (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hu, hl, hlog, hmain, hlarge, hnC, hn30]

theorem row_log_aux (n : ℕ) (hn : 1000 < n) :
    let k := Nat.log 2 (n^2+n)
    (k+1)^2 ≤ n ∧ Real.log ((n^2+n : ℕ) : ℝ) ≤ (k:ℝ)+1 := by
  let u := n^2+n
  let k := Nat.log 2 u
  have hu : 2^19 ≤ u := by
    unfold u
    nlinarith [Nat.pow_le_pow_left hn.le 2]
  have hu0 : 0 < u := lt_of_lt_of_le (by decide) hu
  have hk : 19 ≤ k := Nat.le_log_of_pow_le (by decide) hu
  have growth (j : ℕ) (hj : 19 ≤ j) : 2*(j+1)^4 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have hh := Nat.pow_le_pow_left (show 8*(j+2) ≤ 9*(j+1) by omega) 4
      rw [mul_pow, mul_pow] at hh
      rw [pow_succ 2 j]
      change 2*(j+2)^4 ≤ 2^j * 2
      omega
  have hkn : (k+1)^2 ≤ n := by
    have h : 2*(k+1)^4 ≤ n^2+n := (growth k hk).trans (Nat.pow_log_le_self 2 hu0.ne')
    by_contra! hh
    have hh' := Nat.pow_le_pow_left (show n+1 ≤ (k+1)^2 from hh) 2
    nlinarith only [h, hh', Nat.zero_le n]
  have hlog : Real.log (u : ℝ) ≤ (k:ℝ)+1 := by
    have hpow : u < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
    have htwo : Real.log 2 ≤ 1 := by
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
    calc
      _ ≤ Real.log ((2:ℝ)^(k+1)) :=
        Real.log_le_log (by exact_mod_cast hu0) (by exact_mod_cast hpow.le)
      _ = ((k:ℝ)+1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ (k:ℝ)+1 := mul_le_of_le_one_right (by positivity) htwo
  exact ⟨hkn,hlog⟩

theorem row_log (n : ℕ) (hn : 1000 < n) :
    Real.log ((n^2+n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨hsq,hl⟩ := row_log_aux n hn
  exact hl.trans (Real.le_sqrt_of_sq_le (by exact_mod_cast hsq))

theorem cost_small (n : ℕ) (hn : 1000 < n) :
    (∑ e ∈ Finset.Ioc 1 (Nat.log 2 (n^2+n)), Real.log ((n^2+n : ℕ) : ℝ) / (e:ℝ)) ≤
      (n:ℝ)/2 := by
  let k := Nat.log 2 (n^2+n)
  obtain ⟨hkn,hlog⟩ := row_log_aux n hn
  calc
    _ ≤ ∑ _e ∈ Finset.Ioc 1 k, ((k:ℝ)+1)/2 := by
      apply Finset.sum_le_sum
      intro e he
      have h2 : (2:ℝ) ≤ e := by exact_mod_cast (show 2 ≤ e from (Finset.mem_Ioc.mp he).1)
      exact (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ (e:ℝ))).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2)
    _ = ((k-1 : ℕ) : ℝ) * (((k:ℝ)+1)/2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    _ ≤ ((k:ℝ)+1) * (((k:ℝ)+1)/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show k-1 ≤ k+1 by omega)
    _ ≤ (n:ℝ)/2 := by
      have hh : ((k:ℝ)+1)^2 ≤ (n:ℝ) := by exact_mod_cast hkn
      nlinarith only [hh]

/- No hypothesis about primes in short intervals is used here. -/
theorem many_in_one_row (N : ℕ) :
    ∃ n : ℕ, N < n ∧
      (n:ℝ) < 2 * (((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card : ℝ) *
        Real.log ((n^2+n : ℕ) : ℝ) := by
  obtain ⟨n,hn,h⟩ := rich_rows (N+1000)
  have he := row_mass proper_powers n (by omega)
  have hc := cost_small n (by omega)
  exact ⟨n,by omega,by linarith only [h,he,hc]⟩

theorem unbounded_rows (K N : ℕ) :
    ∃ n : ℕ, N < n ∧ K < ((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card := by
  obtain ⟨n,hn,h⟩ := many_in_one_row (N+1000+(2*K)^2)
  refine ⟨n,by omega,?_⟩
  by_contra! hsmall
  have hs : (2*(K:ℝ))^2 ≤ (n:ℝ) := by exact_mod_cast (show (2*K)^2 ≤ n by omega)
  have hx := Real.le_sqrt_of_sq_le hs
  have hcard : (((Finset.range n).filter fun i => (n^2-n+1+2*i).Prime).card : ℝ) ≤ K :=
    by exact_mod_cast hsmall
  have hlog := Real.log_nonneg (show 1 ≤ ((n^2+n : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ n^2+n by omega))
  have hprod := mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 2)) hx)
    (row_log n (by omega)) hlog (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hprod
  exact h.not_ge hprod

theorem block_mass (N : ℕ) (hN : 1000 < N) :
    (5:ℝ)/4 * (N:ℝ)^2 < Chebyshev.psi (((2*N)^2+2*N : ℕ) : ℝ) -
      Chebyshev.psi ((N^2+N : ℕ) : ℝ) := by
  have hn : (1000 : ℝ) < N := by exact_mod_cast hN
  have hsq := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) N)
  have hlo := Chebyshev.psi_ge ((2*N)^2+2*N)
  have hhi := Chebyshev.psi_le
    (show (1 : ℝ) ≤ ((N^2+N : ℕ) : ℝ) by push_cast; nlinarith)
  have hr := row_log N hN
  push_cast at hlo hhi hr ⊢
  have hlog : Real.log ((2 * (N : ℝ))^2 + 2*N + 1) ≤ 4 * N := by
    calc
      _ ≤ Real.log ((2 * (N : ℝ) + 1)^2) :=
        Real.log_le_log (by positivity) (by nlinarith only [hn])
      _ ≤ 4 * N := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * (N : ℝ) + 1 by positivity)]
  have hs : Real.sqrt ((N:ℝ)^2 + N) ≤ (N:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hn]⟩
  have hsmall : Real.sqrt (N:ℝ) ≤ (N:ℝ)/30 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hn, hsq]⟩
  have herr : 2 * Real.sqrt ((N:ℝ)^2 + N) * Real.log ((N:ℝ)^2 + N) ≤
      2 * ((N:ℝ)+1) * ((N:ℝ)/30) := by
    exact (mul_le_mul_of_nonneg_left (hr.trans hsmall) (by positivity :
      0 ≤ 2 * Real.sqrt ((N:ℝ)^2 + N))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left
    (show (0.69:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ (2 * (N : ℝ))^2 + 2*N by positivity)
  have h4 := mul_le_mul_of_nonneg_right
    (show Real.log 4 ≤ (1.4:ℝ) by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9])
    (show 0 ≤ (N:ℝ)^2 + N by positivity)
  linarith only [hn, hsq, hlo, hhi, hlog, herr, h2, h4]

/- A quantitative unconditional conclusion. In every block N < n ≤ 2N,
more than N/(20 log(4N²+2N)) rows have over n/(4 log(n²+n)) primes.
For this theorem the conjectural hypothesis H1 is not needed. -/
set_option maxHeartbeats 1400000 in
theorem frequent_rows (N : ℕ) (hN : 1000 < N) :
    let count := fun n : ℕ => ((Finset.range n).filter
      fun i => (n^2-n+1+2*i).Prime).card
    let good := fun n : ℕ => (n:ℝ) < 4 * (count n : ℝ) * Real.log ((n^2+n : ℕ) : ℝ)
    (N:ℝ) < 20 * (((Ioc N (2*N)).filter good).card : ℝ) *
      Real.log (((2*N)^2+2*N : ℕ) : ℝ) := by
  intro count good
  let G := fun m => (Ioc N m).filter good
  let W := Real.log (((2*N)^2+2*N : ℕ) : ℝ)
  let A := fun m : ℕ => Chebyshev.psi ((m^2+m : ℕ) : ℝ)
  have hc (m : ℕ) : (count m:ℝ) ≤ m := by
    exact_mod_cast (Finset.card_filter_le (Finset.range m)
      (fun i => (m^2-m+1+2*i).Prime)).trans (by rw [Finset.card_range])
  have upper (m : ℕ) (hm : N ≤ m) (hm' : m ≤ 2*N) :
      A m - A N ≤ (3:ℝ)/8 * ((m:ℝ)^2 + m - ((N:ℝ)^2 + N)) +
        2 * N * W * ((G m).card:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => simp [G]
    | succ m hm ih =>
      have prev := ih (by omega)
      let n := m+1
      have step := row_mass proper_powers n (by unfold n; omega)
      have join : n^2-n = m^2+m := Nat.sub_eq_of_eq_add (by unfold n; ring)
      nth_rw 1 [join] at step
      change A n - A m ≤ (count n:ℝ) * Real.log ((n^2+n : ℕ) : ℝ) + _ at step
      have step' := step.trans (add_le_add le_rfl (cost_small n (by unfold n; omega)))
      have addcell : G (m+1) = if good n then insert n (G m) else G m := by
        have hI : Ioc N (m+1) = insert n (Ioc N m) := by
          ext x
          simp only [mem_Ioc, mem_insert, n]
          omega
        unfold G
        rw [hI, filter_insert]
      rw [addcell]
      by_cases hg : good n
      · rw [if_pos hg, card_insert_of_notMem (by simp [G,n])]
        have hl : Real.log ((n^2+n : ℕ) : ℝ) ≤ W := by
          have hh : n^2+n ≤ (2*N)^2+2*N := Nat.add_le_add (Nat.pow_le_pow_left hm' 2) hm'
          exact Real.log_le_log (by positivity) (by exact_mod_cast hh)
        have hnn := Real.log_nonneg (show 1 ≤ ((n^2+n : ℕ) : ℝ) by
          exact_mod_cast (show 1 ≤ n^2+n by unfold n; omega))
        have hn' : (n:ℝ) ≤ 2*N := by exact_mod_cast hm'
        have hv := mul_le_mul ((hc n).trans hn') hl hnn (by positivity : 0 ≤ (2:ℝ)*N)
        unfold n at step' hv
        push_cast at step' hv ⊢
        linarith only [step',hv,prev,Nat.cast_nonneg (α := ℝ) m]
      · rw [if_neg hg]
        unfold good at hg
        have hh := le_of_not_gt hg
        unfold n at step' hh
        push_cast at step' hh ⊢
        linarith only [step',hh,prev]
  have low : (5:ℝ)/4 * (N:ℝ)^2 < A (2*N) - A N := block_mass N hN
  have high := upper (2*N) (by omega) le_rfl
  change (N:ℝ) < 20 * ((G (2*N)).card:ℝ) * W
  have hnr : (1000:ℝ) < N := by exact_mod_cast hN
  have hsq := mul_le_mul_of_nonneg_right hnr.le (Nat.cast_nonneg (α := ℝ) N)
  push_cast at high
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) N)
  linarith only [hsq,low,high,hnr]

end OMA.R_mo_258197_R2_H2_R2
