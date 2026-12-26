import OMAReductions.R_opg_giugas_conjecture_on_primality_R2

open Finset

namespace OMA.R_opg_giugas_conjecture_on_primality_R2_H2_R1

-- Credit: @winsid96
/- Removing the two largest primes at once leaves a single divisor search.
   The remaining product determines the deficit even when the cofactor
   index is greater than one. -/

-- Residue blocks and the squarefree cofactor sum by @i-kacba.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-giugas-conjecture-on-primality.R1.H2.R1.lean (via LTS Wiki)
private theorem residue_block {p e : ℕ} [Fact p.Prime] (he : e ≠ 0) :
    (∑ j ∈ range p, (j : ZMod p)^e) = if p-1 ∣ e then -1 else 0 := by
  classical
  have hp := Fact.out (p := p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have image : univ.map emb = univ.erase 0 := by
    ext x
    simpa only [mem_map, mem_univ, true_and, mem_erase, and_true, IsUnit, emb, Function.Embedding.coeFn_mk]
      using (isUnit_iff_ne_zero : IsUnit x ↔ x ≠ 0)
  have rep (j : Fin p) : ZMod.finEquiv p j = (j.val : ZMod p) := by
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p j)]
    congr 1
    cases p with
    | zero => exact Fin.elim0 j
    | succ p => rfl
  calc
    (∑ j ∈ range p, (j : ZMod p)^e) =
        ∑ x : ZMod p, x^e := by
      rw [← Fin.sum_univ_eq_sum_range, ← (ZMod.finEquiv p).toEquiv.sum_comp]
      exact sum_congr rfl (fun j _ => congrArg (· ^ e) (rep j).symm)
    _ = ∑ x ∈ univ.erase (0 : ZMod p), x^e := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x^e : (ZMod p)ˣ) : ZMod p) := by
      simp [← image, emb]
    _ = _ := by simpa [ZMod.card] using FiniteField.sum_pow_units (ZMod p) e

private theorem blocks (p m e : ℕ) :
    (∑ j ∈ range (m*p), (j : ZMod p)^e) =
      (m : ZMod p) * ∑ j ∈ range p, (j : ZMod p)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl (fun j _ => by simp [Nat.cast_add, Nat.cast_mul])

private theorem local_conditions {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (h : (∑ j ∈ Icc 1 (n-1), (j : ZMod n)^(n-1)) = -1) :
    (p-1) ∣ (n-1) ∧ (n/p) % p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : n-1 ≠ 0 := by omega
  let f := ZMod.castHom hd (ZMod p)
  have h' : (∑ j ∈ Icc 1 (n-1), (j : ZMod p)^(n-1)) = -1 := by
    simpa only [map_sum, map_pow, map_natCast, map_neg, map_one] using congrArg f h
  have cover : Icc 1 (n-1) = (range n).erase 0 := by
    ext j
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  have hrange : (∑ j ∈ range n, (j : ZMod p)^(n-1)) = -1 := by
    rw [← sum_erase_add _ _ (mem_range.mpr (by omega : 0 < n)),
      Nat.cast_zero, zero_pow he, add_zero]
    simpa only [cover] using h'
  have htotal : ((n/p : ℕ) : ZMod p) * (if p-1 ∣ n-1 then -1 else 0) = -1 := by
    rw [← residue_block he, ← blocks, Nat.div_mul_cancel hd]
    exact hrange
  by_cases hdvd : p-1 ∣ n-1
  · rw [if_pos hdvd, mul_neg, mul_one, neg_inj] at htotal
    refine ⟨hdvd, ?_⟩
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at htotal
    rwa [Nat.mod_eq_of_lt hp.one_lt] at htotal
  · simp [hdvd] at htotal

private theorem cofactor_congruence {n : ℕ} (hsq : Squarefree n)
    (hbig : 2 ≤ (∑ p ∈ n.primeFactors, n/p)) (hloc : ∀ p ∈ n.primeFactors, (n/p) % p = 1) :
    n ∣ (∑ p ∈ n.primeFactors, n/p)-1 := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [Nat.prod_primeFactors_dvd_iff (by omega : (∑ p ∈ n.primeFactors, n/p)-1 ≠ 0)]
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  apply hqp.mem_primeFactors _ (by omega)
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ q) : q ∣ n/p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hq' : q ∣ (n/p)*p := (Nat.div_mul_cancel hd).symm ▸ Nat.dvd_of_mem_primeFactors hq
    rcases hqp.dvd_mul.mp hq' with h | h
    · exact h
    · exact (hne (((Nat.prime_of_mem_primeFactors hp).dvd_iff_eq hqp.ne_one).mp h)).elim
  have hone : (((∑ p ∈ n.primeFactors, n/p) : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_sum, sum_eq_single q]
    · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
        hloc q hq, Nat.mod_eq_of_lt hqp.one_lt]
    · intro p hp hne
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hterm p hp hne)
    · exact fun h => (h hq).elim
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (by omega : 1 ≤ (∑ p ∈ n.primeFactors, n/p)), Nat.cast_one, hone, sub_self])

-- Normality and reciprocal weights adapted from @zxcipo753.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-giugas-conjecture-on-primality.R1.H2.R1.H1.R1.lean (via LTS Wiki)
private theorem normal {n : ℕ} (hn : 2 ≤ n)
    (loc : ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1) ∧ (n/p) % p = 1) :
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬ q ∣ r - 1 := by
  intro q hq r hr h
  have hqn := Nat.dvd_of_mem_primeFactors hq
  have hqn' := h.trans (loc r (Nat.prime_of_mem_primeFactors hr)
    (Nat.dvd_of_mem_primeFactors hr)).1
  have h1 : q ∣ 1 := by
    have := Nat.dvd_sub hqn hqn'
    rwa [show n - (n - 1) = 1 by omega] at this
  exact (Nat.prime_of_mem_primeFactors hq).ne_one (Nat.eq_one_of_dvd_one h1)

private theorem many (bound :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ q < 25013) →
      (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
      (∑ q ∈ S, ((25013 : ℚ) / q - 1)) ≤ 22931)
    {n : ℕ} (hn : 2 ≤ n) (hs : n < ∑ q ∈ n.primeFactors, n/q)
    (large : ∀ q ∈ n.primeFactors, q.Prime ∧ 3 ≤ q)
    (ind : ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, ¬ q ∣ r - 1) :
    2082 < n.primeFactors.card := by
  let S := n.primeFactors.filter (· < 25013)
  have sub : S ⊆ n.primeFactors := filter_subset _ _
  have hS := bound S (fun q hq =>
    ⟨(large q (sub hq)).1, (large q (sub hq)).2, (mem_filter.mp hq).2⟩)
    (fun q hq r hr => ind q (sub hq) r (sub hr))
  have excess : (∑ q ∈ n.primeFactors, ((25013 : ℚ) / q - 1)) ≤ 22931 := by
    apply le_trans _ hS
    rw [← sum_sdiff sub]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro q hdiff
    obtain ⟨hq,hnot⟩ := mem_sdiff.mp hdiff
    have hge : 25013 ≤ q := le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hq,h⟩)
    have hcast : (25013 : ℚ) ≤ q := by exact_mod_cast hge
    exact sub_nonpos.mpr ((div_le_one (by linarith : (0 : ℚ) < q)).mpr hcast)
  have hr : (n : ℚ) * (∑ q ∈ n.primeFactors, (25013 : ℚ) / q) =
      25013 * ((∑ q ∈ n.primeFactors, n / q : ℕ) : ℚ) := by
    rw [Nat.cast_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [Nat.cast_div_charZero (Nat.dvd_of_mem_primeFactors hq)]
    ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at excess
  by_contra! hsmall
  have hc : (n.primeFactors.card : ℚ) ≤ 2082 := by exact_mod_cast hsmall
  have hnp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have high : (n : ℚ) < ((∑ q ∈ n.primeFactors, n / q : ℕ) : ℚ) := by exact_mod_cast hs
  nlinarith [mul_le_mul_of_nonneg_left (show (∑ q ∈ n.primeFactors, (25013 : ℚ) / q) ≤ 25013
    by linarith) hnp.le]

private theorem deficit {m T v l r : ℕ} (_hm : 0 < m) (_hl : 0 < l)
    (hr : 1 < r) (low : r ≤ m * l) (eq : T*l + r = v*m*l + 1) :
    (m - T % m)*l + 1 = r := by
  have small : T < v*m := by
    by_contra! h
    have := Nat.mul_le_mul_right l h
    omega
  have big : v*m < T + m := by
    by_contra! h
    have w := Nat.mul_le_mul_right l h
    rw [add_mul] at w
    omega
  have hv : 1 ≤ v := by
    by_contra! h
    rw [show v = 0 by omega, zero_mul] at small
    omega
  have step : (v-1)*m + m = v*m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv]
  let u := T - (v-1)*m
  have hu : T = u + (v-1)*m := by unfold u; omega
  have lo : u < m := by omega
  have rem : T % m = u := by
    rw [hu, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo]
  have hd : T + (m - T % m) = v*m := by omega
  rw [← hd, add_mul] at eq
  omega

private theorem pair_equation {m T p q v : ℕ} (hm : 1 < m) (hp : 3 ≤ p) (hq : p < q)
    (eq : T * (p*q) + m*(p+q) = v*m*(p*q)+1) :
    (m - T % m)*p*q + 1 = m*(p+q) := by
  have h : p + q ≤ p*q := by nlinarith
  have pos : 1 < m*(p+q) := by nlinarith
  rw [mul_assoc]
  exact deficit (by omega) (Nat.mul_pos (by omega) (by omega)) pos (Nat.mul_le_mul_left m h) eq

private theorem cross {m D p q : ℕ} (hm : 1 < m) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (eq : D*p*q+1 = m*(p+q)) (hk : q-1 ∣ m*p*q-1) :
    0 < D*p-m ∧ (D*p-m)*q+1 = m*p ∧ q-1 ∣ D*p-m := by
  have pos : m < D*p := by
    rw [mul_add] at eq
    by_contra! h
    have w := Nat.mul_le_mul_right q h
    nlinarith
  have leg : (D*p-m)*q+1 = m*p := by
    have pp : 0 < m*p := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_mul]
    rw [mul_add] at eq
    omega
  refine ⟨by omega, leg, ?_⟩
  have key : m*p*q - 1 = (m*p + (D*p-m))*(q-1) + (D*p-m) := by
    have e := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have rearrange : m*p*q + (D*p-m)*q =
        (m*p + (D*p-m))*(q-1) + m*p + (D*p-m) := by
      conv_lhs => rw [← add_mul, ← e, mul_add, mul_one, ← add_assoc]
    omega
  rw [key] at hk
  exact (Nat.dvd_add_right (dvd_mul_left (q-1) _)).mp hk

private theorem rectangle {m D p q : ℕ} (hm : 1 < m) (hp : 3 ≤ p) (hq : p < q)
    (eq : D*p*q+1 = m*(p+q))
    (hkq : q-1 ∣ m*p*q-1) (hkp : p-1 ∣ m*p*q-1) :
    let a := D*p-m
    let b := D*q-m
    0 < a ∧ a < m ∧ a*b = m^2-D ∧ m+a = D*p ∧ m+b = D*q ∧
      q-1 ∣ a ∧ p-1 ∣ b := by
  have hq' : 3 ≤ q := by omega
  obtain ⟨ha,la,ka⟩ := cross hm hp hq' eq hkq
  obtain ⟨hb,lb,kb⟩ := cross hm hq' hp
    (by rw [mul_right_comm, add_comm q p]; exact eq)
    (by rw [mul_right_comm m]; exact hkp)
  have A : m+(D*p-m) = D*p := by omega
  have B : m+(D*q-m) = D*q := by omega
  refine ⟨ha, ?_, ?_, A, B, ka, kb⟩
  · by_contra! h
    have h1 := Nat.mul_le_mul_right q h
    have h2 := Nat.mul_le_mul_left m hq.le
    omega
  · have he : (D*p-m)*(D*q-m) + D = m^2 := by
      have e : (D*p-m)*m + (D*p-m)*(D*q-m) = (D*p-m)*(D*q) := by
        rw [← mul_add, B]
      have e' : m^2 + (D*p-m)*m = D*p*m := by rw [sq, ← add_mul, A]
      have k : (D*p-m)*(D*q)+D = D*p*m := by
        rw [show (D*p-m)*(D*q) = D*((D*p-m)*q) by ring, ← Nat.mul_succ,
          Nat.succ_eq_add_one, la]
        ring
      omega
    omega

private theorem balance {n v m p q : ℕ} {S : Finset ℕ}
    (hq : q ∈ n.primeFactors) (hp : p ∈ n.primeFactors.erase q)
    (hS : S = (n.primeFactors.erase q).erase p)
    (hm : m = ∏ r ∈ S, r) (hn : m*p*q = n)
    (hs : (∑ r ∈ n.primeFactors, n/r) = v*n+1) :
    (∑ r ∈ S, m/r)*(p*q) + m*(p+q) = v*m*(p*q)+1 := by
  have pp := (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
  have pq := (Nat.prime_of_mem_primeFactors hq).pos
  have dp : n/p = m*q := Nat.div_eq_of_eq_mul_left pp (by rw [← hn, mul_right_comm])
  have dq : n/q = m*p := Nat.div_eq_of_eq_mul_left pq hn.symm
  have lift : (∑ r ∈ S, n/r) = (∑ r ∈ S, m/r)*(p*q) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro r hr
    have hd : r ∣ m := by rw [hm]; exact dvd_prod_of_mem (fun x => x) hr
    rw [← hn, mul_assoc, mul_comm m, Nat.mul_div_assoc _ hd, mul_comm]
  have first := sum_erase_add n.primeFactors (fun r => n/r) hq
  have last := sum_erase_add (n.primeFactors.erase q) (fun r => n/r) hp
  rw [← hS, lift, dp] at last
  rw [← last, dq, hs, ← hn] at first
  calc
    _ = ((∑ r ∈ S, m/r)*(p*q)+m*q)+m*p := by ring
    _ = _ := first.trans (by ring)

/-- Finite weighted independence. Charge each selected prime 1/25013
as a baseline and control the excess. One certificate strategy branches
through 73 and takes any disjoint set of incompatible pairs on the
remaining vertices, discarding the lower weight of each pair.

For reproduction, round each weight up in millionths. Visit the least
remaining prime up to 73, first including it and deleting its larger
neighbours, then excluding it. At a leaf visit remaining primes in
increasing order. Pair each prime with the largest still unpaired
smaller neighbour if possible. Pruning a subtree when its total weight
is at most the current maximum gives 1299 nodes and upper bound
22930535501 millionths. This computation is guidance for H1 only. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ q < 25013) →
    (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
    (∑ q ∈ S, ((25013 : ℚ) / q - 1)) ≤ 22931

/-- Two-prime completion test. The set S omits both largest primes.
Its deficit D determines the product of the two offsets, so one only
has to try the divisors a below m. All indices are treated together. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 2081 ≤ S.card →
    (∀ r ∈ S, r.Prime ∧ 3 ≤ r) →
    (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) →
    let m := ∏ r ∈ S, r
    let D := m - (∑ r ∈ S, m/r) % m
    ∀ a : ℕ, 0 < a → a < m → a ∣ m^2-D →
      let b := (m^2-D)/a
      let p := (m+a)/D
      let q := (m+b)/D
      D ∣ m+a → D ∣ m+b → p.Prime → q.Prime → p < q →
      q-1 ∣ a → p-1 ∣ b →
      (∀ r ∈ S, r < p) → (∀ r ∈ S, r-1 ∣ m*p*q-1) → False

theorem main : H1 → H2 → OMA.R_opg_giugas_conjecture_on_primality_R2.H2 := by
  intro bound residual n hn ho hnp hsq ht
  have loc p (hp : p.Prime) (hd : p ∣ n) := local_conditions (by omega) hp hd ht
  have ind := normal (by omega : 2 ≤ n) loc
  have large (r : ℕ) (hr : r ∈ n.primeFactors) : r.Prime ∧ 3 ≤ r := by
    have prime := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have odd : Odd r := (Nat.odd_mul.mp (show Odd (n / r * r) by
      rw [Nat.div_mul_cancel hd]; exact ho)).2
    have := prime.two_le
    rw [Nat.odd_iff] at odd
    exact ⟨prime, by omega⟩
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem := hr.mem_primeFactors hrd (by omega : n ≠ 0)
  have hrdiv : 2 ≤ n/r := by
    have he := Nat.div_mul_cancel hrd
    by_contra! hl
    interval_cases n/r
    · omega
    · exact hnp (by simpa [show n = r by omega] using hr)
  have hsum : 2 ≤ ∑ r ∈ n.primeFactors, n/r :=
    hrdiv.trans (single_le_sum (f := fun r => n/r) (fun _ _ => Nat.zero_le _) hmem)
  obtain ⟨v,hv⟩ := cofactor_congruence hsq hsum
    (fun s hs => (loc s (large s hs).1 (Nat.dvd_of_mem_primeFactors hs)).2)
  rw [mul_comm n v] at hv
  have hs : (∑ r ∈ n.primeFactors, n/r) = v*n+1 := by omega
  have pos : 1 ≤ v := by
    by_contra! e
    rw [show v = 0 by omega, zero_mul] at hv
    omega
  have strict : n < ∑ r ∈ n.primeFactors, n/r := by
    have := Nat.mul_le_mul_right n pos
    omega
  have count := many bound (by omega : 2 ≤ n) strict large ind
  let q := n.primeFactors.max' ⟨r,hmem⟩
  have hq : q ∈ n.primeFactors := max'_mem _ _
  let U := n.primeFactors.erase q
  have uc : U.card = n.primeFactors.card - 1 := card_erase_of_mem hq
  have un : U.Nonempty := card_pos.mp (by omega)
  let p := U.max' un
  have hp : p ∈ U := max'_mem _ un
  have hp' : p ∈ n.primeFactors := (mem_erase.mp hp).2
  have pq : p < q := lt_of_le_of_ne (le_max' _ _ hp') (mem_erase.mp hp).1
  let S := U.erase p
  have sub : S ⊆ n.primeFactors := (erase_subset p U).trans (erase_subset _ _)
  have sc : S.card = U.card - 1 := card_erase_of_mem hp
  have size : 2081 ≤ S.card := by omega
  let m := ∏ r ∈ S, r
  have nm : m*p*q = n := by
    have f : m*p = ∏ r ∈ U, r := prod_erase_mul _ (fun r => r) hp
    rw [f]
    exact (prod_erase_mul _ (fun r => r) hq).trans (Nat.prod_primeFactors_of_squarefree hsq)
  have big : 1 < m := by
    obtain ⟨s,hs'⟩ := card_pos.mp (show 0 < S.card by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul, zero_mul] at nm; omega
    exact (large s (sub hs')).1.one_lt.trans_le
      (Nat.le_of_dvd hm (dvd_prod_of_mem (fun x => x) hs'))
  have korselt (s) (hs' : s ∈ n.primeFactors) : s-1 ∣ m*p*q-1 := by
    rw [nm]
    exact (loc s (large s hs').1 (Nat.dvd_of_mem_primeFactors hs')).1
  let D := m - (∑ r ∈ S, m/r) % m
  have hD : 0 < D := Nat.sub_pos_of_lt (Nat.mod_lt _ (by omega))
  have bal := balance (S := S) hq hp rfl rfl nm hs
  have eq : D*p*q+1 = m*(p+q) := pair_equation big (large p hp').2 pq bal
  obtain ⟨ha,am,ab,A,B,ka,kb⟩ :=
    rectangle big (large p hp').2 pq eq (korselt q hq) (korselt p hp')
  let a := D*p-m
  let b := D*q-m
  have test := residual S size (fun s h => large s (sub h))
    (fun s h t k => ind s (sub h) t (sub k)) a ha am ⟨b,ab.symm⟩
  have rb : (m^2-D)/a = b := Nat.div_eq_of_eq_mul_right ha ab.symm
  have rp : (m+a)/D = p := Nat.div_eq_of_eq_mul_right hD A
  have rq : (m+b)/D = q := Nat.div_eq_of_eq_mul_right hD B
  change (D ∣ m+a → D ∣ m+(m^2-D)/a → Nat.Prime ((m+a)/D) →
    Nat.Prime ((m+(m^2-D)/a)/D) → (m+a)/D < (m+(m^2-D)/a)/D →
    (m+(m^2-D)/a)/D-1 ∣ a → (m+a)/D-1 ∣ (m^2-D)/a →
    (∀ r ∈ S, r < (m+a)/D) → (∀ r ∈ S, r-1 ∣ m*((m+a)/D)*((m+(m^2-D)/a)/D)-1) →
    False) at test
  rw [rb,rp,rq] at test
  exact test ⟨p,A⟩ ⟨q,B⟩ (large p hp').1 (large q hq).1 pq ka kb
    (fun s h => lt_of_le_of_ne (le_max' U s (mem_erase.mp h).2) (mem_erase.mp h).1)
    (fun s h => korselt s (sub h))

end OMA.R_opg_giugas_conjecture_on_primality_R2_H2_R1
