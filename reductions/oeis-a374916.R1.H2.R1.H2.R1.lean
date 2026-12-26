import OMAReductions.R_oeis_a374916_R1_H2_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249256
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb59237ef5231486ec57f5569fe5e9530653c496/reductions/oeis-a374916.R1.lean

-- Credit: @jh005479-sudo for PrimorialTriples (PR #162527),
-- @pRizz for coverage_freezes_phase and eventually_above (PR #249256).

/-!
# A374916. Recurrence is equivalent to the absence of terminal prime supports

List the distinct prime factors of each term in increasing order.
Whenever this list ends at p ≥ 7, all initial segments ending at
primes ≥ 7 have appeared as squarefree terms by then (observed_prefix).

It suffices that each such squarefree term has just one strict extension
somewhere in the sequence. The extension can skip primes and use any
exponents. Iteration gives unboundedly late witnesses to each initial
segment. Two small verified values force gaps at seven, and tracing
divisibility backwards in steps of three recovers the required pairs.

Conversely, the target alone implies full support recurrence and forces
all continuations obtained by adjoining consecutive larger primes.
The two open extension tests are separated according to divisibility by
seven, which cannot change along any of the extensions considered.
-/

open Finset OMA.S_oeis_a374916 PrimorialTriples PrimorialSupportObstruction

namespace OMA.R_oeis_a374916_R1_H2_R1_H2_R1

/-- A squarefree term divisible by seven has some extension. Up to its largest
prime factor, all divisibility decisions must be preserved. There
is no prescribed new prime and no lower bound on the witness index. -/
def H1 : Prop :=
  ∀ i p : ℕ, 2 ≤ i → rad (a i) = a i → 7 ∣ a i → 7 ≤ p → p ∈ (a i).primeFactors →
    (∀ r ∈ (a i).primeFactors, r ≤ p) →
    ∃ j q : ℕ, 2 ≤ j ∧ p < q ∧ q ∈ (a j).primeFactors ∧
      ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors

/-- The same extension test when seven is missing but a larger
prime is present. There is no condition on the primes between p and q. -/
def H2 : Prop :=
  ∀ i p : ℕ, 2 ≤ i → rad (a i) = a i → ¬7 ∣ a i → 7 ≤ p → p ∈ (a i).primeFactors →
    (∀ r ∈ (a i).primeFactors, r ≤ p) →
    ∃ j q : ℕ, 2 ≤ j ∧ p < q ∧ q ∈ (a j).primeFactors ∧
      ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors

/- Check a proposed greedy step with a small triple product. Compare
divisibilities instead of factoring the product of every trial triple. -/
set_option maxHeartbeats 1600000 in
lemma check_step {u v n : ℕ} {l : List ℕ} (prev : terms n = u::v::l) (x t : ℕ)
    (ok : 0 < u ∧ 0 < v ∧ 0 < x ∧ x ∉ u::v::l ∧
      (x.Coprime u ∧ x.Coprime v) ∧ v*u*x < 223092870 ∧
      (primorial t ∣ v*u*x ∧ v*u*x ∣ (primorial t)^30) ∧
      (List.range x).all (fun y =>
      decide (y = 0 ∨ ¬y.Coprime u ∨ ¬y.Coprime v ∨ y ∈ u::v::l) ||
      !([1,2,6,30,210,2310,30030,510510,9699690].any (fun d =>
        decide (d ∣ v*u*y ∧ v*u*y ∣ d^30)))) = true) :
    terms (n+1) = x::u::v::l := by
  rw [terms,prev]
  congr 1
  obtain ⟨hu,hv,hx,fresh,cop,small,cert,scan⟩ := ok
  have pos : 0 < v*u*x := by positivity
  have eq : (v*u*x).primeFactors = Nat.primesLE t := by
    have sub := Nat.primeFactors_mono cert.2 (pow_ne_zero _ (primorial_pos t).ne')
    rw [Nat.primeFactors_pow _ (by decide : 30 ≠ 0),primeFactors_primorial] at sub
    have back := Nat.primeFactors_mono cert.1 pos.ne'
    rw [primeFactors_primorial] at back
    exact Subset.antisymm sub back
  have prime : IsPrimorial (rad (v*u*x)) :=
    ⟨t,by rw [rad,eq,primorial_eq_prod_primesLE]⟩
  have least := next_least (u::v::l) hu hv
  refine le_antisymm (least.2 ⟨hx,fresh,cop.1,cop.2,prime⟩) ?_
  let y := OMA.S_oeis_a374916.next (u::v::l)
  change x ≤ y
  by_contra! hy
  obtain ⟨posy,newy,cu,cv,s,hs⟩ := least.1
  change rad (v*u*y) = primorial s at hs
  have dy : primorial s ∣ v*u*y := hs ▸ (Nat.prod_primeFactors_dvd (v*u*y) : rad (v*u*y) ∣ v*u*y)
  have py : 0 < v*u*y := Nat.mul_pos (Nat.mul_pos hv hu) posy
  have sy := (Nat.mul_lt_mul_of_pos_left hy (Nat.mul_pos hv hu)).trans small
  have st : s < 23 := by
    by_contra! big
    have le := Nat.le_of_dvd py ((primorial_dvd_primorial big).trans dy)
    rw [show primorial 23 = 223092870 by decide] at le
    omega
  have mem : primorial s ∈ ([1,2,6,30,210,2310,30030,510510,9699690] : List ℕ) := by
    interval_cases s <;> decide
  have high : v*u*y ∣ (primorial s)^30 := by
    apply (Nat.factorization_le_iff_dvd py.ne' (pow_ne_zero _ (primorial_pos s).ne')).mp
    intro p
    by_cases hp : p.Prime
    · by_cases dp : p ∣ v*u*y
      · have dr : p ∣ primorial s := by
          rw [← hs,rad]
          exact dvd_prod_of_mem _ (hp.mem_primeFactors dp py.ne')
        have nz := hp.factorization_pos_of_dvd (primorial_pos s).ne' dr
        have lim : (v*u*y).factorization p < 30 := by
          by_contra! large
          have le := (Nat.pow_le_pow_left hp.two_le 30).trans
            ((Nat.pow_le_pow_right hp.pos large).trans (Nat.le_of_dvd py (Nat.ordProj_dvd _ _)))
          omega
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd dp]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have atY := List.all_eq_true.mp scan y (List.mem_range.mpr hy)
  have neg : ¬(y = 0 ∨ ¬y.Coprime u ∨ ¬y.Coprime v ∨ y ∈ u::v::l) := by
    exact not_or.mpr ⟨(show 0 < y from posy).ne',not_or.mpr ⟨not_not.mpr cu,not_or.mpr ⟨not_not.mpr cv,newy⟩⟩⟩
  have yes : [1,2,6,30,210,2310,30030,510510,9699690].any (fun d =>
      decide (d ∣ v*u*y ∧ v*u*y ∣ d^30)) = true :=
    List.any_eq_true.mpr ⟨primorial s,mem,decide_eq_true ⟨dy,high⟩⟩
  simp only [decide_eq_false neg,yes] at atY
  contradiction

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
lemma initial_hits : a 9 = 21 ∧ a 28 = 35 := by
  have t2 : terms 0 = [2,1] := rfl
  have t3 := check_step t2 3 3 (by decide +kernel)
  have t4 := check_step t3 5 5 (by decide +kernel)
  have t5 := check_step t4 4 5 (by decide +kernel)
  have t6 := check_step t5 9 5 (by decide +kernel)
  have t7 := check_step t6 25 5 (by decide +kernel)
  have t8 := check_step t7 8 5 (by decide +kernel)
  have t9 := check_step t8 21 7 (by decide +kernel)
  have t10 := check_step t9 55 11 (by decide +kernel)
  have t11 := check_step t10 16 11 (by decide +kernel)
  have t12 := check_step t11 63 11 (by decide +kernel)
  have t13 := check_step t12 125 7 (by decide +kernel)
  have t14 := check_step t13 22 11 (by decide +kernel)
  have t15 := check_step t14 147 11 (by decide +kernel)
  have t16 := check_step t15 65 13 (by decide +kernel)
  have t17 := check_step t16 44 13 (by decide +kernel)
  have t18 := check_step t17 189 13 (by decide +kernel)
  have t19 := check_step t18 325 13 (by decide +kernel)
  have t20 := check_step t19 88 13 (by decide +kernel)
  have t21 := check_step t20 357 17 (by decide +kernel)
  have t22 := check_step t21 845 17 (by decide +kernel)
  have t23 := check_step t22 176 17 (by decide +kernel)
  have t24 := check_step t23 441 13 (by decide +kernel)
  have t25 := check_step t24 625 11 (by decide +kernel)
  have t26 := check_step t25 32 7 (by decide +kernel)
  have t27 := check_step t26 27 5 (by decide +kernel)
  have t28 := check_step t27 35 7 (by decide +kernel)
  constructor
  · rw [← (first_two 7).1,t9]
    rfl
  · rw [← (first_two 26).1,t28]
    rfl

/-- Two different positions modulo three cannot both carry seven
arbitrarily late without leaving arbitrarily late gaps. -/
lemma gaps_of_two (hits : ∀ i : ℕ, 2 ≤ i → 7 ∣ a i → ∀ N : ℕ, ∃ j : ℕ, N < j ∧
    2 ≤ j ∧ ∀ r ≤ 7, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors)
    (nine : a 9 = 21) (twentyEight : a 28 = 35) :
    ∀ N, ∃ n, N ≤ n ∧ ¬7 ∣ a (n+1)*a (n+2)*a (n+3) := by
  intro N
  by_contra! cover
  obtain ⟨j,nj,hj,sj⟩ := hits 9 (by decide) (by rw [nine]; decide) N
  obtain ⟨k,nk,hk,sk⟩ := hits 28 (by decide) (by rw [twentyEight]; decide) N
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  rw [nine] at sj
  rw [twentyEight] at sk
  have j3 := Nat.dvd_of_mem_primeFactors ((sj 3 (by decide)).mp
    (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))
  have k5 := Nat.dvd_of_mem_primeFactors ((sk 5 (by decide)).mp
    (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))
  have j7 := Nat.dvd_of_mem_primeFactors ((sj 7 le_rfl).mp
    (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))
  have k7 := Nat.dvd_of_mem_primeFactors ((sk 7 le_rfl).mp
    (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))
  have ju := (index_classes u (by omega)).2.1.mp j3
  have kv := (index_classes v (by omega)).2.2.mp k5
  have next := (coverage_freezes_phase (by decide : Nat.Prime 7) cover
    (i := v) (j := u+1) (by omega) (by omega) (by omega)).mp k7
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) j7 next (apart u)

/-- Within a primorial triple, the two complementary positions carry
exactly the missing primes up to any chosen divisor of the third. -/
lemma clip {z x p : ℕ} (hz : z ≠ 0) (cop : x.Coprime z)
    (full : IsPrimorial (rad (z*x))) (hit : p ∈ x.primeFactors) :
    Nat.primesLE p \ x.primeFactors = Nat.primesLE p ∩ z.primeFactors := by
  obtain ⟨t, ht⟩ := full
  have eq : z.primeFactors ∪ x.primeFactors = Nat.primesLE t := by
    rw [← Nat.primeFactors_mul hz (Nat.mem_primeFactors.mp hit).2.2,
      ← Nat.primeFactors_prod_primeFactors (z*x),show ∏ q ∈ (z*x).primeFactors, q = rad (z*x) from rfl,
      ht,primeFactors_primorial]
  have pt := (Nat.mem_primesLE.mp (eq ▸ mem_union_right _ hit : p ∈ Nat.primesLE t)).1
  ext q
  rw [mem_sdiff,mem_inter]
  refine and_congr_right fun hq => ⟨fun miss => ?_,fun hqz hqx =>
    disjoint_left.mp cop.disjoint_primeFactors hqx hqz⟩
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hq
  have h : q ∈ z.primeFactors ∪ x.primeFactors := by
    rw [eq]
    exact Nat.mem_primesLE.mpr ⟨le.trans pt,pr⟩
  exact (mem_union.mp h).resolve_right miss

/-- Trace a multiple of p back by threes until p first enters after
a gap. The pair there has no larger prime factors. This is the key
reason one can forget everything about the observed label above p. -/
lemma entry {N p : ℕ} (gap : ¬p ∣ a (N+1)*a (N+2)*a (N+3))
    (j : ℕ) (late : N < j) (hit : p ∈ (a j).primeFactors) :
    ∃ n, N ≤ n ∧ n+3 ≤ j ∧ p ∈ (a (n+3)).primeFactors ∧
      (a (n+1)*a (n+2)).primeFactors =
      Nat.primesLE p \ (a j).primeFactors := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨hp,dj,_⟩ := Nat.mem_primeFactors.mp hit
    have far : N+4 ≤ j := by
      have missing := gap
      simp only [hp.dvd_mul,not_or] at missing
      by_contra! lt
      rcases (show j = N+1 ∨ j = N+2 ∨ j = N+3 by omega) with rfl|rfl|rfl
      · exact missing.1.1 dj
      · exact missing.1.2 dj
      · exact missing.2 dj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ j by omega)
    let z := a (m+2)*a (m+3)
    have hz : z ≠ 0 := Nat.mul_ne_zero (consecutive_positive (m+1)).1.ne'
      (consecutive_positive (m+1)).2.ne'
    obtain ⟨c,d,f⟩ := triple (m+1)
    have now := clip hz (c.mul_right d) f hit
    obtain ⟨left,_,earlier⟩ := triple m
    have prim : IsPrimorial (rad (z*a (m+1))) := by
      dsimp [z]
      rw [mul_comm,← mul_assoc]
      exact earlier
    by_cases before : p ∣ a (m+1)
    · have prev := hp.mem_primeFactors before (consecutive_positive m).1.ne'
      have e := clip hz ((apart m).mul_right left.symm) prim prev
      obtain ⟨n,hn,le,atN,eq⟩ := ih (m+1) (by omega) (by omega) prev
      exact ⟨n,hn,by omega,atN,eq.trans (e.trans now.symm)⟩
    · have miss : ¬p ∣ z*a (m+1) := by
        rw [hp.dvd_mul]
        exact not_or.mpr ⟨fun dz => Nat.not_coprime_of_dvd_of_dvd hp.one_lt dj dz
          (c.mul_right d),before⟩
      have pos := Nat.mul_pos (Nat.pos_of_ne_zero hz) (consecutive_positive m).1
      refine ⟨m+1,by omega,le_rfl,hit,?_⟩
      rw [now]
      have sub : z.primeFactors ⊆ Nat.primesLE p := by
        intro q hq
        have h := Nat.primeFactors_mono (Nat.dvd_mul_right z (a (m+1))) pos.ne' hq
        exact Nat.mem_primesLE.mpr ⟨(support_of_absence pos hp prim miss q h).le,
          Nat.prime_of_mem_primeFactors hq⟩
      exact (inter_eq_right.mpr sub).symm

/-- An unconditional order constraint on the sequence. Truncate an
observed prime support immediately after any of its primes p ≥ 7.
The corresponding squarefree number has already appeared. -/
theorem observed_prefix {i p : ℕ} (hi : 2 ≤ i) (hp : 7 ≤ p)
    (hit : p ∈ (a i).primeFactors) :
    ∃ k, 2 ≤ k ∧ k ≤ i ∧ rad (a k) = a k ∧
      (a k).primeFactors = Nat.primesLE p ∩ (a i).primeFactors := by
  have t2 : terms 0 = [2,1] := rfl
  have t3 := check_step t2 3 3 (by decide +kernel)
  have three : a 3 = 3 := by rw [← (first_two 1).1,t3]; rfl
  have gap : ¬p ∣ a (0+1)*a (0+2)*a (0+3) := by
    change ¬p ∣ 1*2*a 3
    rw [three]
    exact fun d => (by omega : ¬p ≤ 6) (Nat.le_of_dvd (by decide) d)
  obtain ⟨n,_,le,atN,eq⟩ := entry gap i (by omega) hit
  let W := Nat.primesLE p ∩ (a i).primeFactors
  let x := ∏ r ∈ W, r
  have hx : x.primeFactors = W :=
    Nat.primeFactors_prod (fun _ hr => Nat.prime_of_mem_primesLE (mem_inter.mp hr).1)
  have pr := Nat.prime_of_mem_primeFactors hit
  have mem : p ∈ W := mem_inter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,pr⟩,hit⟩
  have dx : p ∣ x := dvd_prod_of_mem _ mem
  have nz := Nat.mul_ne_zero (consecutive_positive n).1.ne' (consecutive_positive n).2.ne'
  have bound : (a (n+1)*a (n+2)).primeFactors ⊆ Nat.primesLE p := by
    rw [eq]
    exact sdiff_subset
  have holes : Nat.primesLE p \ (a (n+1)*a (n+2)).primeFactors = W := by
    rw [eq]
    ext r
    simp only [W,mem_inter,mem_sdiff]
    tauto
  have pos := fill_pos (a (n+2)) (a (n+1)) p
  have ok := fill_works (a (n+2)) (a (n+1)) p (consecutive_positive n).2
    (consecutive_positive n).1 bound
  dsimp only at pos ok
  rw [holes] at pos ok
  have sub : W ⊆ (a (n+3)).primeFactors := by
    obtain ⟨c,d,f⟩ := triple n
    have now := clip nz (c.mul_right d) f atN
    intro r hr
    by_contra miss
    have h := mem_sdiff.mpr ⟨(mem_inter.mp hr).1,miss⟩
    rw [now,eq] at h
    exact (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp hr).2
  have dv : x ∣ a (n+3) :=
    (prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)
  have upper := Nat.le_of_dvd (consecutive_positive (n+1)).2 dv
  have used : ∃ k, 2 ≤ k ∧ k ≤ n+3 ∧ a k = x := by
    by_cases fresh : x ∈ terms n
    · obtain ⟨l,lt,el⟩ := (in_prefix n x).mp fresh
      refine ⟨l+1,?_,by omega,el⟩
      by_contra! small
      have l0 : l = 0 := by omega
      subst l
      change 1 = x at el
      exact pr.not_dvd_one (el.symm ▸ dx)
    · have choice : 0 < x ∧ x ∉ terms n ∧ x.Coprime ((terms n).getD 0 0) ∧
          x.Coprime ((terms n).getD 1 0) ∧
          IsPrimorial (rad ((terms n).getD 1 0 * (terms n).getD 0 0 * x)) := by
        rw [(first_two n).1,(first_two n).2]
        exact ⟨pos,fresh,ok.1,ok.2.1,p,ok.2.2⟩
      exact ⟨n+3,by omega,le_rfl,le_antisymm ((chosen n).2 choice) upper⟩
  obtain ⟨k,hk,kn,ek⟩ := used
  refine ⟨k,hk,kn.trans le,?_,ek.symm ▸ hx⟩
  rw [ek,rad,hx]

lemma grow (left : H1) (right : H2) (k i p : ℕ)
    (hi : 2 ≤ i) (hp : 7 ≤ p) (hit : p ∈ (a i).primeFactors) :
    ∃ j q : ℕ, 2 ≤ j ∧ p+k ≤ q ∧ q ∈ (a j).primeFactors ∧
      ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors := by
  induction k with
  | zero => exact ⟨i,p,hi,le_rfl,hit,fun _ _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨j,q,hj,big,mem,same⟩ := ih
    obtain ⟨u,hu,_,square,eq⟩ := observed_prefix hj (by omega : 7 ≤ q) mem
    have top (r : ℕ) (hr : r ∈ (a u).primeFactors) : r ≤ q := by
      rw [eq] at hr
      exact (Nat.mem_primesLE.mp (mem_inter.mp hr).1).1
    have atQ : q ∈ (a u).primeFactors := by
      rw [eq]
      exact mem_inter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,Nat.prime_of_mem_primeFactors mem⟩,mem⟩
    have step : ∃ l s : ℕ, 2 ≤ l ∧ q < s ∧ s ∈ (a l).primeFactors ∧
        ∀ r ≤ q, r ∈ (a u).primeFactors ↔ r ∈ (a l).primeFactors := by
      by_cases seven : 7 ∣ a u
      · exact left u q hu square seven (by omega) atQ top
      · exact right u q hu square seven (by omega) atQ top
    obtain ⟨l,s,hl,qs,hs,more⟩ := step
    refine ⟨l,s,hl,by omega,hs,?_⟩
    intro r hr
    apply (same r hr).trans
    apply Iff.trans _ (more r (by omega))
    rw [eq,mem_inter]
    exact ⟨fun h => ⟨Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors h⟩,h⟩,And.right⟩

lemma late (left : H1) (right : H2) {i p : ℕ}
    (hi : 2 ≤ i) (hp : 7 ≤ p) (hit : p ∈ (a i).primeFactors) (N : ℕ) :
    ∃ j, N < j ∧ 2 ≤ j ∧ ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors := by
  let B := (range (N+1)).sup a
  obtain ⟨j,q,hj,big,mem,same⟩ := grow left right B i p hi hp hit
  refine ⟨j,?_,hj,same⟩
  by_contra! le
  have b : a j ≤ B := le_sup (f := a) (mem_range.mpr (Nat.lt_succ_of_le le))
  obtain ⟨_,d,nz⟩ := Nat.mem_primeFactors.mp mem
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d
  omega

lemma positive {i : ℕ} (hi : 2 ≤ i) : 0 < a i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  exact (consecutive_positive n).1

lemma seven_gaps (seen : ∀ i p : ℕ, 2 ≤ i → 7 ≤ p → p ∈ (a i).primeFactors →
      ∀ N : ℕ, ∃ j, N < j ∧ 2 ≤ j ∧ ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors) :
    ∀ N, ∃ n, N ≤ n ∧ ¬7 ∣ a (n+1)*a (n+2)*a (n+3) := by
  refine gaps_of_two ?_ initial_hits.1 initial_hits.2
  exact fun i hi hit => seen i 7 hi le_rfl
    (Nat.mem_primeFactors.mpr ⟨by decide,hit,(positive hi).ne'⟩)

/-- Every observed initial pattern ending in a prime p at least seven
gives an exact pair support infinitely often, with no primes above p. -/
theorem returning_pair (seen : ∀ i p : ℕ, 2 ≤ i → 7 ≤ p → p ∈ (a i).primeFactors →
      ∀ N : ℕ, ∃ j, N < j ∧ 2 ≤ j ∧ ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors)
    {i p : ℕ} (hi : 2 ≤ i) (hp : 7 ≤ p) (hit : p ∈ (a i).primeFactors) (N : ℕ) :
    ∃ n, N ≤ n ∧ (a (n+1)*a (n+2)).primeFactors =
      Nat.primesLE p \ (a i).primeFactors := by
  obtain ⟨u,hu,gap⟩ := initial_supports_force_late_gaps
    (initial_supports_iff_late_seven_gaps.mpr (seven_gaps seen))
    p N (Nat.prime_of_mem_primeFactors hit) hp
  obtain ⟨j,late,_,same⟩ := seen i p hi hp hit u
  obtain ⟨n,hn,_,_,eq⟩ := entry gap j late ((same p le_rfl).mp hit)
  refine ⟨n,hu.trans hn,eq.trans ?_⟩
  ext q
  rw [mem_sdiff,mem_sdiff]
  exact and_congr_right fun h => not_congr (same q (Nat.mem_primesLE.mp h).1).symm

theorem main : H1 → H2 → OMA.R_oeis_a374916_R1_H2_R1.H2 := by
  intro left right i hi high N
  obtain ⟨q,hq,h7⟩ := high
  have ne : (a i).primeFactors.Nonempty := ⟨q,hq⟩
  let p := (a i).primeFactors.max' ne
  have top (r : ℕ) (hr : r ∈ (a i).primeFactors) : r ≤ p := le_max' _ r hr
  obtain ⟨n,hn,eq⟩ := returning_pair
    (fun _ _ h k l => late left right h k l) hi (h7.trans (top q hq)) (max'_mem _ ne) N
  have nz := Nat.mul_ne_zero (consecutive_positive n).1.ne' (consecutive_positive n).2.ne'
  have cop : (a i).Coprime (a (n+1)*a (n+2)) := by
    apply (Nat.disjoint_primeFactors (positive hi).ne' nz).mp
    rw [eq]
    exact sdiff_disjoint.symm
  refine ⟨n,hn,(Nat.coprime_mul_iff_right.mp cop).1,(Nat.coprime_mul_iff_right.mp cop).2,p,?_⟩
  have sub : (a i).primeFactors ⊆ Nat.primesLE p :=
    fun r hr => Nat.mem_primesLE.mpr ⟨top r hr,Nat.prime_of_mem_primeFactors hr⟩
  rw [rad,Nat.primeFactors_mul nz (positive hi).ne',eq,union_comm,
    union_sdiff_of_subset sub,primorial_eq_prod_primesLE]

lemma seen_of_windows (h : OMA.R_oeis_a374916_R1_H2_R1.H2) :
    ∀ i p : ℕ, 2 ≤ i → 7 ≤ p → p ∈ (a i).primeFactors →
      ∀ N : ℕ, ∃ j, N < j ∧ 2 ≤ j ∧ ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors := by
  intro i p hi h7 hit N
  obtain ⟨j,hj,big,eq⟩ := (support_recurrence_iff_windows hi).mpr
    (h i hi ⟨p,hit,h7⟩) ((range (N+1)).sup a)
  refine ⟨j,?_,hj,fun r _ => by rw [eq]⟩
  by_contra! le
  exact big.not_ge (le_sup (f := a) (mem_range.mpr (Nat.lt_succ_of_le le)))

/-- The high-prime hypothesis on its own implies the other hypothesis
of the parent reduction, and therefore full support recurrence. -/
theorem full_recurrence (h : OMA.R_oeis_a374916_R1_H2_R1.H2) :
    OMA.R_oeis_a374916_R1.H2 :=
  OMA.R_oeis_a374916_R1_H2_R1.main (seven_gaps (seen_of_windows h)) h

/-- More than just some extension. Stop at any observed prime p, drop
all larger factors, then adjoin all primes up through any chosen q > p.
The resulting squarefree number itself must occur. -/
theorem extend_to (h : OMA.R_oeis_a374916_R1_H2_R1.H2)
    {i p q : ℕ} (hi : 2 ≤ i) (hp : 7 ≤ p) (hit : p ∈ (a i).primeFactors)
    (hq : q.Prime) (pq : p < q) :
    ∃ j, 2 ≤ j ∧ a j = ∏ r ∈ Nat.primesLE q \ (Nat.primesLE p \ (a i).primeFactors), r := by
  let D := Nat.primesLE p \ (a i).primeFactors
  let x := ∏ r ∈ Nat.primesLE q \ D, r
  have dx : q ∣ x := dvd_prod_of_mem _
    (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩,fun hq' =>
      pq.not_ge (Nat.mem_primesLE.mp (mem_sdiff.mp hq').1).1⟩)
  obtain ⟨N,big⟩ := eventually_above x
  obtain ⟨n,hn,eq⟩ := returning_pair (seen_of_windows h) hi hp hit N
  have sub : (a (n+1)*a (n+2)).primeFactors ⊆ Nat.primesLE q := by
    rw [eq]
    intro r hr
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hr).1
    exact Nat.mem_primesLE.mpr ⟨le.trans pq.le,pr⟩
  have py := fill_pos (a (n+2)) (a (n+1)) q
  have ok := fill_works (a (n+2)) (a (n+1)) q (consecutive_positive n).2
    (consecutive_positive n).1 sub
  dsimp only at py ok
  rw [eq] at py ok
  have used : x ∈ terms n := by
    by_contra fresh
    have choice : 0 < x ∧ x ∉ terms n ∧ x.Coprime ((terms n).getD 0 0) ∧
        x.Coprime ((terms n).getD 1 0) ∧
        IsPrimorial (rad ((terms n).getD 1 0 * (terms n).getD 0 0 * x)) := by
      rw [(first_two n).1,(first_two n).2]
      exact ⟨py,fresh,ok.1,ok.2.1,q,ok.2.2⟩
    exact (big (n+2) (by omega)).not_ge ((chosen n).2 choice)
  obtain ⟨j,_,ej⟩ := (in_prefix n x).mp used
  refine ⟨j+1,?_,ej⟩
  by_contra! small
  have j0 : j = 0 := by omega
  subst j
  change 1 = x at ej
  exact hq.not_dvd_one (ej.symm ▸ dx)

theorem necessary (h : OMA.R_oeis_a374916_R1_H2_R1.H2) : H1 ∧ H2 := by
  have extend (i p : ℕ) (hi : 2 ≤ i) (hp : 7 ≤ p) (hit : p ∈ (a i).primeFactors) :
      ∃ j q : ℕ, 2 ≤ j ∧ p < q ∧ q ∈ (a j).primeFactors ∧
        ∀ r ≤ p, r ∈ (a i).primeFactors ↔ r ∈ (a j).primeFactors := by
    obtain ⟨q,pq,hq⟩ := Nat.exists_infinite_primes (p+1)
    obtain ⟨j,hj,ej⟩ := extend_to h hi hp hit hq pq
    have eq : (a j).primeFactors = Nat.primesLE q \ (Nat.primesLE p \ (a i).primeFactors) := by
      rw [ej,Nat.primeFactors_prod (fun _ hr => Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1)]
    refine ⟨j,q,hj,pq,?_,?_⟩
    · rw [eq]
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩,
        fun hq' => (show p < q from pq).not_ge (Nat.mem_primesLE.mp (mem_sdiff.mp hq').1).1⟩
    · intro r rp
      rw [eq,mem_sdiff,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
      constructor
      · exact fun hr => ⟨⟨by omega,Nat.prime_of_mem_primeFactors hr⟩,fun hn => hn.2 hr⟩
      · exact fun hr => Classical.byContradiction fun hn => hr.2 ⟨⟨rp,hr.1.2⟩,hn⟩
  exact ⟨fun i p hi _ _ hp hhit _ => extend i p hi hp hhit,
    fun i p hi _ _ hp hhit _ => extend i p hi hp hhit⟩

end OMA.R_oeis_a374916_R1_H2_R1_H2_R1
