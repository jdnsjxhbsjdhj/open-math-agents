import OMAReductions.R_oeis_a374916_R1_H2_R1

-- Credit: @GTXFerrari
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249256
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb59237ef5231486ec57f5569fe5e9530653c496/reductions/oeis-a374916.R1.lean

-- Credit: @jh005479-sudo for PrimorialTriples (PR #162527),
-- @pRizz for coverage_freezes_phase and eventually_above (PR #249256).
/-!
# A374916. From permanent coverage of seven to zero upper Buck density

If p ≥ 7 divides all sufficiently late triple products, then every
sufficiently late adjacent pair has a prime factor at least p. Otherwise
a bounded legal completion lacking p can be chosen larger than all early
labels. It could only have been used in the phase now carrying p.

Let q be the next prime. In any late triple missing q, the two pairs
must then both contain p, so the middle term carries p. Immediately
after such a gap q must return. Its new phase forces it to stay.
Induction gives eventual coverage separately for every fixed prime.

For any squarefree modulus m this leaves at most three eventual gcd
classes, each of size at most φ(m). Enlarge the modulus to absorb the
finite prefix. The generic sieve theorem works for any fixed period.
See Leonetti and Tringali, On small sets, for the density terminology.

H2 is proved by sieve. H1 asks for a positive lower bound on the
fraction of residue classes reached, uniform in the modulus. Positive
density in some arbitrarily long intervals already suffices.
-/

open Finset OMA.S_oeis_a374916 PrimorialTriples PrimorialSupportObstruction

namespace OMA.R_oeis_a374916_R1_H2_R1_H1_R1

open scoped Classical

/-- A positive uniform fraction of all residue classes is reached.
There is no bound on when a witness must appear. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, 0 < m →
    m ≤ K * ((range m).filter fun r => ∃ i : ℕ, a (i+1) % m = r).card

/-- General sieve lemma, proved below. The onset may vary with p.
A pattern may be missing some primes entirely. -/
def H2 : Prop :=
  ∀ (v : ℕ → ℕ) (d : ℕ), 0 < d → (∀ i, 0 < v i) →
    (∀ p : ℕ, p.Prime → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      i % d = j % d → (p ∣ v i ↔ p ∣ v j)) →
    ∀ K : ℕ, ∃ m : ℕ, 0 < m ∧
      K * ((range m).filter fun r => ∃ i : ℕ, v i % m = r).card < m

lemma small_factor (i : ℕ) (hi : 1 ≤ i) :
    ∃ q : ℕ, q.Prime ∧ q ≤ 5 ∧ q ∣ a (i+1) := by
  obtain ⟨two,three,five⟩ := index_classes i hi
  rcases (show i%3 = 1 ∨ i%3 = 2 ∨ i%3 = 0 by omega) with h|h|h
  · exact ⟨2,by decide,by decide,two.mpr h⟩
  · exact ⟨3,by decide,by decide,three.mpr h⟩
  · exact ⟨5,by decide,by decide,five.mpr h⟩

lemma distinct_phase {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (cop : (a (i+1)).Coprime (a (j+1))) : i%3 ≠ j%3 := by
  intro eq
  obtain ⟨x,y,z⟩ := index_classes i hi
  obtain ⟨r,s,t⟩ := index_classes j hj
  rcases (show i%3 = 1 ∨ i%3 = 2 ∨ i%3 = 0 by omega) with h|h|h
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (x.mpr h) (r.mpr (eq ▸ h)) cop
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) (y.mpr h) (s.mpr (eq ▸ h)) cop
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) (z.mpr h) (t.mpr (eq ▸ h)) cop

set_option maxHeartbeats 900000 in
/-- If every sufficiently late triple contains a multiple of p, then
every sufficiently late pair has a prime divisor at least p. -/
lemma pair_escape {p N : ℕ} (hp : p.Prime) (p7 : 7 ≤ p)
    (cover : ∀ n : ℕ, N ≤ n → p ∣ a (n+1)*a (n+2)*a (n+3)) :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n →
      ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q ∣ a (n+1)*a (n+2) := by
  classical
  let B := (range (N+1)).sup (fun i => a (i+1))
  obtain ⟨T,large⟩ := eventually_above ((primorial (p-1))^(B+1))
  refine ⟨T+N+1,?_⟩
  intro n late
  by_contra! below
  let u := a (n+1)
  let v := a (n+2)
  have hu : 0 < u := (consecutive_positive n).1
  have hv : 0 < v := (consecutive_positive n).2
  have bound : (u*v).primeFactors ⊆ Nat.primesLE (p-1) := by
    intro q h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primesLE.mpr ⟨by
      have hq : q < p := lt_of_not_ge (fun hle => below q pr hle d)
      omega,pr⟩
  have notp : ¬ p ∣ u*v := below _ hp le_rfl
  have carried : p ∣ a (n+3) := (hp.dvd_mul.mp (cover n (by omega))).resolve_left notp
  let y := ∏ q ∈ Nat.primesLE (p-1) \ (u*v).primeFactors, q
  have fy : y.primeFactors = Nat.primesLE (p-1) \ (u*v).primeFactors := fill_factors v u _
  have yp : 0 < y := fill_pos v u _
  have yl : 2 ≤ y := by
    obtain ⟨q,pr,hq,d⟩ := small_factor (n+2) (by omega)
    have gap : ¬ q ∣ u*v := by
      intro h
      apply Nat.not_coprime_of_dvd_of_dvd pr.one_lt d h
      exact (triple n).1.mul_right (triple n).2.1
    have m : q ∈ y.primeFactors := by
      rw [fy]
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
        fun h => gap (Nat.dvd_of_mem_primeFactors h)⟩
    exact pr.two_le.trans (Nat.le_of_dvd yp (Nat.dvd_of_mem_primeFactors m))
  let x := y^(B+1)
  have xp : 0 < x := by unfold x; positivity
  have xbig : B < x := lt_trans (show B < B+1 by omega)
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left yl _))
  have xsmall : x ≤ (primorial (p-1))^(B+1) := by
    apply Nat.pow_le_pow_left
    exact Nat.le_of_dvd (primorial_pos _) (fill_dvd v u _)
  have px : ¬ p ∣ x := by
    intro d
    have h : p ∈ y.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow d,yp.ne'⟩
    rw [fy] at h
    have := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1
    omega
  have fill := fill_works v u (p-1) hv hu bound
  have xv : x.Coprime v := (show y.Coprime v from fill.1).pow_left _
  have xu : x.Coprime u := (show y.Coprime u from fill.2.1).pow_left _
  have radx : IsPrimorial (rad (u*v*x)) := by
    refine ⟨p-1,?_⟩
    have same : (u*v*x).primeFactors = (u*v*y).primeFactors := by
      rw [Nat.primeFactors_mul (by positivity) xp.ne', Nat.primeFactors_mul (by positivity) yp.ne']
      rw [show x.primeFactors = y.primeFactors from Nat.primeFactors_pow y (Nat.succ_ne_zero _)]
    rw [rad,same]
    exact fill.2.2
  have fresh : x ∉ terms n := by
    intro mem
    obtain ⟨j,_,ej⟩ := (in_prefix n x).mp mem
    have latej : N+1 ≤ j := by
      by_contra! h
      have le : a (j+1) ≤ B := le_sup (f := fun t => a (t+1)) (mem_range.mpr h)
      omega
    rw [← ej] at xu xv
    have d₁ := distinct_phase (i := j) (j := n) (by omega) (by omega) xu
    have d₂ := distinct_phase (i := j) (j := n+1) (by omega) (by omega) xv
    apply px
    rw [← ej]
    exact (coverage_freezes_phase hp cover (i := j) (j := n+2)
      (by omega) (by omega) (by omega)).mpr carried
  have elt : 0 < x ∧ x ∉ terms n ∧ x.Coprime ((terms n).getD 0 0) ∧
      x.Coprime ((terms n).getD 1 0) ∧
      IsPrimorial (rad ((terms n).getD 1 0 * (terms n).getD 0 0 * x)) := by
    rw [(first_two n).1,(first_two n).2]
    exact ⟨xp,fresh,xv,xu,radx⟩
  exact (large (n+2) (by omega)).not_ge (((chosen n).2 elt).trans xsmall)

/-- Suppose q is the next prime after p. In a triple omitting q,
two overlapping pairs both containing a prime at least p must each
carry p. Their outer terms are coprime, so it occurs in the middle. -/
lemma middle {p q n : ℕ} (hq : q.Prime)
    (succ : ∀ r : ℕ, r.Prime → p ≤ r → r < q → r = p)
    (left : ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ r ∣ a (n+1)*a (n+2))
    (right : ∃ r : ℕ, r.Prime ∧ p ≤ r ∧ r ∣ a (n+2)*a (n+3))
    (miss : ¬q ∣ a (n+1)*a (n+2)*a (n+3)) : p ∣ a (n+2) := by
  have hp₁ := (consecutive_positive n).1
  have hp₂ := (consecutive_positive n).2
  have hp₃ := (consecutive_positive (n+1)).2
  have pos : 0 < a (n+1)*a (n+2)*a (n+3) := Nat.mul_pos (Nat.mul_pos hp₁ hp₂) hp₃
  have small := support_of_absence pos hq (triple n).2.2 miss
  obtain ⟨r,hr,rp,dr⟩ := left
  obtain ⟨s,hs,sp,ds⟩ := right
  have rEq := succ r hr rp (small r (Nat.mem_primeFactors.mpr
    ⟨hr,dvd_mul_of_dvd_left dr _,pos.ne'⟩))
  have sEq := succ s hs sp (small s (Nat.mem_primeFactors.mpr
    ⟨hs,by rw [mul_assoc]; exact dvd_mul_of_dvd_right ds _,pos.ne'⟩))
  subst r s
  by_contra gap
  exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt
    ((hs.dvd_mul.mp ds).resolve_left gap) ((hr.dvd_mul.mp dr).resolve_right gap) (triple n).1

/-- A permanent p forces its successor q to become permanent.
After the first sufficiently late omission of q, every third label
is divisible by q. -/
theorem permanent_next {p q N : ℕ} (hp : p.Prime) (p7 : 7 ≤ p) (hq : q.Prime)
    (succ : ∀ r : ℕ, r.Prime → p ≤ r → r < q → r = p)
    (cover : ∀ n : ℕ, N ≤ n → p ∣ a (n+1)*a (n+2)*a (n+3)) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → q ∣ a (n+1)*a (n+2)*a (n+3) := by
  obtain ⟨T,pairs⟩ := pair_escape hp p7 cover
  let P := fun i => p ∣ a (i+1)
  let Q := fun i => q ∣ a (i+1)
  have mid (i : ℕ) (h : T ≤ i) (miss : ¬ q ∣ a (i+1)*a (i+2)*a (i+3)) :
      P (i+1) := middle hq succ (pairs i h) (pairs (i+1) (by omega)) miss
  by_cases all : ∀ n : ℕ, T+N ≤ n → q ∣ a (n+1)*a (n+2)*a (n+3)
  · exact ⟨T+N,all⟩
  push Not at all
  obtain ⟨i,hi,gap⟩ := all
  have center := mid i (by omega) gap
  have frozen (j : ℕ) (hj : i ≤ j) (phase : j%3 = i%3) : P (j+1) :=
    (coverage_freezes_phase hp cover (i := i+1) (j := j+1)
      (by omega) (by omega) (by omega)).mp center
  have force (j : ℕ) (hj : i ≤ j) (phase : j%3 = i%3)
      (first : ¬ Q (j+1)) (second : ¬ Q (j+2)) : Q (j+3) := by
    by_contra third
    have gone : ¬ q ∣ a (j+2)*a (j+3)*a (j+4) := by
      rw [hq.dvd_mul,hq.dvd_mul]
      exact fun h => h.elim (fun d => d.elim first second) third
    have next := mid (j+1) (by omega) gone
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (frozen j hj phase) next (apart (j+1))
  have fixed (k : ℕ) : Q (i+3*k+3) := by
    induction k with
    | zero =>
      rw [hq.dvd_mul,hq.dvd_mul] at gap
      exact force i le_rfl rfl (fun h => gap (.inl (.inr h))) (fun h => gap (.inr h))
    | succ k ih =>
      have prev : Q (i+3*(k+1)) := by rwa [show i+3*(k+1)=i+3*k+3 by omega]
      refine force (i+3*(k+1)) (by omega) (by omega) ?_ ?_
      · exact fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt prev h (apart _)
      · exact fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h prev (triple _).1
  refine ⟨i+1,?_⟩
  intro n hn
  let k := (n-(i+1))/3
  have whereQ := fixed k
  have loc : i+3*k+3 = n ∨ i+3*k+3 = n+1 ∨ i+3*k+3 = n+2 := by
    unfold k
    omega
  rw [hq.dvd_mul,hq.dvd_mul]
  rcases loc with e|e|e <;> rw [e] at whereQ
  · exact .inl (.inl whereQ)
  · exact .inl (.inr whereQ)
  · exact .inr whereQ

/-- If seven stops dropping out, every prime is eventually present. -/
theorem permanent_all {N : ℕ}
    (cover : ∀ n : ℕ, N ≤ n → 7 ∣ a (n+1)*a (n+2)*a (n+3))
    (q : ℕ) (hq : q.Prime) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → q ∣ a (n+1)*a (n+2)*a (n+3) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases small : q ≤ 7
    · refine ⟨N, fun n hn => ?_⟩
      by_contra miss
      have pos := Nat.mul_pos (Nat.mul_pos (consecutive_positive n).1
        (consecutive_positive n).2) (consecutive_positive (n+1)).2
      exact (not_lt.mpr small) (support_of_absence pos hq (triple n).2.2 miss 7
        (Nat.mem_primeFactors.mpr ⟨by decide,cover n hn,pos.ne'⟩))
    let S := (range q).filter Nat.Prime
    have seven : 7 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
    let p := S.max' ⟨7,seven⟩
    have top (r : ℕ) (hr : r ∈ S) : r ≤ p := le_max' _ r hr
    have p7 := top _ seven
    have h : p ∈ S := max'_mem _ _
    obtain ⟨lt,pr⟩ := mem_filter.mp h
    obtain ⟨M,carry⟩ := ih p (mem_range.mp lt) pr
    refine permanent_next pr p7 hq ?_ carry
    intro r hr rp rlt
    exact le_antisymm (top r (mem_filter.mpr ⟨mem_range.mpr rlt,hr⟩)) rp

/-- A squarefree modulus can have arbitrarily small relative totient.
Induct on finite sets of primes, then use divergence of their reciprocals. -/
lemma thin_modulus (K : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ K * m.totient < m := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, (K : ℝ) < ∑ p ∈ s, (1 : ℝ) / (p.val : ℝ) := by
    by_contra! none
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by dsimp; positivity) none)
  have aux (t : Finset Nat.Primes) :
      let m := ∏ p ∈ t, p.val
      0 < m ∧ Squarefree m ∧
        (1 + ∑ p ∈ t, (1 : ℝ) / (p.val : ℝ)) * (m.totient : ℝ) ≤ m := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t fresh ih =>
      let m := ∏ q ∈ t, q.val
      have prime : p.val.Prime := p.property
      have cop : p.val.Coprime m := by
        apply prime.coprime_iff_not_dvd.mpr
        intro d
        obtain ⟨q,hq,dq⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff (fun z : Nat.Primes => z.val)).mp d
        have eq : p.val = q.val := (Nat.dvd_prime q.property).mp dq |>.resolve_left prime.ne_one
        exact fresh ((Subtype.ext eq : p = q).symm ▸ hq)
      change 0 < m ∧ Squarefree m ∧ _ at ih
      obtain ⟨mp,sq,le⟩ := ih
      rw [prod_insert fresh,sum_insert fresh]
      change 0 < p.val*m ∧ Squarefree (p.val*m) ∧ _ * ((p.val*m).totient : ℝ) ≤ _
      refine ⟨Nat.mul_pos prime.pos mp,(Nat.squarefree_mul cop).mpr
        ⟨(Nat.prime_iff.mp prime).squarefree,sq⟩,?_⟩
      rw [Nat.totient_mul cop,Nat.totient_prime prime, Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub prime.one_lt.le,Nat.cast_one]
      have p1 : (1 : ℝ) ≤ p.val := by exact_mod_cast prime.one_lt.le
      have t0 : (0 : ℝ) ≤ m.totient := by positivity
      have t1 : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
      have h : (1 / (p.val : ℝ)) * (p.val - 1 : ℝ) ≤ 1 := by
        rw [one_div,inv_mul_le_iff₀ (by linarith : 0 < (p.val : ℝ))]
        linarith
      change (1 + ∑ q ∈ t, (1 : ℝ) / (q.val : ℝ)) * (m.totient : ℝ) ≤ m at le
      nlinarith only [mul_le_mul_of_nonneg_right le (sub_nonneg.mpr p1),
        mul_le_mul_of_nonneg_right h t0, t1]
  let m := ∏ p ∈ s, p.val
  obtain ⟨mp,sq,le⟩ := aux s
  refine ⟨m,mp,sq,?_⟩
  have pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr mp
  have u := (mul_lt_mul_of_pos_right
    (show (K : ℝ) < 1 + ∑ p ∈ s, (1 : ℝ) / (p.val : ℝ) by linarith) pos).trans_le le
  exact_mod_cast u

lemma phase_residues {v : ℕ → ℕ} {d m : ℕ} (hd : 0 < d)
    (vp : ∀ i, 0 < v i) (mp : 0 < m) (sf : Squarefree m)
    (period : ∀ p : ℕ, p.Prime → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      i % d = j % d → (p ∣ v i ↔ p ∣ v j)) :
    ∃ (N : ℕ) (R : Finset ℕ), R.card ≤ d*m.totient ∧
      ∀ i, N ≤ i → v i % m ∈ R := by
  classical
  choose t ht using period
  let bound (p : ℕ) := if h : p.Prime then t p h else 0
  let N := m.primeFactors.sup bound
  have agree {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (same : i%d = j%d) :
      m.gcd (v i) = m.gcd (v j) := by
    have sq (k : ℕ) := sf.squarefree_of_dvd (Nat.gcd_dvd_left m (v k))
    have eq : (m.gcd (v i)).primeFactors = (m.gcd (v j)).primeFactors := by
      rw [Nat.primeFactors_gcd mp.ne' (vp i).ne', Nat.primeFactors_gcd mp.ne' (vp j).ne']
      ext p
      simp only [mem_inter]
      refine and_congr_right fun h => ?_
      have pr := Nat.prime_of_mem_primeFactors h
      have low : t p pr ≤ N := by
        have u : bound p ≤ N := le_sup (f := bound) h
        simpa [bound,pr] using u
      have iff := ht p pr i j (low.trans hi) (low.trans hj) same
      exact ⟨fun hi' => Nat.mem_primeFactors.mpr
        ⟨pr,iff.mp (Nat.dvd_of_mem_primeFactors hi'),(vp j).ne'⟩,
        fun hj' => Nat.mem_primeFactors.mpr
        ⟨pr,iff.mpr (Nat.dvd_of_mem_primeFactors hj'),(vp i).ne'⟩⟩
    exact (Nat.prod_primeFactors_of_squarefree (sq i)).symm.trans
      ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) eq).trans
      (Nat.prod_primeFactors_of_squarefree (sq j)))
  let rep := fun c : ℕ => c + d*N
  let F := fun c : ℕ => (range m).filter fun x => m.gcd x = m.gcd (v (rep c))
  have size (c : ℕ) (_ : c ∈ range d) : (F c).card ≤ m.totient := by
    have dv := Nat.gcd_dvd_left m (v (rep c))
    unfold F
    rw [← Nat.totient_div_of_dvd dv]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr mp)
      (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd dv))
  refine ⟨N,(range d).biUnion F,by simpa using card_biUnion_le_card_mul (range d) F _ size,?_⟩
  intro i hi
  refine mem_biUnion.mpr ⟨i%d,mem_range.mpr (Nat.mod_lt _ hd),mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ mp),?_⟩⟩
  have high : N ≤ rep (i%d) := by
    have boundN : N ≤ d*N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ d from hd)
    exact boundN.trans (Nat.le_add_left _ _)
  have eq : i%d = rep (i%d)%d := by simp [rep]
  exact (Nat.gcd_comm m (v i % m)).trans
    ((Nat.gcd_rec m (v i)).symm.trans (agree hi high eq))

/-- Count the initial segment separately by lifting to a multiple of
the modulus. No estimate on the time when the patterns settle is needed. -/
theorem sieve : H2 := by
  intro v d hd vp period K
  obtain ⟨m,mp,sf,thin⟩ := thin_modulus (K*d)
  obtain ⟨N,R,bound,stable⟩ := phase_residues hd vp mp sf period
  let L := K*N+1
  have lp : 0 < L := Nat.succ_pos _
  let M := m*L
  have pos : 0 < M := Nat.mul_pos mp lp
  let early := (range N).image fun i => v i % M
  let later := (R ×ˢ range L).image fun z => z.1 + m*z.2
  let A := (range M).filter fun r => ∃ i : ℕ, v i % M = r
  have sub : A ⊆ early ∪ later := by
    intro r h
    obtain ⟨lt,i,eq⟩ := mem_filter.mp h
    by_cases lo : i < N
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_range.mpr lo,eq⟩))
    have small : r / m < L := Nat.div_lt_of_lt_mul (mem_range.mp lt)
    have belongs : r % m ∈ R := by
      rw [← eq,Nat.mod_mod_of_dvd _ (show m ∣ M from dvd_mul_right m L)]
      exact stable i (by omega)
    exact mem_union.mpr (.inr (mem_image.mpr
      ⟨(r%m,r/m),mem_product.mpr ⟨belongs,mem_range.mpr small⟩,Nat.mod_add_div r m⟩))
  have earlySize : early.card ≤ N := card_image_le.trans (card_range N).le
  have lateSize : later.card ≤ R.card * L := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
  have size := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add earlySize lateSize))
  have tight : K*R.card+1 ≤ m := by
    have a := Nat.mul_le_mul_left K bound
    rw [← mul_assoc] at a
    exact Nat.succ_le_of_lt (lt_of_le_of_lt a thin)
  refine ⟨M,pos,?_⟩
  change K*A.card < m*L
  calc
    K*A.card ≤ K*(N + R.card*L) := Nat.mul_le_mul_left _ size
    _ < (K*R.card+1)*L := by
      rw [mul_add,add_mul,one_mul,← mul_assoc]
      have : K*N < L := Nat.lt_succ_self _
      omega
    _ ≤ m*L := Nat.mul_le_mul_right L tight

/-- Positive density along some arbitrarily long intervals is enough.
There is no restriction on where those intervals begin. -/
theorem from_intervals (K : ℕ)
    (dense : ∀ L : ℕ, ∃ b n : ℕ, L ≤ n ∧
      n ≤ K * ((Ico b (b+n)).filter fun x => ∃ i : ℕ, a (i+1) = x).card) :
    H1 := by
  refine ⟨2*K,?_⟩
  intro m mp
  obtain ⟨b,n,hn,hn'⟩ := dense m
  let U := (Ico b (b+n)).filter fun x => ∃ i : ℕ, a (i+1) = x
  let R := (range m).filter fun r => ∃ i : ℕ, a (i+1) % m = r
  let f := fun x : ℕ => (x%m,(x-b)/m)
  have sub : Set.MapsTo f U (R ×ˢ range (n/m+1) : Finset (ℕ × ℕ)) := by
    intro x hx
    obtain ⟨h,i,hi⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_Ico.mp h
    have lo : x-b ≤ n := by omega
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),
      i,by rw [hi]⟩,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lo))⟩
  have inj : Set.InjOn f U := by
    intro x hx y hy eq
    have lx := (mem_Ico.mp (mem_filter.mp hx).1).1
    have ly := (mem_Ico.mp (mem_filter.mp hy).1).1
    have mod : Nat.ModEq m x y := congrArg Prod.fst eq
    have div : (x-b)/m = (y-b)/m := congrArg Prod.snd eq
    have rem : (x-b)%m = (y-b)%m := mod.sub_right lx ly
    have val := Nat.div_add_mod (x-b) m
    rw [div,rem,Nat.div_add_mod] at val
    omega
  have cap := card_le_card_of_injOn f sub inj
  rw [card_product,card_range] at cap
  have bound : n ≤ K*(R.card*(n/m+1)) := hn'.trans (Nat.mul_le_mul_left K cap)
  have fit : (n/m+1)*m ≤ 2*n := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self n m
    omega
  change m ≤ 2*K*R.card
  by_contra! bad
  have sm := Nat.mul_lt_mul_of_pos_right bad (Nat.succ_pos (n/m))
  nlinarith only [fit,sm,bound]

/-- As a check on the scale, just the progression 2 modulo 30 from
the original conjecture would already give a factor of 30. -/
theorem from_progression (walk : ∀ k : ℕ, ∃ i : ℕ, a (i+1) = 30*k+2) :
    ∀ m : ℕ, 0 < m →
      m ≤ 30 * ((range m).filter fun r => ∃ i : ℕ, a (i+1) % m = r).card := by
  intro m mp
  let R := (range m).filter fun r => ∃ i : ℕ, a (i+1) % m = r
  let S := range ((m+29)/30)
  let f := fun k : ℕ => (30*k+2)%m
  have sub : Set.MapsTo f S R := by
    intro k _
    obtain ⟨i,hi⟩ := walk k
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),i,congrArg (·%m) hi⟩
  have inj : Set.InjOn f S := by
    intro i hi j hj h
    have u : i < (m+29)/30 := mem_range.mp hi
    have w : j < (m+29)/30 := mem_range.mp hj
    have eq : Nat.ModEq m (30*i+2) (30*j+2) := h
    have eq' := (Nat.ModEq.add_right_cancel' 2 eq).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have le := card_le_card_of_injOn f sub inj
  unfold S at le
  rw [card_range] at le
  change m ≤ 30 * R.card
  omega

/-- In the absence of arbitrarily late omissions of seven, the entire
range occupies an arbitrarily small fraction of the residue classes
for a suitable modulus. This is zero upper Buck density. -/
theorem sparse (h : H2) {N : ℕ}
    (cover : ∀ n : ℕ, N ≤ n → 7 ∣ a (n+1)*a (n+2)*a (n+3))
    (K : ℕ) : ∃ m : ℕ, 0 < m ∧
      K * ((range m).filter fun r => ∃ i : ℕ, a (i+1) % m = r).card < m := by
  apply h (fun i => a (i+1)) 3 (by decide) (fun i => (consecutive_positive i).1) _ K
  intro p hp
  obtain ⟨T,perm⟩ := permanent_all cover p hp
  exact ⟨T,fun i j hi hj e => coverage_freezes_phase hp perm hi hj e⟩

theorem main : H1 → H2 → OMA.R_oeis_a374916_R1_H2_R1.H1 := by
  rintro ⟨K,hK⟩ h N
  by_contra! cover
  obtain ⟨m,mp,less⟩ := sparse h cover K
  exact less.not_ge (hK m mp)

end OMA.R_oeis_a374916_R1_H2_R1_H1_R1
