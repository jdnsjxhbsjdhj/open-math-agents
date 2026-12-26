import OMAReductions.R_oeis_a319178_R1

-- Reduction oeis-a319178.R1.H2.R2 of step oeis-a319178.R1.H2
-- Credit: @marksbuild

/-!
# A319178 via three bilinear counts

Write X = 2n. Sift the three entries p, p-6 and X-p by removing
proper divisors through X^(2/5). The hypotheses involve no primality
tests. They compare two shifted and one reflected bilinear count to
the number R of surviving rows. Both inequalities remain conjectural.

Every composite survivor is uniquely ab with a and b prime and
X^(2/5) < a ≤ b < X^(3/5). Thus product counts in this small box measure
incidences exactly, with no divisor-function loss. The unconditional
inequality surplus converts any gain over incidences to an actual lower
bound on the OEIS count, allowing both orientations of a pair.

We also establish partial results on the distribution of successes
and limitations of using just a list of small p.

* smallAP and allAP give unconditionally infinitely many successes in
  every residue mod m for 0 < m < 30808063, or indeed any m with at most
  five distinct prime factors above 7. A checked six-column table and
  Dirichlet give a fixed p ≤ 1123 for each such progression.
* blocks gives consecutive intervals of arbitrary length B+1 on which
  every representation requires BOTH primes above B+6. This is
  unconditional and the endpoint is at most 4^(3B+6).
* logarithmic and infinitelyMany give necessary lower bounds on gap-six
  prime pairs with exclusions at every prime divisor of any modulus.
  These last conclusions, and bothClasses, assume the tail conjecture.
-/

namespace OMA.R_oeis_a319178_R1_H2_R2

open Finset Filter OMA.S_oeis_a319178
open scoped Classical

/-- Two shifted bilinear counts in the sifted set. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let X := 2*n
    let sift := fun v : ℕ => ∀ d ∈ Icc 2 v, d^5 ≤ X^2 → d ∣ v → d = v
    let R := (Icc 11 (X-5)).filter fun p => sift p ∧ sift (p-6) ∧ sift (X-p)
    let B := ((Icc 2 X.sqrt) ×ˢ (Icc 2 X)).filter fun uv =>
      uv.1 ≤ uv.2 ∧ X^2 < uv.1^5 ∧ uv.2^5 < X^3 ∧ uv.1*uv.2 ≤ X
    let U := B.filter fun uv => uv.1*uv.2 ∈ R
    let V := B.filter fun uv => uv.1*uv.2+6 ∈ R
    3*(U.card+V.card) ≤ 2*R.card

/-- A reflected bilinear count in the same sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let X := 2*n
    let sift := fun v : ℕ => ∀ d ∈ Icc 2 v, d^5 ≤ X^2 → d ∣ v → d = v
    let R := (Icc 11 (X-5)).filter fun p => sift p ∧ sift (p-6) ∧ sift (X-p)
    let B := ((Icc 2 X.sqrt) ×ˢ (Icc 2 X)).filter fun uv =>
      uv.1 ≤ uv.2 ∧ X^2 < uv.1^5 ∧ uv.2^5 < X^3 ∧ uv.1*uv.2 ≤ X
    let W := B.filter fun uv => X-uv.1*uv.2 ∈ R
    3*W.card < R.card

lemma above (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) : 5 ≤ p := by
  have := hp.eq_two_or_odd
  omega

/-- Order the pair by the prime having a prime predecessor at distance six.
This order is independent of the smaller-first order used by OEIS. -/
theorem counted (n : ℕ) : 0 < a n ↔
    ∃ p q : ℕ, p.Prime ∧ (p-6).Prime ∧ q.Prime ∧ 3 < q ∧ p+q = 2*n := by
  classical
  unfold a
  rw [card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hp',h1,h2,h3,h4,h5⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hp').2
    rcases h5 with h|h
    · exact ⟨p,2*n-p,h1,h,h3,h4,by omega⟩
    · exact ⟨2*n-p,p,h3,h,h1,h2,by omega⟩
  · rintro ⟨p,q,hp,hd,hq,hq',he⟩
    have := hd.two_le
    have h5 := above q hq hq'
    rcases le_total p q with h|h
    · refine ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
      unfold IsCounted
      rw [show 2*n-p = q by omega]
      exact ⟨hp,by omega,hq,hq',Or.inl hd⟩
    · refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,by omega⟩,?_⟩⟩
      unfold IsCounted
      rw [show 2*n-q = p by omega]
      exact ⟨hq,hq',hp,by omega,Or.inr hd⟩

lemma primeResidue (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) :
    p%3 = 1 ∨ p%3 = 2 := by
  have : ¬3 ∣ p := fun d => (ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 3) hp).mp d)
  omega

lemma paired (n p q : ℕ) (hn : n%3 ≠ 0)
    (hp : Nat.Prime p) (h : 3 < p) (hq : Nat.Prime q) (h' : 3 < q)
    (he : p+q = 2*n) : p%3 = n%3 ∧ q%3 = n%3 := by
  have := primeResidue p hp h
  have := primeResidue q hq h'
  omega

/-- Large primes q in a progression force the paired prime p to avoid
a prescribed residue simultaneously at every prime divisor of m. -/
lemma exclusions (m r k p q : ℕ) (hq : Nat.Prime q) (big : m < q)
    (hm : 0 < m) (he : p+q = 2*(m*k+r)) (d : ℕ) (hd : Nat.Prime d) (hdm : d ∣ m) :
    p%d ≠ (2*r)%d := by
  intro h
  have aux : d ∣ 2*(m*k) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdm k) 2
  have eq : (p+q)%d = p%d := by
    rw [he,mul_add,Nat.add_mod,Nat.mod_eq_zero_of_dvd aux,zero_add,Nat.mod_mod,h]
  have z : Nat.ModEq d (p+q) (p+0) := by simpa [Nat.ModEq] using eq
  have hz : d ∣ q := Nat.dvd_of_mod_eq_zero (by
    simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' p z)
  have heq := (Nat.prime_dvd_prime_iff_eq hd hq).mp hz
  have := Nat.le_of_dvd hm hdm
  omega

/-- Count successes even if the global conjecture is false. Small complementary
primes are charged in reverse order. Every other representation has a first
coordinate in the restricted list of prime pairs. -/
lemma coverage (m r X : ℕ) (hm : 0 < m) (hr : r < m)
    (K : Finset ℕ) (hK : ∀ k ∈ K, k < X ∧ 0 < a (m*k+r)) :
    let L := 2*m*X
    let C := L.primesLE.filter fun p => (p-6).Prime ∧
      ∀ d : ℕ, d.Prime → d ∣ m → p%d ≠ (2*r)%d
    K.card ≤ (C.card + m.primeCounting)*L.primeCounting := by
  intro L C
  have hc : K.card ≤ ((C ∪ m.primesLE) ×ˢ L.primesLE).card := by
    apply Finset.card_le_card_of_surjOn (fun pq => (pq.1+pq.2)/2/m)
    intro k hk
    obtain ⟨hk',ha⟩ := hK k hk
    obtain ⟨p,q,hp,hd,hq,_,he⟩ := (counted _).mp ha
    have hu : p+q ≤ L := by
      have := Nat.mul_le_mul_left m (show k+1 ≤ X from hk')
      rw [Nat.mul_add,mul_one] at this
      dsimp [L]
      rw [mul_assoc]
      omega
    have pL : p ∈ L.primesLE := Nat.mem_primesLE.mpr ⟨by omega,hp⟩
    have qL : q ∈ L.primesLE := Nat.mem_primesLE.mpr ⟨by omega,hq⟩
    have eq : (p+q)/2/m = k := by
      rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.mul_add_div hm,
        Nat.div_eq_of_lt hr,add_zero]
    by_cases small : q ≤ m
    · have hq' := Nat.mem_primesLE.mpr ⟨small,hq⟩
      exact ⟨(q,p),mem_product.mpr ⟨mem_union_right _ hq',pL⟩,by dsimp; rwa [add_comm]⟩
    · have pC : p ∈ C := mem_filter.mpr
        ⟨pL,hd,exclusions m r k p q hq (by omega) hm he⟩
      exact ⟨(p,q),mem_product.mpr ⟨mem_union_left _ pC,qL⟩,eq⟩
  rw [card_product,Nat.primesLE_card_eq_primeCounting] at hc
  apply hc.trans
  apply Nat.mul_le_mul_right
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact card_union_le _ _

lemma pairsNeeded (h : OMA.R_oeis_a319178_R1.H2)
    (m r X : ℕ) (hm : 0 < m) (hr : r < m) :
    let L := 2*m*X
    let C := L.primesLE.filter fun p => (p-6).Prime ∧
      ∀ d : ℕ, d.Prime → d ∣ m → p%d ≠ (2*r)%d
    X-3001 ≤ (C.card + m.primeCounting)*L.primeCounting := by
  have hc := coverage m r X hm hr (Ico 3001 X) (by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact ⟨hu,h _ (by have := Nat.le_mul_of_pos_left k hm; omega)⟩)
  simpa only [Nat.card_Ico] using hc

lemma primeUpper : ∀ᶠ N : ℕ in atTop,
    (N.primeCounting : ℝ) * Real.log N ≤ 4*N := by
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1)),eventually_ge_atTop (2 : ℕ)] with N hu h
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  rw [Nat.floor_natCast] at hu
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  exact ((le_div_iff₀ (Real.log_pos hN)).mp hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma growthAux (X m C : ℕ) (hX : 6002 ≤ X) (hm : 0 < m)
    (hc : X-3001 ≤ C * (2*m*X).primeCounting)
    (hπ : ((2*m*X).primeCounting : ℝ) * Real.log ((2*m*X : ℕ) : ℝ)
      ≤ 4*((2*m*X : ℕ) : ℝ)) :
    Real.log ((2*m*X : ℕ) : ℝ) ≤ 16*(m : ℝ)*C := by
  have h : X ≤ 2*(C*(2*m*X).primeCounting) := by omega
  have hn : 1 ≤ 2*m*X := by have := Nat.le_mul_of_pos_left X (by omega : 0 < 2*m); omega
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ((2*m*X : ℕ) : ℝ) by exact_mod_cast hn)
  have he : (X:ℝ) ≤ 2*(C:ℝ)*(2*m*X).primeCounting := by
    rw [mul_assoc]
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by exact_mod_cast (show 0 < X by omega))
  calc
    _ ≤ (2*(C:ℝ)*(2*m*X).primeCounting)*Real.log ((2*m*X : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right he hl
    _ = 2*(C:ℝ)*((2*m*X).primeCounting * Real.log ((2*m*X : ℕ) : ℝ)) := by ring
    _ ≤ 2*(C:ℝ)*(4*((2*m*X : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hπ (by positivity)
    _ = _ := by push_cast; ring

/-- Uniform in the modulus and in the residue. In every fixed progression
the conjecture forces at least logarithmically many compatible prime pairs. -/
theorem logarithmic (h : OMA.R_oeis_a319178_R1.H2) :
    ∀ᶠ X : ℕ in atTop, ∀ m r : ℕ, 0 < m → r < m →
      let L := 2*m*X
      let C := L.primesLE.filter fun p => (p-6).Prime ∧
        ∀ d : ℕ, d.Prime → d ∣ m → p%d ≠ (2*r)%d
      Real.log L ≤ 16*(m:ℝ)*((C.card:ℝ)+m.primeCounting) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 primeUpper
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (6002:ℕ)] with X hx hX
  intro m r hm hr L C
  have hL : N ≤ L := hx.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*m))
  rw [← Nat.cast_add]
  exact growthAux X m _ hX hm (pairsNeeded h m r X hm hr) (hN L hL)

theorem infinitelyMany (h : OMA.R_oeis_a319178_R1.H2) (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p-6).Prime ∧
      ∀ d : ℕ, d.Prime → d ∣ m → p%d ≠ (2*r)%d} := by
  intro hf
  let F := hf.toFinset
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have high := (Real.tendsto_log_atTop.comp t).eventually
    (eventually_gt_atTop (16*(m:ℝ)*((F.card:ℝ)+m.primeCounting)))
  obtain ⟨X,hX,hbig,hpos⟩ := ((logarithmic h).and (high.and (eventually_ge_atTop 1))).exists
  let L := 2*m*X
  let C := L.primesLE.filter fun p => (p-6).Prime ∧
    ∀ d : ℕ, d.Prime → d ∣ m → p%d ≠ (2*r)%d
  have sub : C ⊆ F := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact hf.mem_toFinset.mpr ⟨(Nat.mem_primesLE.mp h1).2,h2⟩
  have hXL : X ≤ L := Nat.le_mul_of_pos_left _ (by omega : 0 < 2*m)
  apply (not_lt_of_ge (show Real.log X ≤ 16*(m:ℝ)*((F.card:ℝ)+m.primeCounting) from ?_)) hbig
  calc
    _ ≤ Real.log L := Real.log_le_log (by positivity) (by exact_mod_cast hXL)
    _ ≤ 16*(m:ℝ)*((C.card:ℝ)+m.primeCounting) := hX m r hm hr
    _ ≤ _ := by gcongr

lemma escape (B N t p q : ℕ) (large : 3*B+6 < N) (mult : primorial (3*B+6) ∣ N)
    (ht : t ≤ B) (hp : 3 < p) (hq : q.Prime) (he : p+q = 2*(N-t)) : B+6 < p := by
  by_contra! h
  let d := (p+2*t).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd' : d ≤ p+2*t := Nat.minFac_le (by omega)
  have dN : d ∣ N := dvd_trans (hd.dvd_primorial_iff.mpr (by omega)) mult
  have hdiv : d ∣ (p+2*t)+q := by
    rw [show (p+2*t)+q = 2*N by omega]
    exact dvd_mul_of_dvd_right dN _
  have dq : d ∣ q := (Nat.dvd_add_iff_right (Nat.minFac_dvd _)).mpr hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hd hq).mp dq
  omega

/-- Long consecutive blocks force both summands, and hence any shifted
prime, to be large. The endpoint is at most exponential in the length. -/
theorem blocks (B : ℕ) :
    ∃ N : ℕ, 3*B+6 < N ∧ N ≤ 4^(3*B+6) ∧
      ∀ t ≤ B, ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q →
        p+q = 2*(N-t) → B+6 < p ∧ B+6 < q := by
  let N := primorial (3*B+6)
  have h : 3*B+6 < N := lt_primorial_self (by omega)
  refine ⟨N,h,primorial_le_four_pow _,?_⟩
  intro t ht p q hp hq hp' hq' he
  exact ⟨escape B N t p q h (dvd_refl _) ht hp' hq he,
    escape B N t q p h (dvd_refl _) ht hq' hp (by omega)⟩

/-- Conditional on the tail, even both residue classes modulo three
supply arbitrarily large prime pairs of gap six. -/
theorem bothClasses (h : OMA.R_oeis_a319178_R1.H2) (B j : ℕ) (hj : j = 1 ∨ j = 2) :
    ∃ p : ℕ, p.Prime ∧ (p-6).Prime ∧ B < p-6 ∧ p%3 = j := by
  obtain ⟨K,hK,hB⟩ : ∃ K : ℕ, 3000 < K ∧ B ≤ K := ⟨B+3001, by omega, by omega⟩
  obtain ⟨N,hn,_,hb⟩ := blocks K
  have ht : ∃ t ≤ 2, (N-t)%3 = j := by
    by_cases h0 : N%3 = j
    · exact ⟨0,by omega,by omega⟩
    by_cases h1 : (N-1)%3 = j
    · exact ⟨1,by omega,h1⟩
    · exact ⟨2,by omega,by omega⟩
  obtain ⟨t,t2,ht⟩ := ht
  have hN : 3000 < N-t := by omega
  have success := h (N-t) hN
  obtain ⟨p,q,hp,hd,hq,hq',he⟩ := (counted (N-t)).mp success
  have p3 : 3 < p := by have := hd.two_le; omega
  have hp' := (hb t (by omega) p q hp hq p3 hq' he).1
  have hmod := paired (N-t) p q (by omega) hp p3 hq hq' he
  exact ⟨p,hp,hd,by omega,by omega⟩

lemma progress (m r p : ℕ) (hm : 0 < m)
    (hp : Nat.Prime p) (hd : Nat.Prime (p-6))
    (safe : ∀ d : ℕ, d.Prime → d ∣ 2*m → p%d ≠ (2*r)%d) :
    ∀ B : ℕ, ∃ n > B, n ≡ r [MOD m] ∧ 0 < a n := by
  let Q := 2*r+2*m*p-p
  have eq : p + Q = 2*r+2*m*p := by
    have low := Nat.le_mul_of_pos_left p (show 0 < 2*m by omega)
    dsimp [Q]
    omega
  have e : Nat.ModEq (2*m) (p+Q) (2*r) := by
    rw [eq]
    exact Nat.modEq_iff_dvd.mpr (by push_cast; exact ⟨-(p:ℤ),by ring⟩)
  have hc : Q.Coprime (2*m) := by
    apply Nat.coprime_of_dvd
    intro d hdp hdQ hdm
    have hp' : Nat.ModEq d (p+Q) (2*r) := e.of_dvd hdm
    apply safe d hdp hdm
    rw [← show (p+Q)%d = (2*r)%d from hp',Nat.add_mod,Nat.mod_eq_zero_of_dvd hdQ,
      add_zero,Nat.mod_mod]
  intro B
  obtain ⟨q,hbig,hq,he⟩ := Nat.forall_exists_prime_gt_and_modEq (2*B+3)
    (show 2*m ≠ 0 by omega) hc
  have heq : p+q ≡ 2*r [MOD 2*m] := (he.add_left p).trans e
  have even := heq.of_dvd (show 2 ∣ 2*m by simp)
  have eu : (p+q)%2 = 0 := by simpa [Nat.ModEq] using even
  let n := (p+q)/2
  have hh : p+q = 2*n := by dsimp [n]; omega
  rw [hh] at heq
  exact ⟨n,by omega,Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) heq,
    (counted n).mpr ⟨p,q,hp,hd,hq,by omega,hh⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Each row gives six upper members of gap-six prime pairs. All six
avoid the forbidden residues at the first four primes and are pairwise
distinct modulo every larger prime. The table is checked in the kernel. -/
lemma table (r : ℕ) :
    ∃ f : Fin 6 → ℕ, (∀ i, f i ≤ 1123 ∧ (f i).Prime ∧ (f i - 6).Prime ∧
        f i % 2 ≠ 0 ∧ f i % 3 ≠ (2*r)%3 ∧ f i % 5 ≠ (2*r)%5 ∧ f i % 7 ≠ (2*r)%7) ∧
      ∀ i j, i < j → f i < f j ∧ (f j - f i) ∣ 210^8 := by
  let T : List (List ℕ) :=
    [[11, 13, 17, 19, 23, 29],
     [13, 19, 43, 73, 103, 313],
     [17, 47, 107, 197, 257, 317],
     [17, 19, 23, 29, 37, 47],
     [19, 37, 67, 79, 109, 229],
     [11, 23, 29, 47, 53, 173],
     [11, 13, 23, 29, 43, 53],
     [13, 37, 43, 67, 73, 163],
     [17, 29, 47, 53, 59, 89],
     [17, 19, 29, 47, 59, 89],
     [19, 37, 43, 67, 73, 79],
     [11, 53, 173, 179, 263, 389],
     [11, 13, 23, 53, 173, 263],
     [13, 37, 43, 67, 73, 163],
     [11, 59, 179, 599, 659, 1019],
     [11, 13, 29, 53, 109, 173],
     [13, 19, 43, 73, 103, 163],
     [11, 17, 23, 47, 53, 107],
     [13, 17, 19, 23, 37, 73],
     [19, 37, 67, 79, 109, 229],
     [11, 17, 23, 29, 53, 59],
     [11, 13, 19, 23, 29, 43],
     [13, 43, 67, 73, 103, 283],
     [17, 29, 89, 113, 197, 449],
     [11, 17, 19, 29, 47, 59],
     [13, 19, 37, 67, 73, 109],
     [11, 29, 53, 173, 179, 389],
     [11, 17, 53, 67, 107, 137],
     [13, 19, 37, 43, 67, 73],
     [11, 59, 179, 599, 659, 1019],
     [13, 17, 19, 23, 29, 37],
     [19, 43, 73, 79, 103, 163],
     [11, 17, 23, 47, 53, 107],
     [13, 19, 23, 29, 37, 43],
     [37, 157, 277, 337, 577, 757],
     [11, 17, 23, 29, 47, 53],
     [11, 13, 29, 53, 109, 173],
     [13, 37, 73, 157, 163, 373],
     [17, 23, 29, 47, 53, 59],
     [11, 17, 19, 47, 59, 67],
     [13, 19, 37, 43, 67, 163],
     [11, 53, 179, 263, 389, 683],
     [11, 13, 23, 53, 173, 263],
     [13, 19, 43, 67, 73, 103],
     [17, 29, 89, 197, 269, 449],
     [11, 17, 19, 23, 29, 47],
     [13, 19, 73, 103, 109, 163],
     [11, 23, 47, 53, 173, 263],
     [13, 17, 23, 29, 37, 53],
     [19, 37, 67, 79, 109, 229],
     [11, 17, 29, 47, 53, 59],
     [13, 19, 23, 43, 73, 103],
     [37, 157, 277, 337, 373, 757],
     [17, 23, 47, 53, 59, 107],
     [11, 29, 109, 137, 179, 389],
     [13, 37, 43, 67, 73, 163],
     [11, 29, 53, 173, 179, 389],
     [11, 17, 47, 53, 67, 137],
     [13, 19, 37, 43, 73, 163],
     [11, 59, 179, 599, 659, 1019],
     [11, 13, 23, 53, 173, 263],
     [13, 19, 43, 103, 163, 313],
     [17, 23, 53, 107, 113, 233],
     [13, 17, 19, 23, 29, 37],
     [19, 109, 199, 229, 379, 829],
     [17, 29, 89, 113, 197, 449],
     [11, 19, 23, 29, 43, 59],
     [13, 37, 67, 73, 157, 163],
     [23, 53, 107, 113, 233, 863],
     [11, 17, 59, 67, 107, 179],
     [13, 19, 37, 43, 67, 73],
     [11, 29, 53, 173, 179, 389],
     [13, 23, 37, 43, 73, 163],
     [19, 37, 43, 67, 73, 79],
     [17, 47, 89, 107, 137, 257],
     [11, 13, 19, 23, 29, 43],
     [43, 73, 163, 283, 883, 1123],
     [11, 17, 23, 47, 53, 107],
     [13, 19, 29, 109, 229, 269],
     [19, 79, 199, 229, 379, 439],
     [11, 17, 23, 29, 47, 53],
     [11, 13, 23, 53, 173, 263],
     [13, 43, 103, 163, 313, 463],
     [17, 23, 29, 53, 59, 113],
     [11, 17, 19, 29, 47, 59],
     [13, 19, 43, 67, 73, 103],
     [29, 59, 89, 239, 269, 509],
     [11, 17, 23, 47, 53, 107],
     [13, 19, 37, 67, 73, 109],
     [11, 179, 389, 599, 659, 1019],
     [11, 13, 17, 23, 29, 53],
     [13, 19, 43, 73, 103, 163],
     [11, 47, 53, 137, 173, 263],
     [13, 17, 19, 23, 29, 37],
     [19, 37, 67, 79, 109, 229],
     [11, 17, 23, 47, 53, 59],
     [11, 13, 19, 23, 29, 43],
     [13, 37, 43, 67, 73, 163],
     [17, 23, 29, 47, 53, 59],
     [11, 17, 19, 29, 47, 59],
     [13, 19, 37, 43, 73, 163],
     [11, 29, 53, 173, 179, 389],
     [11, 13, 23, 53, 173, 263],
     [13, 19, 37, 43, 67, 163],
     [11, 59, 179, 599, 659, 1019]]
  let row := fun (t : Fin 105) (i : Fin 6) => (T.getD t.val []).getD i.val 0
  have check : ∀ t : Fin 105, (∀ i, row t i ≤ 1123 ∧ (row t i).Prime ∧
      (row t i - 6).Prime ∧ row t i % 2 ≠ 0 ∧ row t i % 3 ≠ (2*t.val)%3 ∧
      row t i % 5 ≠ (2*t.val)%5 ∧ row t i % 7 ≠ (2*t.val)%7) ∧
      ∀ i j, i < j → row t i < row t j ∧ (row t j - row t i) ∣ 210^8 := by
    unfold row T
    decide +kernel
  let t : Fin 105 := ⟨r%105,by omega⟩
  obtain ⟨c,h⟩ := check t
  refine ⟨row t,?_,h⟩
  intro i
  obtain ⟨l,hp,hd,h2,h3,h5,h7⟩ := c i
  have ht : t.val = r%105 := rfl
  exact ⟨l,hp,hd,h2,by omega,by omega,by omega⟩

lemma bigDoesNotDivide (d : ℕ) (hd : d.Prime) (big : 7 < d) : ¬d ∣ 210 := by
  rw [show 210 = 2*(3*(5*7)) by rfl,hd.dvd_mul,hd.dvd_mul,hd.dvd_mul]
  rintro (h|h|h|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

/-- At most one of the six candidates is excluded by each larger prime. -/
theorem admissible (m r : ℕ) (hm : 0 < m)
    (few : (m.primeFactors.filter (7 < ·)).card ≤ 5) :
    ∃ p ≤ 1123, Nat.Prime p ∧ (p-6).Prime ∧
        ∀ d : ℕ, d.Prime → d ∣ 2*m → p%d ≠ (2*r)%d := by
  obtain ⟨f,hf,hs⟩ := table r
  by_contra! h
  have bad : ∀ i, ∃ d ∈ m.primeFactors.filter (7 < ·), f i % d = (2*r)%d := by
    intro i
    obtain ⟨l,hp,hp',h2,h3,h5,h7⟩ := hf i
    obtain ⟨d,hd,hdm,he⟩ := h (f i) l hp hp'
    have gt : 7 < d := by
      by_contra! h7d
      have small : ∀ a : Fin 8, a.val.Prime → a.val = 2 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 := by
        decide
      have cases : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := small ⟨d,by omega⟩ hd
      rcases cases with rfl|rfl|rfl|rfl <;> omega
    have dvm : d ∣ m := (hd.dvd_mul.mp hdm).resolve_left (by
      intro h2d
      have := Nat.le_of_dvd (by decide : 0 < 2) h2d
      omega)
    exact ⟨d,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hd,dvm,hm.ne'⟩,gt⟩,he⟩
  choose g hg he using bad
  have sep : ∀ i j, i < j → g i ≠ g j := by
    intro i j hij eq
    obtain ⟨hmem,hbig⟩ := mem_filter.mp (hg i)
    have hprime := (Nat.mem_primeFactors.mp hmem).1
    have heq : f i ≡ f j [MOD g i] := by
      change f i % g i = f j % g i
      rw [he i,eq,he j]
    obtain ⟨lt,dv⟩ := hs i j hij
    exact bigDoesNotDivide _ hprime hbig
      (hprime.dvd_of_dvd_pow (dvd_trans ((Nat.modEq_iff_dvd' lt.le).mp heq) dv))
  have card : (univ : Finset (Fin 6)).card ≤ (m.primeFactors.filter (7 < ·)).card := by
    refine card_le_card_of_injOn g (fun i _ => hg i) ?_
    intro i _ j _ eq
    exact le_antisymm (le_of_not_gt fun h => sep _ _ h eq.symm) (le_of_not_gt fun h => sep _ _ h eq)
  simp only [card_univ,Fintype.card_fin] at card
  omega

/-- Unconditionally, successes are unbounded in every progression
whose modulus has at most five distinct prime divisors above seven.
In fact the very same small p works throughout the construction. -/
theorem allAP (m r : ℕ) (hm : 0 < m)
    (few : (m.primeFactors.filter (7 < ·)).card ≤ 5) :
    ∀ B : ℕ, ∃ n > B, n ≡ r [MOD m] ∧ 0 < a n := by
  obtain ⟨p,_,hp,hd,safe⟩ := admissible m r hm few
  exact progress m r p hm hp hd safe

lemma sixPrimeBound (f : Fin 6 ↪o ℕ) (hf : ∀ i, (f i).Prime ∧ 7 < f i) :
    30808063 ≤ ∏ i, f i := by
  let g : Fin 6 → ℕ := ![11,13,17,19,23,29]
  have next : ∀ a : Fin 30, a.val.Prime → 7 < a.val →
      (11 ≤ a.val ∧ (11 < a.val → 13 ≤ a.val) ∧ (13 < a.val → 17 ≤ a.val) ∧
        (17 < a.val → 19 ≤ a.val) ∧ (19 < a.val → 23 ≤ a.val) ∧
        (23 < a.val → 29 ≤ a.val)) := by decide
  have bound : ∀ i, g i ≤ f i := by
    have chain : ∀ i, 11 ≤ f i ∧ (11 < f i → 13 ≤ f i) ∧ (13 < f i → 17 ≤ f i) ∧
        (17 < f i → 19 ≤ f i) ∧ (19 < f i → 23 ≤ f i) ∧ (23 < f i → 29 ≤ f i) := by
      intro i
      by_cases h : f i < 30
      · exact next ⟨f i,h⟩ (hf i).1 (hf i).2
      · omega
    have h0 := (chain 0).1
    have h1 := (chain 1).2.1 (lt_of_le_of_lt h0 (f.strictMono (by decide : (0 : Fin 6) < 1)))
    have h2 := (chain 2).2.2.1 (lt_of_le_of_lt h1 (f.strictMono (by decide : (1 : Fin 6) < 2)))
    have h3 := (chain 3).2.2.2.1 (lt_of_le_of_lt h2 (f.strictMono (by decide : (2 : Fin 6) < 3)))
    have h4 := (chain 4).2.2.2.2.1 (lt_of_le_of_lt h3 (f.strictMono (by decide : (3 : Fin 6) < 4)))
    have h5 := (chain 5).2.2.2.2.2 (lt_of_le_of_lt h4 (f.strictMono (by decide : (4 : Fin 6) < 5)))
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have val : (∏ i, g i) = 30808063 := by
    simp [Fin.prod_univ_succ,g]
  rw [← val]
  exact prod_le_prod' (fun i _ => bound i)

theorem smallAP (m r : ℕ) (hm : 0 < m) (small : m < 30808063) :
    ∀ B : ℕ, ∃ n > B, n ≡ r [MOD m] ∧ 0 < a n := by
  apply allAP m r hm
  let S := m.primeFactors.filter (7 < ·)
  by_contra! h
  have six : 6 ≤ S.card := h
  let f := S.orderEmbOfCardLe six
  have hf : ∀ i, f i ∈ S := S.orderEmbOfCardLe_mem six
  have dvd : ∏ i, f i ∣ m := by
    have incl : univ.image f ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp (hf i)).1
    have aux := dvd_trans (prod_dvd_prod_of_subset _ _ (fun x => x) incl)
      (Nat.prod_primeFactors_dvd m)
    rw [prod_image f.injective.injOn] at aux
    exact aux
  exact small.not_ge ((sixPrimeBound f (fun i =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp (hf i)).1).1,(mem_filter.mp (hf i)).2⟩)).trans
      (Nat.le_of_dvd hm dvd))

/-- Sifting up to X^(2/5) leaves only primes and products of two
primes, both strictly between X^(2/5) and X^(3/5). -/
lemma factor (X v : ℕ) (lo : 2 ≤ v) (hi : v ≤ X) (comp : ¬v.Prime)
    (sift : ∀ d ∈ Icc 2 v, d^5 ≤ X^2 → d ∣ v → d = v) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ X^2 < a^5 ∧ b^5 < X^3 ∧ a*b = v := by
  let a := v.minFac
  let b := v / a
  have ha : Nat.Prime a := Nat.minFac_prime (by omega)
  have ha2 := ha.two_le
  have ha0 := ha.pos
  have hd : a ∣ v := Nat.minFac_dvd _
  have hab : a*b = v := Nat.mul_div_cancel' hd
  have small : a^2 ≤ v := Nat.minFac_sq_le_self (by omega) comp
  have ab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha0
    rw [hab,← sq]
    exact small
  have al : a ≤ v := Nat.le_of_dvd (by omega) hd
  have cut : X^2 < a^5 := by
    by_contra! h
    have eq := sift a (mem_Icc.mpr ⟨ha2,al⟩) h hd
    exact comp (eq ▸ ha)
  have cube : X < a^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact cut.trans_le (Nat.pow_le_pow_right ha0 (by decide))
  have hb : b.Prime := by
    by_contra h
    let d := b.minFac
    have hd' : d.Prime := Nat.minFac_prime (by omega)
    have hda : a ≤ d := Nat.minFac_le_of_dvd hd'.two_le
      (dvd_trans (Nat.minFac_dvd b) (hab ▸ dvd_mul_left b a))
    have aa : a^2 ≤ b := (Nat.pow_le_pow_left hda 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    apply cube.not_ge
    rw [pow_succ']
    exact (Nat.mul_le_mul_left a aa).trans (hab.trans_le hi)
  have top : b^5 < X^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := X^2)
    calc
      _ < a^5*b^5 := Nat.mul_lt_mul_of_pos_right cut (pow_pos hb.pos _)
      _ = (a*b)^5 := (mul_pow _ _ _).symm
      _ ≤ X^5 := by rw [hab]; gcongr
      _ = X^2*X^3 := pow_add X 2 3
  exact ⟨a,b,ha,hb,ab,cut,top,hab⟩

/-- A composite survivor has a unique factorization in the indicated
box, with unordered factors sorted once even in the square case. -/
lemma uniqueFactors (a b x y : ℕ) (hp : a.Prime) (hq : b.Prime) (hab : a ≤ b)
    (h2 : 2 ≤ x) (hxy : x ≤ y) (he : x*y = a*b) : x = a ∧ y = b := by
  have hv : a ∣ x*y := by rw [he]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hv with u|u
  · obtain ⟨z,hz⟩ := u
    rw [hz,mul_assoc] at he
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos he
    have hdy : y ∣ b := by rw [← eq]; exact dvd_mul_left _ _
    have ey := (hq.eq_one_or_self_of_dvd y hdy).resolve_left (by omega)
    rw [ey] at hxy
    subst y
    exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos (by rwa [← mul_assoc,← hz] at he),rfl⟩
  · obtain ⟨z,hz⟩ := u
    have hx : a*(x*z) = a*b := by rw [mul_left_comm,← hz,he]
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos hx
    have hdx : x ∣ b := by rw [← eq]; exact dvd_mul_right _ _
    have ex := (hq.eq_one_or_self_of_dvd x hdx).resolve_left (by omega)
    have ey : y = a := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [← ex] at he ⊢; rwa [mul_comm a] at he)
    omega


lemma locate (X v : ℕ) (lo : 2 ≤ v) (hi : v ≤ X) (comp : ¬v.Prime)
    (sift : ∀ d ∈ Icc 2 v, d^5 ≤ X^2 → d ∣ v → d = v) :
    let B := ((Icc 2 X.sqrt) ×ˢ (Icc 2 X)).filter fun uv =>
      uv.1 ≤ uv.2 ∧ X^2 < uv.1^5 ∧ uv.2^5 < X^3 ∧ uv.1*uv.2 ≤ X
    ∃! uv ∈ B, uv.1*uv.2 = v := by
  intro B
  obtain ⟨a,b,ha,hb,ab,ca,cb,eq⟩ := factor X v lo hi comp sift
  have asq : a ≤ X.sqrt := Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_left a ab).trans (eq.trans_le hi))
  have bX : b ≤ X := (Nat.le_mul_of_pos_left _ ha.pos).trans (eq.trans_le hi)
  refine ⟨(a,b),⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.two_le,asq⟩,
    mem_Icc.mpr ⟨hb.two_le,bX⟩⟩,ab,ca,cb,eq.trans_le hi⟩,eq⟩,?_⟩
  rintro ⟨x,y⟩ ⟨h,hxy⟩
  obtain ⟨h',hle,_⟩ := mem_filter.mp h
  have hx := (mem_Icc.mp (mem_product.mp h').1).1
  obtain ⟨rfl,rfl⟩ := uniqueFactors a b x y ha hb ab hx hle (hxy.trans eq.symm)
  rfl

/-- Unconditionally, the surplus over the three bilinear sums
gives a lower bound for twice the actual OEIS count. -/
theorem surplus (n : ℕ) (hn : 3000 < n) :
    let X := 2*n
    let sift := fun v : ℕ => ∀ d ∈ Icc 2 v, d^5 ≤ X^2 → d ∣ v → d = v
    let R := (Icc 11 (X-5)).filter fun p => sift p ∧ sift (p-6) ∧ sift (X-p)
    let B := ((Icc 2 X.sqrt) ×ˢ (Icc 2 X)).filter fun uv =>
      uv.1 ≤ uv.2 ∧ X^2 < uv.1^5 ∧ uv.2^5 < X^3 ∧ uv.1*uv.2 ≤ X
    let U := B.filter fun uv => uv.1*uv.2 ∈ R
    let V := B.filter fun uv => uv.1*uv.2+6 ∈ R
    let W := B.filter fun uv => X-uv.1*uv.2 ∈ R
    R.card ≤ U.card + V.card + W.card + 2*a n := by
  intro X sift R B U V W
  let A := (Icc 5 n).filter (fun p => IsCounted n p)
  let F := fun uv : ℕ × ℕ => uv.1*uv.2
  let G := fun uv : ℕ × ℕ => uv.1*uv.2+6
  let J := fun uv : ℕ × ℕ => X-uv.1*uv.2
  let D := fun p : ℕ => X-p
  have hx : X = 2*n := rfl
  have incl : R ⊆ ((U.image F ∪ V.image G) ∪ W.image J) ∪ (A ∪ A.image D) := by
    intro p hp
    obtain ⟨hl,hu,hv,hw⟩ := mem_filter.mp hp
    obtain ⟨p1,p2⟩ := mem_Icc.mp hl
    by_cases h : p.Prime
    · by_cases d : (p-6).Prime
      · by_cases q : (X-p).Prime
        · apply mem_union_right
          rcases le_total p n with small|large
          · apply mem_union_left
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,small⟩,
              h,by omega,q,by omega,Or.inl d⟩
          · apply mem_union_right
            have rev : 2*n-(X-p) = p := by omega
            exact mem_image.mpr ⟨X-p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
              q,by omega,by rwa [rev],by omega,Or.inr (by rwa [rev])⟩,rev⟩
        · obtain ⟨uv,⟨hb,he⟩,_⟩ := locate X (X-p) (by omega) (by omega) q hw
          have eq : X-uv.1*uv.2 = p := by omega
          apply mem_union_left
          apply mem_union_right
          exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨hb,by rw [eq]; exact hp⟩,eq⟩
      · obtain ⟨uv,⟨hb,he⟩,_⟩ := locate X (p-6) (by omega) (by omega) d hv
        have eq : uv.1*uv.2+6 = p := by omega
        apply mem_union_left
        apply mem_union_left
        apply mem_union_right
        exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨hb,by rw [eq]; exact hp⟩,eq⟩
    · obtain ⟨uv,⟨hb,he⟩,_⟩ := locate X p (by omega) (by omega) h hu
      apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨hb,by rw [he]; exact hp⟩,he⟩
  have ca : A.card = a n := rfl
  rw [← ca,two_mul]
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le))
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))

theorem main : H1 → H2 → OMA.R_oeis_a319178_R1.H2 := by
  intro h1 h2 n hn
  have h := surplus n hn
  specialize h1 n hn
  specialize h2 n hn
  dsimp only at h1 h2 h
  omega

end OMA.R_oeis_a319178_R1_H2_R2
