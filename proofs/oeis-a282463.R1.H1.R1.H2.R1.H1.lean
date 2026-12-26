import OMAReductions.R_oeis_a282463_R1_H1_R1_H2_R1

-- A282463, distinct obstructing primes on odd quartic rows
-- Credit: @MonMothma1ABY

/-!
Each failure gives two distinct primes of odd valuation congruent to
3 modulo 4. Such a prime determines the odd parameter uniquely when
the parameter is smaller than the prime. Count these disjoint sets
inside the given pool.
-/

namespace OMA.QuarticObstructions

def Norm2 (m : ℕ) : Prop := ∃ a b : ℕ, m = a^2 + b^2

def Bad (m p : ℕ) : Prop :=
  p ∈ m.primeFactors ∧ p%4 = 3 ∧ ¬ Even (padicValNat p m)

lemma failure_iff_bad {m : ℕ} : ¬ Norm2 m ↔ ∃ p : ℕ, Bad m p := by
  unfold Norm2 Bad
  rw [Nat.eq_sq_add_sq_iff]
  push Not
  rfl

/-- A single exceptional prime is impossible in this residue class.
Multiplication by it would turn the remainder into a two-square norm
congruent to 3 modulo 4. -/
lemma two_obstructions {m : ℕ} (hm : m%4 = 1) (h : ¬ Norm2 m) :
    ∃ p q : ℕ, Bad m p ∧ Bad m q ∧ p < q ∧ p*q ∣ m := by
  obtain ⟨p,hp⟩ := failure_iff_bad.mp h
  have pp := Nat.prime_of_mem_primeFactors hp.1
  have mp : ¬ Norm2 (m*p) := by
    rintro ⟨a,b,e⟩
    have ep : m*p%4 = 3 := by rw [Nat.mul_mod,hm,hp.2.1]
    have sq4 (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : x%4 < 4 := by omega
      interval_cases x%4 <;> decide
    have := sq4 a
    have := sq4 b
    omega
  obtain ⟨q,hq,hq4,odd⟩ := failure_iff_bad.mp mp
  have qq := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨qq⟩
  rw [padicValNat.mul (by omega : m ≠ 0) pp.ne_zero] at odd
  have ne : q ≠ p := by
    rintro rfl
    rw [padicValNat.self] at odd
    have := hp.2.2
    simp only [even_iff_two_dvd] at odd this
    omega
    exact qq.one_lt
  have nd : ¬ q ∣ p := fun hd => ne ((Nat.prime_dvd_prime_iff_eq qq pp).mp hd)
  have qm := (qq.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_right nd
  rw [padicValNat.eq_zero_of_not_dvd nd,add_zero] at odd
  have qb : Bad m q := ⟨Nat.mem_primeFactors.mpr ⟨qq,qm,by omega⟩,hq4,odd⟩
  have div := (qq.coprime_iff_not_dvd.mpr nd).mul_dvd_of_dvd_of_dvd qm
    (Nat.dvd_of_mem_primeFactors hp.1)
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨q,p,qb,hp,lt,div⟩
  exact ⟨p,q,hp,qb,lt,by rwa [mul_comm]⟩

def Rough (m B : ℕ) : Prop := ∀ p : ℕ, Bad m p → B ≤ p

/-- A prime 3 mod 4 has at most one odd fourth root in (0,p). -/
theorem odd_root_unique {p u v : ℕ} (prime : p.Prime) (p4 : p%4 = 3)
    (up : u < p) (vp : v < p) (uo : u%2 = 1) (vo : v%2 = 1)
    (h : (u : ZMod p)^4 = (v : ZMod p)^4) : u = v := by
  have : Fact p.Prime := ⟨prime⟩
  have to_sq (x : ZMod p) : (x^4)^(p/4+1) = x^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,sq]
  have e := congrArg (fun a : ZMod p => a^(p/4+1)) h
  simp only [to_sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · have hg := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    rwa [Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt vp] at hg
  have dv : p ∣ u+v := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,eq,neg_add_cancel]
  obtain ⟨j,hj⟩ := dv
  have hj1 : 1 ≤ j := by
    by_contra! hl
    rw [show j = 0 by omega,mul_zero] at hj
    omega
  have hj2 : j < 2 := by
    by_contra! hl
    have := Nat.mul_le_mul_left p hl
    omega
  rw [show j = 1 by omega,mul_one] at hj
  omega

lemma cancel_ray {n c u d m p : ℕ} (e : n = c*u^4+d*m) (hd : p ∣ m) :
    (n : ZMod p) = c*(u : ZMod p)^4 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,hz,mul_zero,add_zero]

/-- An inert prime larger than the search interval can occur on only
one odd parameter, even when different powers of two have been stripped. -/
theorem unique_large_divisor {n c u v d e m a p : ℕ} (prime : p.Prime) (p4 : p%4 = 3)
    (nd : ¬ p ∣ c) (up : u < p) (vp : v < p) (uo : u%2 = 1) (vo : v%2 = 1)
    (eq : n = c*u^4+d*m) (eq' : n = c*v^4+e*a) (pm : p ∣ m) (pa : p ∣ a) : u = v := by
  have : Fact p.Prime := ⟨prime⟩
  have nc : (c : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff c p).mp nd
  apply odd_root_unique prime p4 up vp uo vo
  exact mul_left_cancel₀ nc ((cancel_ray eq pm).symm.trans (cancel_ray eq' pa))

/-- Counting consequence. If every surviving candidate fails, each
one needs at least two primes from the available pool, with no sharing. -/
theorem two_primes_per_failure {n c B : ℕ} (U P : Finset ℕ) (m d : ℕ → ℕ)
    (shape : ∀ u ∈ U, u < B ∧ u%2 = 1 ∧ n = c*u^4+d u*m u ∧ m u%4 = 1)
    (rough : ∀ u ∈ U, Rough (m u) B)
    (coef : ∀ p ∈ P, ¬ p ∣ c)
    (pool : ∀ u ∈ U, ∀ p, Bad (m u) p → p ∈ P)
    (fail : ∀ u ∈ U, ¬ Norm2 (m u)) :
    2*U.card ≤ P.card := by
  classical
  let F (u : ℕ) := P.filter (fun p => Bad (m u) p)
  have count : ∀ u ∈ U, 2 ≤ (F u).card := by
    intro u hu
    obtain ⟨p,q,hp,hq,pq,_⟩ := two_obstructions (shape u hu).2.2.2 (fail u hu)
    have h : ({p,q} : Finset ℕ) ⊆ F u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨pool u hu _ hp,hp⟩
      exact Finset.mem_filter.mpr ⟨pool u hu _ hq,hq⟩
    simpa [pq.ne] using Finset.card_le_card h
  have disj : (U : Set ℕ).PairwiseDisjoint F := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hP,bp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,bq⟩ := Finset.mem_filter.mp hq
    obtain ⟨uB,uo,eu,_⟩ := shape u hu
    obtain ⟨vB,vo,ev,_⟩ := shape v hv
    have big := rough u hu p bp
    exact ne (unique_large_divisor (Nat.prime_of_mem_primeFactors bp.1) bp.2.1 (coef p hP)
      (lt_of_lt_of_le uB big) (lt_of_lt_of_le vB big) uo vo eu ev
      (Nat.dvd_of_mem_primeFactors bp.1) (Nat.dvd_of_mem_primeFactors bq.1))
  calc
    2*U.card = ∑ _u ∈ U, 2 := by simp [mul_comm]
    _ ≤ ∑ u ∈ U, (F u).card := Finset.sum_le_sum count
    _ = (U.biUnion F).card := (Finset.card_biUnion disj).symm
    _ ≤ P.card := Finset.card_le_card (Finset.biUnion_subset.mpr
      (fun u _ => Finset.filter_subset _ P))

end OMA.QuarticObstructions

open OMA.QuarticObstructions in
theorem OMA.solution : OMA.R_oeis_a282463_R1_H1_R1_H2_R1.H1 := by
  intro n c B U P m d shape coef pool fail
  exact two_primes_per_failure U P m d shape
    (fun u hu p hp => (pool u hu p hp.1 hp.2.1 hp.2.2).1) coef
    (fun u hu p hp => (pool u hu p hp.1 hp.2.1 hp.2.2).2) fail
