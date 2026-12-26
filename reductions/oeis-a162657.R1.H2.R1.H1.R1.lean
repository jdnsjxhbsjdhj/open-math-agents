import OMAReductions.R_oeis_a162657_R1_H2_R1

-- Reduction oeis-a162657.R1.H2.R1.H1.R1 of step oeis-a162657.R1.H2.R1.H1
-- Credit: @yaosio

namespace OMA.R_oeis_a162657_R1_H2_R1_H1_R1

-- Only one of the two original sums has a cross divisor. Orient so this is p.
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b → 3 ≤ a+b →
    p ∣ (∑ r ∈ Finset.range (b+1), q^r) → (¬ q ∣ ∑ r ∈ Finset.range (a+1), p^r) →
    (b = 1 → q < p^(a+1)) → (b = 2 → q^2 < (p^(a+1))^3) →
    (∀ Z U : ℕ, 0 < Z → Z.Coprime (p*q) → U.Coprime (p*q) →
      ArithmeticFunction.sigma 1 Z = p*U →
      ¬ Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), q^r) →
    (∀ i j : ℕ, p^i < p^(a+1)*q^(b+1)+q^(b+1) → q^j < p^(a+1)*q^(b+1)+p^(a+1) →
      q^j ∣ (∑ r ∈ Finset.range (a+i+1), p^r) → p^i ∣ (∑ r ∈ Finset.range (b+j+1), q^r) →
      q^(j+1) ∣ (∑ r ∈ Finset.range (a+i+1), p^r) ∨ p^(i+1) ∣ (∑ r ∈ Finset.range (b+j+1), q^r)) →
    ∃ i j Z L : ℕ, 0 < Z ∧ Z.Coprime (p*q) ∧ L.Coprime (p*q) ∧
      ArithmeticFunction.sigma 1 Z * (∑ r ∈ Finset.range (a+i+1), p^r) *
        (∑ r ∈ Finset.range (b+j+1), q^r) = Z*p^i*q^j*L

-- Both original sums have cross divisors. Even the two valuations must
-- themselves be lengths whose geometric sums have cross divisors.
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b → 3 ≤ a+b →
    (∃ t u K L : ℕ, 2 ≤ t ∧ 2 ≤ u ∧
      p^t*K = (∑ r ∈ Finset.range (b+1), q^r) ∧ ¬ p ∣ K ∧
      q^u*L = (∑ r ∈ Finset.range (a+1), p^r) ∧ ¬ q ∣ L ∧
      q ∣ (∑ r ∈ Finset.range t, p^r) ∧ p ∣ (∑ r ∈ Finset.range u, q^r)) →
    (∀ Z U : ℕ, 0 < Z → Z.Coprime (p*q) → U.Coprime (p*q) →
      ArithmeticFunction.sigma 1 Z = p*U →
      ¬ Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), q^r) →
    (∀ i j : ℕ, p^i < p^(a+1)*q^(b+1)+q^(b+1) → q^j < p^(a+1)*q^(b+1)+p^(a+1) →
      q^j ∣ (∑ r ∈ Finset.range (a+i+1), p^r) → p^i ∣ (∑ r ∈ Finset.range (b+j+1), q^r) →
      q^(j+1) ∣ (∑ r ∈ Finset.range (a+i+1), p^r) ∨ p^(i+1) ∣ (∑ r ∈ Finset.range (b+j+1), q^r)) →
    ∃ i j Z L : ℕ, 0 < Z ∧ Z.Coprime (p*q) ∧ L.Coprime (p*q) ∧
      ArithmeticFunction.sigma 1 Z * (∑ r ∈ Finset.range (a+i+1), p^r) *
        (∑ r ∈ Finset.range (b+j+1), q^r) = Z*p^i*q^j*L

-- If x is the p-part of q²+q+1, and q divides C*x-1, put
-- C*x = H*q+1 and (q²+q+1)/x = C+S*q. Then x*S+H=q+1.
-- The second division, H²-H+1 = x*D, gives D+H*S=C.
-- When C divides x this implies C divides D²+D*S+S² as well.

lemma smallPower {q C x H : ℕ} (ch : C*x = H*q+1) (hx : x ≤ C)
    (he : x ≤ H^2) : q^2 < C^3 := by
  have hsq := Nat.pow_lt_pow_left (show H*q < C*x by omega) (by decide : 2 ≠ 0)
  have hl : x^2 ≤ H^2*C := by
    rw [sq x]
    exact Nat.mul_le_mul he hx
  apply Nat.lt_of_mul_lt_mul_left (a := H^2)
  calc
    H^2*q^2 = (H*q)^2 := by ring
    _ < (C*x)^2 := hsq
    _ = C^2*x^2 := by ring
    _ ≤ C^2*(H^2*C) := Nat.mul_le_mul_left _ hl
    _ = H^2*C^3 := by ring

-- In the second case D=1 forces x ≤ C. For D ≥ 2 it is enough
-- to bound H² by C D². First handle S=1 separately.
lemma heightBound {C H S D : ℕ} (hc : H*S+D = C)
    (hs : 0 < S) (hd : 2 ≤ D) (ub : C ≤ D^2 + D*S + S^2) :
    H^2 ≤ C*D^2 := by
  rcases (show S = 1 ∨ 2 ≤ S by omega) with e | e
  · subst S
    simp only [mul_one, one_pow] at hc ub
    have hh : H ≤ D^2+1 := by omega
    have hh' : H ≤ D*D^2 := by
      nlinarith only [hh, Nat.mul_le_mul_right (D^2) hd, Nat.mul_le_mul hd hd]
    rw [← hc]
    nlinarith only [hh', Nat.mul_le_mul_left H hh]
  · have d2 : 2*D ≤ D*S := by simpa [mul_comm] using Nat.mul_le_mul_left D e
    have s2 : 2*S ≤ D*S := Nat.mul_le_mul_right S hd
    have b : C ≤ (D*S)^2 := by
      linarith only [ub, Nat.mul_le_mul d2 d2, Nat.mul_le_mul d2 s2,
        Nat.mul_le_mul s2 s2, Nat.zero_le ((D*S)^2)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S^2 by positivity)
    calc
      H^2*S^2 = (H*S)^2 := by ring
      _ ≤ C^2 := Nat.pow_le_pow_left (by omega) 2
      _ = C*C := sq _
      _ ≤ C*(D*S)^2 := Nat.mul_le_mul_left C b
      _ = C*D^2*S^2 := by ring

lemma largePower {q C x H S D : ℕ} (ch : C*x = H*q+1)
    (hc : H*S+D = C) (hd : H^2+1 = H+x*D)
    (hh : 0 < H) (hs : 0 < S) (dpos : 0 < D)
    (hcx : C ∣ x) : q^2 < C^3 := by
  have hdiv : C ∣ D^2+D*S+S^2 := by
    have e : D^2+D*S+S^2+C*(H*S) = x*(D*S^2)+C*(D+S) := by
      rw [← hc]
      linarith only [congrArg (fun n : ℕ => n*S^2) hd]
    apply (Nat.dvd_add_left (dvd_mul_right C (H*S))).mp
    rw [e]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hcx _) (dvd_mul_right _ _)
  have bound : C ≤ D^2+D*S+S^2 := Nat.le_of_dvd (by positivity) hdiv
  have hd' : x*D ≤ H^2 := by omega
  rcases (show D = 1 ∨ 2 ≤ D by omega) with e | e
  · subst D
    simp only [one_pow, one_mul, mul_one] at bound hd hd'
    have hu : H ≤ S+1 := by
      apply Nat.le_of_mul_le_mul_right _ hs
      linarith only [hc,bound]
    exact smallPower ch (by linarith only [hd,hc,Nat.mul_le_mul_left H hu]) hd'
  have hq : q*D < C*H := by
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    calc
      H*(q*D) = H*q*D := by ring
      _ < C*x*D := Nat.mul_lt_mul_of_pos_right (by omega) dpos
      _ = C*(x*D) := by ring
      _ ≤ C*H^2 := Nat.mul_le_mul_left _ hd'
      _ = H*(C*H) := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := D^2)
  calc
    D^2*q^2 = (q*D)^2 := by ring
    _ < (C*H)^2 := Nat.pow_lt_pow_left hq (by decide)
    _ = C^2*H^2 := by ring
    _ ≤ C^2*(C*D^2) := Nat.mul_le_mul_left _ (heightBound hc hs e bound)
    _ = D^2*C^3 := by ring

lemma secondQuotient {q C x H K B : ℕ} (ch : C*x = H*q+1)
    (hk : x*K = q*B+1) (hlt : C < q) (hne : K ≠ C) :
    ∃ S : ℕ, 0 < S ∧ x*S+H = B := by
  have he : K + q*(H*K) = C + q*(C*B) := by
    calc
      _ = (H*q+1)*K := by ring
      _ = C*(x*K) := by rw [← ch, mul_assoc]
      _ = _ := by rw [hk]; ring
  have hm : K % q = C := by
    have h := congrArg (fun n : ℕ => n % q) he
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] using h
  have hk' : C + q*(K/q) = K := by rw [← hm]; exact Nat.mod_add_div K q
  refine ⟨K/q, ?_, ?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, add_zero] at hk'
    exact hne hk'.symm
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    calc
      q*(x*(K/q)+H) = q*H+x*(q*(K/q)) := by ring
      _ = q*B := by
        rw [← hk'] at hk
        linarith only [hk, ch]

lemma quadraticBound {q C x H K : ℕ} (ch : C*x = H*q+1)
    (hk : x*K = q^2+q+1) (hh : 0 < H) (hne : K ≠ C)
    (cgt : 1 < C) (hcmp : x ≤ C ∨ C ∣ x) : q^2 < C^3 := by
  by_cases hlt : C < q
  swap
  · have cpos : 0 < C := Nat.pos_of_mul_pos_right (by rw [ch]; omega : 0 < C*x)
    have hl : q^2 ≤ C^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [hl, Nat.mul_lt_mul_of_pos_left cgt (pow_pos cpos 2)]
  obtain ⟨S,hs,hS⟩ := secondQuotient ch
    (B := q+1) (by rw [hk]; ring) hlt hne
  have iden : H^2+1+x*(H*S) = H+x*C := by
    linarith only [congrArg (fun n : ℕ => H*n) hS, ch]
  have hle : H*S < C := by
    by_contra! h
    nlinarith only [iden, Nat.mul_le_mul_left x h, Nat.mul_le_mul_left H hh]
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le hle.le
  have dpos : 0 < D := by omega
  have hd : H^2+1 = H+x*D := by
    rw [hD] at iden
    linarith only [iden]
  rcases hcmp with hx | hx
  · exact smallPower ch hx (by have := Nat.le_mul_of_pos_right x dpos; omega)
  · exact largePower ch hD.symm hd hh hs dpos hx

-- Bound the complete search with just the two prescribed primes.
-- If A*x = k*y+1 and B*y = h*x+1, then (A*B-h*k)*x = B+k.
lemma sizeBound {A B x y h k : ℕ} (hh : 0 < h)
    (e : A*x = k*y+1) (f : B*y = h*x+1) :
    x < A*B+B := by
  have eq : A*B*x = h*k*x+(B+k) := by
    calc
      _ = B*(A*x) := by ring
      _ = k*(B*y)+B := by rw [e]; ring
      _ = _ := by rw [f]; ring
  have hb : 0 < B := Nat.pos_of_mul_pos_right (by rw [f]; omega : 0 < B*y)
  have hl : h*k < A*B := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    omega
  have hu : x ≤ B+k := by
    have hz := Nat.mul_le_mul_right x (show h*k+1 ≤ A*B from hl)
    rw [add_mul, one_mul, eq] at hz
    omega
  have := Nat.le_mul_of_pos_left k hh
  omega

lemma weightedEquation {p a i y L : ℕ} (hp : p.Prime)
    (e : y*L = ∑ r ∈ Finset.range (a+i+1), p^r) :
    ∃ k : ℕ, 0 < k ∧ p^(a+1)*p^i = k*y+1 := by
  have h := geom_sum_mul_of_one_le hp.one_lt.le (a+i+1)
  rw [← e] at h
  have hn := one_lt_pow₀ hp.one_lt (show a+i+1 ≠ 0 by omega)
  have he : p^(a+1)*p^i = L*(p-1)*y+1 := by
    rw [← pow_add, show a+1+i = a+i+1 by omega]
    linarith only [show p^(a+i+1) = y*L*(p-1)+1 by omega]
  refine ⟨L*(p-1), ?_, he⟩
  by_contra! hh
  rw [show L*(p-1) = 0 by omega, zero_mul, zero_add, ← pow_add,
    show a+1+i = a+i+1 by omega] at he
  omega

lemma boundedShifts {p q a b i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e : q^j ∣ ∑ r ∈ Finset.range (a+i+1), p^r)
    (f : p^i ∣ ∑ r ∈ Finset.range (b+j+1), q^r) :
    p^i < p^(a+1)*q^(b+1)+q^(b+1) ∧ q^j < p^(a+1)*q^(b+1)+p^(a+1) := by
  obtain ⟨L,hL⟩ := e
  obtain ⟨K,hK⟩ := f
  obtain ⟨k,hk,ep⟩ := weightedEquation hp hL.symm
  obtain ⟨h,hh,eq⟩ := weightedEquation hq hK.symm
  refine ⟨sizeBound hh ep eq, ?_⟩
  rw [mul_comm (p^(a+1)) (q^(b+1))]
  exact sizeBound hk eq ep

-- Write S(p,n) for the sum of the first n powers starting at 1.
-- t is the exact exponent of p in S(q,b+1). A failed one-sided
-- adjustment forces both a congruence and two size restrictions.
lemma obstruction {p q a b t K : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hk : p^t*K = ∑ i ∈ Finset.range (b+1), q^i) (hn : ¬ p ∣ K)
    (hret : q ∣ ∑ i ∈ Finset.range (a+t+1), p^i) :
    (b = 1 → q < p^(a+1)) ∧ (b = 2 → q^2 < (p^(a+1))^3) := by
  obtain ⟨w,hw⟩ := hret
  obtain ⟨H,hh,ch⟩ := weightedEquation (a := a) (i := t) hp hw.symm
  have hn' : K ≠ p^(a+1) := by
    intro e
    exact hn (by rw [e, pow_succ]; exact dvd_mul_left _ _)
  constructor
  · rintro rfl
    rw [geom_sum_two] at hk
    rcases lt_trichotomy q (p^(a+1)) with lt | eq | gt
    · exact lt
    · have heq : p ∣ q := by rw [eq, pow_succ]; exact dvd_mul_left _ _
      exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp heq))
    · obtain ⟨S,hs,hS⟩ := secondQuotient ch (B := 1) (K := K)
        (by simpa only [mul_one] using hk) gt hn'
      have : 0 < p^t*S := Nat.mul_pos (pow_pos hp.pos t) hs
      omega
  · rintro rfl
    refine quadraticBound (K := K) ch ?_ hh hn' (one_lt_pow₀ hp.one_lt (by omega)) ?_
    · rw [hk, Finset.sum_range_succ, geom_sum_two]; ring
    · rcases le_total t (a+1) with h | h
      · exact Or.inl (Nat.pow_le_pow_right hp.pos h)
      · exact Or.inr (Nat.pow_dvd_pow p h)

open OMA.R_oeis_a162657_R1 (not_dvd_S sigma_eq den_of)

lemma extractPart {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ t K : ℕ, p^t*K = (∑ i ∈ Finset.range (b+1), q^i) ∧ ¬ p ∣ K ∧ ¬ q ∣ K := by
  let N := ∑ i ∈ Finset.range (b+1), q^i
  have hqN : ¬ q ∣ N := not_dvd_S q b hq
  have hn : N ≠ 0 := fun h => hqN (h.symm ▸ dvd_zero q)
  refine ⟨N.factorization p, N / p^(N.factorization p), Nat.ordProj_mul_ordCompl_eq_self N p,
    Nat.not_dvd_ordCompl hp hn, fun h => hqN (dvd_trans h (Nat.ordCompl_dvd N p))⟩

lemma period {p q a t : ℕ} (h : q ∣ ∑ i ∈ Finset.range (a+1), p^i)
    (h' : q ∣ ∑ i ∈ Finset.range (a+t+1), p^i) :
    q ∣ ∑ i ∈ Finset.range t, p^i := by
  rw [show a+t+1 = t+(a+1) by omega, Finset.sum_range_add] at h'
  simp only [pow_add, ← Finset.mul_sum] at h'
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).mp h'

lemma withAux {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (aux : ∃ i j Z L : ℕ, 0 < Z ∧ Z.Coprime (p*q) ∧ L.Coprime (p*q) ∧
      ArithmeticFunction.sigma 1 Z * (∑ r ∈ Finset.range (a+i+1), p^r) *
        (∑ r ∈ Finset.range (b+j+1), q^r) = Z*p^i*q^j*L) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  obtain ⟨i,j,Z,L,hZ,hc,hl,he⟩ := aux
  have hm := Nat.mul_pos hZ (Nat.mul_pos (pow_pos hp.pos (a+i)) (pow_pos hq.pos (b+j)))
  have hpq : Nat.Coprime (p^(a+i)) (q^(b+j)) :=
    (((Nat.coprime_primes hp hq).mpr hne).pow_left _).pow_right _
  rw [Nat.coprime_mul_iff_right] at hc hl
  have hZ' : Nat.Coprime Z (p^(a+i)*q^(b+j)) :=
    Nat.Coprime.mul_right (hc.1.pow_right _) (hc.2.pow_right _)
  refine ⟨Z*(p^(a+i)*q^(b+j)), hm, ?_⟩
  rw [← sigma_eq]
  apply den_of _ _ L hm (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  · rw [sigma_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hZ',
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpq,
      ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hq, ← mul_assoc (ArithmeticFunction.sigma 1 Z), he,
      pow_add, pow_add]
    ring
  · exact Nat.Coprime.mul_right (hl.1.pow_right _) (hl.2.pow_right _)

lemma pure {p q a b i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (e : q^j ∣ ∑ r ∈ Finset.range (a+i+1), p^r)
    (f : p^i ∣ ∑ r ∈ Finset.range (b+j+1), q^r)
    (en : ¬ q^(j+1) ∣ ∑ r ∈ Finset.range (a+i+1), p^r)
    (fn : ¬ p^(i+1) ∣ ∑ r ∈ Finset.range (b+j+1), q^r) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  obtain ⟨L,hL⟩ := e
  obtain ⟨K,hK⟩ := f
  have hpl : ¬ p ∣ L := fun h => not_dvd_S p (a+i) hp (by rw [hL]; exact dvd_mul_of_dvd_right h _)
  have hqk : ¬ q ∣ K := fun h => not_dvd_S q (b+j) hq (by rw [hK]; exact dvd_mul_of_dvd_right h _)
  have hql : ¬ q ∣ L := by
    rintro ⟨w,hw⟩
    apply en
    exact ⟨w, by rw [hL, hw, pow_succ, mul_assoc]⟩
  have hpk : ¬ p ∣ K := by
    rintro ⟨w,hw⟩
    apply fn
    exact ⟨w, by rw [hK, hw, pow_succ, mul_assoc]⟩
  apply withAux hp hq hne
  refine ⟨i,j,1,L*K,by decide,by simp,?_,?_⟩
  · apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right
    · exact (hp.coprime_iff_not_dvd.mpr hpl).symm
    · exact (hq.coprime_iff_not_dvd.mpr hql).symm
    · exact (hp.coprime_iff_not_dvd.mpr hpk).symm
    · exact (hq.coprime_iff_not_dvd.mpr hqk).symm
  · rw [ArithmeticFunction.sigma_one, hL, hK]
    ring

-- A single extra factor paying for one more p suffices whenever
-- the adjusted geometric sum has picked up a factor of q.
lemma extraShift {p q a b t K Z U : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hK : p^t*K = ∑ i ∈ Finset.range (b+1), q^i) (nK : ¬ p ∣ K) (nKq : ¬ q ∣ K)
    (ht : q ∣ ∑ i ∈ Finset.range (a+t+1), p^i)
    (hz : 0 < Z) (zc : Z.Coprime (p*q)) (uc : U.Coprime (p*q))
    (weight : ArithmeticFunction.sigma 1 Z = p*U)
    (fund : Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), q^r) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  have paid : Z ∣ U*K := by
    have zc' := (Nat.coprime_mul_iff_right.mp zc).1
    apply (zc'.pow_right (t+1)).dvd_of_dvd_mul_left
    rw [weight, ← hK] at fund
    rw [show p^(t+1)*(U*K) = p*U*(p^t*K) by rw [pow_succ]; ring]
    exact fund
  obtain ⟨R,hR⟩ := paid
  have kc : K.Coprime (p*q) :=
    Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr nK).symm
      (hq.coprime_iff_not_dvd.mpr nKq).symm
  have rc : R.Coprime (p*q) :=
    Nat.Coprime.coprime_dvd_left (show R ∣ U*K by rw [hR]; exact dvd_mul_left _ _)
      (Nat.Coprime.mul_left uc kc)
  let T := ∑ i ∈ Finset.range (a+(t+1)+1), p^i
  have qt : ¬ q ∣ T := by
    intro h
    unfold T at h
    rw [show a+(t+1)+1 = a+t+1+1 by omega, geom_sum_succ] at h
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right ht p)).mp h)
  have tc : T.Coprime (p*q) :=
    Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr (not_dvd_S p _ hp)).symm
      (hq.coprime_iff_not_dvd.mpr qt).symm
  apply withAux hp hq hne
  refine ⟨t+1,0,Z,T*R,hz,zc,tc.mul_left rc,?_⟩
  rw [Nat.add_zero, pow_zero, ← hK, weight]
  change p*U*T*(p^t*K) = _
  calc
    _ = p^(t+1)*T*(U*K) := by rw [pow_succ]; ring
    _ = _ := by rw [hR]; ring

lemma periodFactor {p q d n : ℕ} (hd : 0 < d)
    (atD : p ∣ ∑ r ∈ Finset.range d, q^r)
    (before : ∀ r : Fin d, p ∣ (∑ i ∈ Finset.range r.val, q^i) → r.val = 0)
    (atN : p ∣ ∑ r ∈ Finset.range n, q^r) :
    (∑ r ∈ Finset.range d, q^r) ∣ (∑ r ∈ Finset.range n, q^r) := by
  have mult : ∀ k : ℕ, (∑ r ∈ Finset.range d, q^r) ∣
      (∑ r ∈ Finset.range (d*k), q^r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add]
      simp only [pow_add, ← Finset.mul_sum]
      exact Nat.dvd_add ih (dvd_mul_left _ _)
  have r0 : n%d = 0 := by
    apply before ⟨n%d,Nat.mod_lt n hd⟩
    change p ∣ ∑ i ∈ Finset.range (n%d), q^i
    rw [← Nat.mod_add_div n d, Finset.sum_range_add] at atN
    simp only [pow_add, ← Finset.mul_sum] at atN
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (atD.trans (mult (n/d))) _)).mp atN
  have e := Nat.mod_add_div n d
  rw [r0,zero_add] at e
  exact e ▸ mult (n/d)

lemma appendPrimePower (r e m s n t : ℕ) (hr : r.Prime)
    (hc : (r^e).Coprime m) (hm : ArithmeticFunction.sigma 1 m = s)
    (hn : n = r^e*m) (ht : t = ((r^(e+1)-1)/(r-1))*s) :
    ArithmeticFunction.sigma 1 n = t := by
  rw [hn, ht, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hm,
    ArithmeticFunction.sigma_one_apply_prime_pow hr, Nat.geomSum_eq hr.two_le]

set_option maxHeartbeats 1200000 in
lemma auxiliary97 {b : ℕ} (h : 97 ∣ ∑ i ∈ Finset.range (b+1), 113^i) :
    ∃ Z U : ℕ, 0 < Z ∧ Z.Coprime (97*113) ∧ U.Coprime (97*113) ∧
      ArithmeticFunction.sigma 1 Z = 97*U ∧
      Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), 113^r := by
  have hd := periodFactor (p := 97) (q := 113) (d := 12) (by decide)
    (by rw [Nat.geomSum_eq (by decide : 2 ≤ 113)]; decide)
    (by
      simp only [Nat.geomSum_eq (by decide : 2 ≤ 113)]
      decide) h
  have h0 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.sigma_one 1
  have h1 := appendPrimePower 3 1 1 1
    3 4 (by norm_num) (by decide) h0 rfl rfl
  have h2 := appendPrimePower 5 1 3 4
    15 24 (by norm_num) (by decide) h1 rfl rfl
  have h3 := appendPrimePower 7 1 15 24
    105 192 (by norm_num) (by decide) h2 rfl rfl
  have h4 := appendPrimePower 11 1 105 192
    1155 2304 (by norm_num) (by decide) h3 rfl rfl
  have h5 := appendPrimePower 13 1 1155 2304
    15015 32256 (by norm_num) (by decide) h4 rfl rfl
  have h6 := appendPrimePower 17 1 15015 32256
    255255 580608 (by norm_num) (by decide) h5 rfl rfl
  have h7 := appendPrimePower 19 1 255255 580608
    4849845 11612160 (by norm_num) (by decide) h6 rfl rfl
  have h8 := appendPrimePower 23 1 4849845 11612160
    111546435 278691840 (by norm_num) (by decide) h7 rfl rfl
  have h9 := appendPrimePower 31 1 111546435 278691840
    3457939485 8918138880 (by norm_num) (by decide) h8 rfl rfl
  have h10 := appendPrimePower 37 1 3457939485 8918138880
    127943760945 338889277440 (by norm_num) (by decide) h9 rfl rfl
  have h11 := appendPrimePower 43 1 127943760945 338889277440
    5501581720635 14911128207360 (by norm_num) (by decide) h10 rfl rfl
  have h12 := appendPrimePower 53 1 5501581720635 14911128207360
    291583831193655 805200923197440 (by norm_num) (by decide) h11 rfl rfl
  have h13 := appendPrimePower 71 1 291583831193655 805200923197440
    20702452014749505 57974466470215680 (by norm_num) (by decide) h12 rfl rfl
  have h14 := appendPrimePower 211 1 20702452014749505 57974466470215680
    4368217375112145555 12290586891685724160 (by norm_num) (by decide) h13 rfl rfl
  have h15 := appendPrimePower 257 1 4368217375112145555 12290586891685724160
    1122631865403821407635 3170971418054916833280 (by norm_num) (by decide) h14 rfl rfl
  have h16 := appendPrimePower 367 1 1122631865403821407635 3170971418054916833280
    412005894603202456602045 1166917481844209394647040 (by norm_num) (by decide) h15 rfl rfl
  have h17 := appendPrimePower 673 1 412005894603202456602045 1166917481844209394647040
    277279967067955253293176285 786502382762997131992104960 (by norm_num) (by decide) h16 rfl rfl
  have h18 := appendPrimePower 733 1 277279967067955253293176285 786502382762997131992104960
    203246215860811200663898216905 577292748948039894882205040640 (by norm_num) (by decide) h17 rfl rfl
  have h19 := appendPrimePower 991 1 203246215860811200663898216905 577292748948039894882205040640
    201416999918063899857923132952855 572674406956455575723147400314880 (by norm_num) (by decide) h18 rfl rfl
  have h20 := appendPrimePower 1277 1 201416999918063899857923132952855 572674406956455575723147400314880
    257209508895367600118567840780795835 731877892090350225774182377602416640 (by norm_num) (by decide) h19 rfl rfl
  have h21 := appendPrimePower 2293 1 257209508895367600118567840780795835 731877892090350225774182377602416640
    589781403897077907071876058910364849655 1678927884455263417925974374219943772160 (by norm_num) (by decide) h20 rfl rfl
  have h22 := appendPrimePower 4219 1 589781403897077907071876058910364849655 1678927884455263417925974374219943772160
    2488287743041771689936245092542829300694445 7085075672401211623647611859208162718515200 (by norm_num) (by decide) h21 rfl rfl
  have h23 := appendPrimePower 2 47 2488287743041771689936245092542829300694445 7085075672401211623647611859208162718515200
    350195367261046733870688665518471424435591294611315752960 1994271509882359356107415626931226586003737552361619456000 (by norm_num) (by decide) h22 rfl rfl
  refine ⟨350195367261046733870688665518471424435591294611315752960, 20559500101879993361932119865270377175296263426408448000, by decide, by decide, by decide, ?_, ?_⟩
  · exact h23
  · rw [h23]
    apply dvd_trans _ (mul_dvd_mul_left 1994271509882359356107415626931226586003737552361619456000 hd)
    rw [Nat.geomSum_eq (by decide : 2 ≤ 113)]
    decide

set_option maxHeartbeats 1200000 in
lemma auxiliary113 {b : ℕ} (h : 113 ∣ ∑ i ∈ Finset.range (b+1), 97^i) :
    ∃ Z U : ℕ, 0 < Z ∧ Z.Coprime (113*97) ∧ U.Coprime (113*97) ∧
      ArithmeticFunction.sigma 1 Z = 113*U ∧
      Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), 97^r := by
  have hd := periodFactor (p := 113) (q := 97) (d := 14) (by decide)
    (by rw [Nat.geomSum_eq (by decide : 2 ≤ 97)]; decide)
    (by
      simp only [Nat.geomSum_eq (by decide : 2 ≤ 97)]
      decide) h
  have h0 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.sigma_one 1
  have h1 := appendPrimePower 3 3 1 1
    27 40 (by norm_num) (by decide) h0 rfl rfl
  have h2 := appendPrimePower 5 1 27 40
    135 240 (by norm_num) (by decide) h1 rfl rfl
  have h3 := appendPrimePower 7 3 135 240
    46305 96000 (by norm_num) (by decide) h2 rfl rfl
  have h4 := appendPrimePower 11 1 46305 96000
    509355 1152000 (by norm_num) (by decide) h3 rfl rfl
  have h5 := appendPrimePower 29 1 509355 1152000
    14771295 34560000 (by norm_num) (by decide) h4 rfl rfl
  have h6 := appendPrimePower 43 1 14771295 34560000
    635165685 1520640000 (by norm_num) (by decide) h5 rfl rfl
  have h7 := appendPrimePower 71 1 635165685 1520640000
    45096763635 109486080000 (by norm_num) (by decide) h6 rfl rfl
  have h8 := appendPrimePower 127 1 45096763635 109486080000
    5727288981645 14014218240000 (by norm_num) (by decide) h7 rfl rfl
  have h9 := appendPrimePower 967 1 5727288981645 14014218240000
    5538288445250715 13565763256320000 (by norm_num) (by decide) h8 rfl rfl
  have h10 := appendPrimePower 2 27 5538288445250715 13565763256320000
    743336492130203357675520 3641531832132540825600000 (by norm_num) (by decide) h9 rfl rfl
  refine ⟨743336492130203357675520, 32225945417102131200000, by decide, by decide, by decide, ?_, ?_⟩
  · exact h10
  · rw [h10]
    apply dvd_trans _ (mul_dvd_mul_left 3641531832132540825600000 hd)
    rw [Nat.geomSum_eq (by decide : 2 ≤ 97)]
    decide

lemma activeWithAux {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (aux : ∃ Z U : ℕ, 0 < Z ∧ Z.Coprime (p*q) ∧ U.Coprime (p*q) ∧
      ArithmeticFunction.sigma 1 Z = p*U ∧
      Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), q^r) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  obtain ⟨t,K,hK,nK,nKq⟩ := extractPart (b := b) hp hq
  by_cases ht : q ∣ ∑ i ∈ Finset.range (a+t+1), p^i
  · obtain ⟨Z,U,hz,zc,uc,weight,fund⟩ := aux
    exact extraShift hp hq hne hK nK nKq ht hz zc uc weight fund
  · refine pure (i := t) (j := 0) hp hq hne (by simp) ⟨K,hK.symm⟩ (by simpa only [Nat.zero_add, pow_one] using ht) ?_
    rintro ⟨w,hw⟩
    apply nK
    refine ⟨w, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t) ?_⟩
    rw [Nat.add_zero, pow_succ, mul_assoc] at hw
    exact hK.trans hw

theorem pair97113 (a b : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den =
      97^a*113^b := by
  have hp : Nat.Prime 97 := by decide
  have hq : Nat.Prime 113 := by decide
  by_cases h : 97 ∣ ∑ i ∈ Finset.range (b+1), 113^i
  · exact activeWithAux hp hq (by decide) (auxiliary97 h)
  by_cases h' : 113 ∣ ∑ i ∈ Finset.range (a+1), 97^i
  · rw [mul_comm (97^a)]
    exact activeWithAux hq hp (by decide) (auxiliary113 h')
  · exact pure (i := 0) (j := 0) hp hq (by decide) (by simp) (by simp)
      (by simpa only [Nat.add_zero, Nat.zero_add, pow_one] using h')
      (by simpa only [Nat.add_zero, Nat.zero_add, pow_one] using h)

lemma oriented (h1 : H1) (h2 : H2) (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a+b)
    (h0 : p ∣ (∑ r ∈ Finset.range (b+1), q^r) ∨ ¬ q ∣ ∑ r ∈ Finset.range (a+1), p^r) :
    ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p^a*q^b := by
  by_contra bad
  have hfinite : ∀ i j : ℕ, p^i < p^(a+1)*q^(b+1)+q^(b+1) →
      q^j < p^(a+1)*q^(b+1)+p^(a+1) → q^j ∣ (∑ r ∈ Finset.range (a+i+1), p^r) →
      p^i ∣ (∑ r ∈ Finset.range (b+j+1), q^r) →
      q^(j+1) ∣ (∑ r ∈ Finset.range (a+i+1), p^r) ∨
      p^(i+1) ∣ (∑ r ∈ Finset.range (b+j+1), q^r) := by
      intro i j _ _ e f
      by_cases h : q^(j+1) ∣ ∑ r ∈ Finset.range (a+i+1), p^r
      · exact Or.inl h
      right
      by_contra hn
      exact bad (pure hp hq hne e f h hn)
  have blocked : ∀ i j : ℕ, q^j ∣ (∑ r ∈ Finset.range (a+i+1), p^r) →
      p^i ∣ (∑ r ∈ Finset.range (b+j+1), q^r) →
      q^(j+1) ∣ (∑ r ∈ Finset.range (a+i+1), p^r) ∨
      p^(i+1) ∣ (∑ r ∈ Finset.range (b+j+1), q^r) := by
    intro i j e f
    obtain ⟨hi,hj⟩ := boundedShifts hp hq e f
    exact hfinite i j hi hj e f
  have hp0 : p ∣ ∑ r ∈ Finset.range (b+1), q^r := by
    rcases h0 with h | h
    · exact h
    have hz := blocked 0 0 (by simp) (by simp)
    simp only [Nat.add_zero, Nat.zero_add, pow_one] at hz
    exact hz.resolve_left h
  obtain ⟨t,K,hK,nK,nKq⟩ := extractPart (b := b) hp hq
  have ht : q ∣ ∑ r ∈ Finset.range (a+t+1), p^r := by
    have hz := blocked t 0 (by simp) ⟨K,hK.symm⟩
    simp only [Nat.add_zero, Nat.zero_add, pow_one] at hz
    apply hz.resolve_right
    rintro ⟨z,hz⟩
    apply nK
    refine ⟨z, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t) ?_⟩
    rw [hK, hz, pow_succ, mul_assoc]
  have noExtra : ∀ Z U : ℕ, 0 < Z → Z.Coprime (p*q) → U.Coprime (p*q) →
      ArithmeticFunction.sigma 1 Z = p*U →
      ¬ Z ∣ ArithmeticFunction.sigma 1 Z * ∑ r ∈ Finset.range (b+1), q^r := by
    intro Z U hz zc uc weight fund
    exact bad (extraShift hp hq hne hK nK nKq ht hz zc uc weight fund)
  apply bad
  apply withAux hp hq hne
  by_cases hq0 : q ∣ ∑ r ∈ Finset.range (a+1), p^r
  · obtain ⟨u,L,hL,nL,_⟩ := extractPart (b := a) hq hp
    have hu : p ∣ ∑ r ∈ Finset.range (b+u+1), q^r := by
      have hz := blocked 0 u ⟨L,hL.symm⟩ (by simp)
      simp only [Nat.add_zero, Nat.zero_add, pow_one] at hz
      apply hz.resolve_left
      rintro ⟨z,hz⟩
      apply nL
      refine ⟨z, Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos u) ?_⟩
      rw [hL, hz, pow_succ, mul_assoc]
    have dt := period hq0 ht
    have du := period hp0 hu
    refine h2 p q a b hp hq hne ha hb hab ⟨t,u,K,L,?_,?_,hK,nK,hL,nL,dt,du⟩ noExtra hfinite
    · by_contra! h
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · simp only [pow_zero, one_mul] at hK
        exact nK (hK.symm ▸ hp0)
      · rw [geom_sum_one] at dt
        exact hq.not_dvd_one dt
    · by_contra! h
      rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
      · simp only [pow_zero, one_mul] at hL
        exact nL (hL.symm ▸ hq0)
      · rw [geom_sum_one] at du
        exact hp.not_dvd_one du
  · obtain ⟨lin,quad⟩ := obstruction hp hq hne hK nK ht
    exact h1 p q a b hp hq hne ha hb hab hp0 hq0 lin quad noExtra hfinite

theorem main : H1 → H2 → OMA.R_oeis_a162657_R1_H2_R1.H1 := by
  intro h1 h2 p q a b hp hq hne ha hb hab
  by_cases h : q ∣ ∑ r ∈ Finset.range (a+1), p^r
  · rw [mul_comm (p^a)]
    exact oriented h1 h2 q p b a hq hp hne.symm hb ha (by omega) (Or.inl h)
  · exact oriented h1 h2 p q a b hp hq hne ha hb hab (Or.inr h)

end OMA.R_oeis_a162657_R1_H2_R1_H1_R1
