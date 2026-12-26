import OMAReductions.R_oeis_a075248_R1_H2_R1_H2_R1

/-!
# A bounded divisor test for Sierpiński's conjecture

Write x = bg and z = ptg with pt and b coprime. Theorem ratio proves H1
in both directions. For b = 1 its sufficient direction recovers the two
families in FiveTrial.of_common_divisor in the Sierpiński R2 reduction.
Here b may vary, and necessary proves that the test captures every
solvable prime above five after a permutation of the denominators.

Write k v = pt+b and k+q = 5btu. When q = 1 the resulting equation
5btuv = pt+b+v is symmetric in b and v. When q = p it is symmetric
in t and v. Normalizing by these symmetries gives the smaller search
ranges in H2. The b = 1 test forces three simultaneous restrictions
by taking t = 1, 2, 3 and testing both divisors in each factor pair.

H2 is open. It asks only for a divisor in one of the two bounded
regions when all b = 1 tests and the parent offsets fail.
-/

-- Reduction oeis-a075248.R1.H2.R1.H2.R1.H2.R1 of step oeis-a075248.R1.H2.R1.H2.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a075248_R1_H2_R1_H2_R1_H2_R1

/-- A fixed reduced ratio z/x = pt/b. -/
def H1 : Prop :=
  ∀ p t b : ℕ, 0 < p → 0 < t → 0 < b → Nat.Coprime (p*t) b →
    ((∃ g y : ℕ, 0 < g ∧ 0 < y ∧
      5 * (b*g) * y * (p*t*g) = p * ((b*g)*y + y*(p*t*g) + (p*t*g)*(b*g))) ↔
      ∃ q k : ℕ, q ∣ p ∧ k ∣ p*t+b ∧ 5*b*t ∣ k+q)

/-- The remaining divisor problem on the simultaneous survivors. -/
def H2 : Prop :=
  ∀ n : ℕ, let p := 1260*n+1
    300 < p → p.Prime →
    (∀ d ∈ ({4, 9, 14} : Finset ℕ), ∀ u v : ℕ, u ∣ p * ((p + d) / 5) →
      v ∣ p * ((p + d) / 5) → ¬ d ∣ u + v) →
    (∀ a, a ∣ 630*n+1 → a % 5 = 1) →
    (∀ a, a ∣ 840*n+1 → a % 10 = 1) →
    (∀ a, a ∣ 945*n+1 → a % 15 ∈ ({1,2,4,8} : Finset ℕ)) →
    (∀ t k : ℕ, 0 < t → 2*t ≤ p → k ∣ p*t+1 → ¬ (5*t ∣ k+1 ∨ 5*t ∣ k+p)) →
    ∃ b t k : ℕ, 2 ≤ b ∧ 0 < t ∧ 2*t ≤ p ∧ Nat.Coprime (p*t) b ∧ k ∣ p*t+b ∧
      (3*b^2 ≤ p ∧ 5*b*t ∣ k+1 ∨ 2*b*t ≤ p ∧ 5*b*t ∣ k+p)

private lemma cancel_ratio (p t b g y : ℕ) (hp : 0 < p) (hg : 0 < g) :
    5 * (b*g) * y * (p*t*g) = p * ((b*g)*y + y*(p*t*g) + (p*t*g)*(b*g)) ↔
    5*b*t*g*y = (p*t+b)*y + p*t*b*g := by
  have aux : ∀ a b : ℕ, p*g*a = p*g*b ↔ a = b := fun _ _ =>
    ⟨Nat.eq_of_mul_eq_mul_left (by positivity), congrArg _⟩
  rw [← aux (5*b*t*g*y)]
  ring_nf

/-- Extract the reduced ratio certificate by factoring the positive excess
5btg - (pt+b). It is coprime to bt, hence divides pg. -/
theorem ratio : H1 := by
  intro p t b hp ht hb hc
  constructor
  · rintro ⟨g,y,hg,hy,eqn⟩
    have e := (cancel_ratio p t b g y hp hg).mp eqn
    have he : p*t+b < 5*b*t*g := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
      rw [e]
      exact Nat.lt_add_of_pos_right (by positivity)
    let v := 5*b*t*g - (p*t+b)
    have add : p*t+b+v = 5*b*t*g := by unfold v; omega
    have vy : v*y = p*t*b*g := by
      rw [show v = 5*b*t*g - (p*t+b) from rfl, Nat.sub_mul, e]
      omega
    have c : Nat.Coprime (p*t+b) (b*t) := by
      exact (Nat.coprime_add_self_left.mpr hc).mul_right
        (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) (Nat.coprime_self_add_left.mpr hc.symm))
    have cv : Nat.Coprime v (b*t) := by
      let a := v.gcd (b*t)
      have ha : a ∣ b*t := Nat.gcd_dvd_right _ _
      have hz : a ∣ p*t+b+v := by
        rw [add]
        exact ha.trans ⟨5*g, by ring⟩
      have had : a ∣ p*t+b := (Nat.dvd_add_iff_left (Nat.gcd_dvd_left _ _)).mpr hz
      have one := Nat.dvd_gcd had ha
      rw [c.gcd_eq_one] at one
      exact Nat.eq_one_of_dvd_one one
    have div : v ∣ p*g := cv.dvd_of_dvd_mul_left ⟨y, by rw [vy]; ring⟩
    obtain ⟨q,r,hq,hr,prod⟩ := Nat.dvd_mul.mp div
    have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr hg
    obtain ⟨u,hu⟩ := hr
    have fac : p*t+b + r*q = r*(5*b*t*u) := by
      rw [mul_comm r q, prod, add, hu]
      ring
    have dr : r ∣ p*t+b := (Nat.dvd_add_iff_left (dvd_mul_right r q)).mpr ⟨_,fac⟩
    obtain ⟨k,hk⟩ := dr
    refine ⟨q,k,hq,⟨r,by rw [hk,mul_comm]⟩,u,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hrpos
    rw [mul_add, ← hk, fac]
  · rintro ⟨q,k,hq,hk,hd⟩
    have hq' := Nat.pos_of_dvd_of_pos hq hp
    have hk' := Nat.pos_of_dvd_of_pos hk (show 0 < p*t+b by positivity)
    obtain ⟨s,hs⟩ := hq
    obtain ⟨r,hr⟩ := hk
    obtain ⟨u,hu⟩ := hd
    have ps : 0 < s := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hs; omega
    have pr : 0 < r := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hr
      omega
    have pu : 0 < u := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hu
      omega
    refine ⟨u*r, s*t*b*u, by positivity, by positivity,
      (cancel_ratio p t b (u*r) (s*t*b*u) hp (by positivity)).mpr ?_⟩
    calc
      _ = (5*b*t*u)*r*(s*t*b*u) := by ring
      _ = (k*r)*(s*t*b*u) + (q*s)*t*b*(u*r) := by rw [← hu]; ring
      _ = _ := by rw [← hr, ← hs]

/-- Normalize the two prime cases by distinct symmetries.
For q=1 we may exchange b and v, for q=p we may exchange t and v,
where v is the cofactor of k in pt+b. -/
theorem normalize {p t b q k : ℕ} (prime : p.Prime) (large : 5 < p)
    (ht : 0 < t) (hb : 0 < b) (hc : (p*t).Coprime b)
    (hq : q ∣ p) (hk : k ∣ p*t+b) (hd : 5*b*t ∣ k+q) :
    ∃ B T K : ℕ, 1 ≤ B ∧ 0 < T ∧ 2*T ≤ p ∧ Nat.Coprime (p*T) B ∧ K ∣ p*T+B ∧
      (3*B^2 ≤ p ∧ 5*B*T ∣ K+1 ∨ 2*B*T ≤ p ∧ 5*B*T ∣ K+p) := by
  have hp := prime.pos
  have hkpos := Nat.pos_of_dvd_of_pos hk (show 0 < p*t+b by positivity)
  obtain ⟨v,hv⟩ := hk
  obtain ⟨u,hu⟩ := hd
  have vp : 0 < v := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hv
    omega
  have up : 0 < u := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hu
    omega
  have eqn : 5*b*u*v*t = p*t + (b+q*v) := by
    calc
      _ = (5*b*t*u)*v := by ring
      _ = _ := by rw [← hu, add_mul, ← hv]; ring
  have more : p < 5*b*u*v := by
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [eqn]
    exact Nat.lt_add_of_pos_right (by positivity)
  have vd : v ∣ p*t+b := ⟨k,by rw [hv,mul_comm]⟩
  have low : 5*b*v*t ≤ 5*b*u*v*t := by
    linarith only [Nat.mul_le_mul_left (5*b*v*t) (show 1 ≤ u from up)]
  rcases (Nat.dvd_prime prime).mp hq with he | he <;> subst q
  · have budget : 3*b*v ≤ p := by
      apply le_of_mul_le_mul_right _ ht
      have a : b ≤ b*v*t := by simpa [mul_assoc] using Nat.mul_le_mul_left b (Nat.mul_pos vp ht)
      have c : v ≤ b*v*t := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left v (Nat.mul_pos hb ht)
      linarith only [low,eqn,a,c]
    have size : t ≤ b+v := by
      have e := Nat.mul_le_mul_right t more
      linarith only [e,eqn]
    have sum : b+v ≤ b*v+1 := by nlinarith
    have lim : 2*t ≤ p := by linarith only [size,sum,budget,large]
    by_cases small : b ≤ v
    · exact ⟨b,t,k,hb,ht,lim,hc,⟨v,hv⟩,Or.inl ⟨by nlinarith,⟨u,hu⟩⟩⟩
    · have cv : (p*t).Coprime v := Nat.Coprime.of_dvd_right vd
        (Nat.coprime_self_add_right.mpr hc)
      obtain ⟨j,hj⟩ : ∃ j, 5*v*t*u = j+1 := ⟨5*v*t*u-1, by
        have : 0 < 5*v*t*u := by positivity
        omega⟩
      refine ⟨v,t,j,vp,ht,lim,cv,⟨b,?_⟩,Or.inl ⟨by nlinarith,⟨u,hj.symm⟩⟩⟩
      linarith only [eqn,congrArg (fun z => z*b) hj]
  · have lim (a c : ℕ) (ha : 0 < a) (le : a ≤ c)
        (l : 5*b*a*c ≤ p*a + (b+p*c)) : 2*b*a ≤ p := by
      apply le_of_mul_le_mul_right _ (ha.trans_le le)
      have h1 : b ≤ b*a*c := by
        simpa [mul_assoc] using Nat.mul_le_mul_left b (Nat.mul_pos ha (ha.trans_le le))
      linarith only [l,h1,Nat.mul_le_mul_left p le]
    by_cases small : t ≤ v
    · have l := lim t v ht small (by linarith only [low,eqn])
      exact ⟨b,t,k,hb,ht,by nlinarith,hc,⟨v,hv⟩,Or.inr ⟨l,⟨u,hu⟩⟩⟩
    · have cv : (p*v).Coprime b := (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hc).mul_left
        (Nat.Coprime.of_dvd_left vd (Nat.coprime_add_self_left.mpr hc))
      have l := lim v t vp (by omega) (by linarith only [low,eqn])
      have hj : 5*b*u*v - p + p = 5*b*v*u := by rw [Nat.sub_add_cancel more.le];ring
      refine ⟨b,v,5*b*u*v-p,hb,vp,by nlinarith,cv,⟨t,?_⟩,Or.inr ⟨l,⟨u,hj⟩⟩⟩
      rw [Nat.sub_mul,eqn]
      omega

/-- For primes above five every representation gives a bounded certificate.
This also justifies asking for the restricted form of witness in H2. -/
theorem necessary {p x y z : ℕ} (prime : p.Prime) (large : 5 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eqn : 5*x*y*z = p*(x*y+y*z+z*x)) :
    ∃ B T K : ℕ, 1 ≤ B ∧ 0 < T ∧ 2*T ≤ p ∧ Nat.Coprime (p*T) B ∧ K ∣ p*T+B ∧
      (3*B^2 ≤ p ∧ 5*B*T ∣ K+1 ∨ 2*B*T ≤ p ∧ 5*B*T ∣ K+p) := by
  let goal : Prop := ∃ B T K : ℕ, 1 ≤ B ∧ 0 < T ∧ 2*T ≤ p ∧ Nat.Coprime (p*T) B ∧ K ∣ p*T+B ∧
      (3*B^2 ≤ p ∧ 5*B*T ∣ K+1 ∨ 2*B*T ≤ p ∧ 5*B*T ∣ K+p)
  have extract (a c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
      (e : 5*a*c*d = p*(a*c+c*d+d*a)) (na : ¬ p ∣ a) (dd : p ∣ d) : goal := by
    obtain ⟨w,rfl⟩ := dd
    let g := a.gcd w
    let b := a/g
    let t := w/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    have ab : b*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have wt : t*g = w := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hb : 0 < b := Nat.pos_of_dvd_of_pos ⟨g,ab.symm⟩ ha
    have ht : 0 < t := Nat.pos_of_dvd_of_pos ⟨g,wt.symm⟩ (Nat.pos_of_mul_pos_left hd)
    have cp : p.Coprime b := Nat.Coprime.of_dvd_right ⟨g,ab.symm⟩
      (prime.coprime_iff_not_dvd.mpr na)
    have co : (p*t).Coprime b := cp.mul_left (Nat.coprime_div_gcd_div_gcd hg).symm
    have e' : p*t*g = p*w := by rw [mul_assoc,wt]
    obtain ⟨q,k,hq,hk,hdiv⟩ := (ratio p t b prime.pos ht hb co).mp
      ⟨g,c,hg,hc,by rw [ab,e']; exact e⟩
    exact normalize prime large ht hb co hq hk hdiv
  have orient (a c d : ℕ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
      (e : 5*a*c*d = p*(a*c+c*d+d*a)) (dd : p ∣ d) : goal := by
    by_cases da : p ∣ a
    · have nc : ¬ p ∣ c := by
        intro dc
        have s := Nat.mul_le_mul_right (c*d) (Nat.le_of_dvd ha da)
        have t := Nat.mul_le_mul_right (d*a) (Nat.le_of_dvd hc dc)
        have u := Nat.mul_le_mul_right (a*c) (Nat.le_of_dvd hd dd)
        linarith only [e,s,t,u,show 0 < a*c*d by positivity]
      exact extract c a d hc ha hd (by linarith only [e]) nc dd
    · exact extract a c d ha hc hd e da dd
  have divides : p ∣ 5*x*y*z := ⟨_,eqn⟩
  rcases prime.dvd_mul.mp divides with dxy | dz
  · rcases prime.dvd_mul.mp dxy with dx | dy
    · rcases prime.dvd_mul.mp dx with bad | dx
      · exact (large.not_ge (Nat.le_of_dvd (by decide) bad)).elim
      · exact orient y z x hy hz hx (by linarith only [eqn]) dx
    · exact orient z x y hz hx hy (by linarith only [eqn]) dy
  · exact orient x y z hx hy hz eqn dz

private lemma sieve1 (n : ℕ)
    (h : ∀ k : ℕ, k ∣ (1260*n+1)*1+1 → ¬ 5 ∣ k+1)
    (a : ℕ) (ha : a ∣ 630*n+1) : a % 5 = 1 := by
  obtain ⟨b,hb⟩ := ha
  have prod : (1260*n+1)*1+1 = 2*(a*b) := by rw [← hb]; ring
  have inv : (a % 5 * (b % 5)) % 5 = 1 := by
    rw [← Nat.mul_mod, ← hb]
    omega
  have tab : ∀ i j : Fin 5, (i.val*j.val)%5 = 1 →
        (1*i.val+1)%5 ≠ 0 →
        (2*i.val+1)%5 ≠ 0 →
        (1*j.val+1)%5 ≠ 0 →
        (2*j.val+1)%5 ≠ 0 →
        i.val = 1 := by decide
  refine tab ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩ inv ?_ ?_ ?_ ?_
  · have no := h (1*a) ⟨2*b, by rw [prod]; ring⟩
    change (1*(a%5)+1)%5 ≠ 0
    omega
  · have no := h (2*a) ⟨1*b, by rw [prod]; ring⟩
    change (2*(a%5)+1)%5 ≠ 0
    omega
  · have no := h (1*b) ⟨2*a, by rw [prod]; ring⟩
    change (1*(b%5)+1)%5 ≠ 0
    omega
  · have no := h (2*b) ⟨1*a, by rw [prod]; ring⟩
    change (2*(b%5)+1)%5 ≠ 0
    omega

private lemma sieve2 (n : ℕ)
    (h : ∀ k : ℕ, k ∣ (1260*n+1)*2+1 → ¬ 10 ∣ k+1)
    (a : ℕ) (ha : a ∣ 840*n+1) : a % 10 = 1 := by
  obtain ⟨b,hb⟩ := ha
  have prod : (1260*n+1)*2+1 = 3*(a*b) := by rw [← hb]; ring
  have inv : (a % 10 * (b % 10)) % 10 = 1 := by
    rw [← Nat.mul_mod, ← hb]
    omega
  have tab : ∀ i j : Fin 10, (i.val*j.val)%10 = 1 →
        (1*i.val+1)%10 ≠ 0 →
        (3*i.val+1)%10 ≠ 0 →
        (1*j.val+1)%10 ≠ 0 →
        (3*j.val+1)%10 ≠ 0 →
        i.val = 1 := by decide
  refine tab ⟨a%10,Nat.mod_lt _ (by decide)⟩ ⟨b%10,Nat.mod_lt _ (by decide)⟩ inv ?_ ?_ ?_ ?_
  · have no := h (1*a) ⟨3*b, by rw [prod]; ring⟩
    change (1*(a%10)+1)%10 ≠ 0
    omega
  · have no := h (3*a) ⟨1*b, by rw [prod]; ring⟩
    change (3*(a%10)+1)%10 ≠ 0
    omega
  · have no := h (1*b) ⟨3*a, by rw [prod]; ring⟩
    change (1*(b%10)+1)%10 ≠ 0
    omega
  · have no := h (3*b) ⟨1*a, by rw [prod]; ring⟩
    change (3*(b%10)+1)%10 ≠ 0
    omega

private lemma sieve3 (n : ℕ)
    (h : ∀ k : ℕ, k ∣ (1260*n+1)*3+1 → ¬ 15 ∣ k+1)
    (a : ℕ) (ha : a ∣ 945*n+1) : a % 15 ∈ ({1,2,4,8} : Finset ℕ) := by
  obtain ⟨b,hb⟩ := ha
  have prod : (1260*n+1)*3+1 = 4*(a*b) := by rw [← hb]; ring
  have inv : (a % 15 * (b % 15)) % 15 = 1 := by
    rw [← Nat.mul_mod, ← hb]
    omega
  have tab : ∀ i j : Fin 15, (i.val*j.val)%15 = 1 →
        (1*i.val+1)%15 ≠ 0 →
        (2*i.val+1)%15 ≠ 0 →
        (4*i.val+1)%15 ≠ 0 →
        (1*j.val+1)%15 ≠ 0 →
        (2*j.val+1)%15 ≠ 0 →
        (4*j.val+1)%15 ≠ 0 →
        i.val ∈ ({1,2,4,8} : Finset ℕ) := by decide
  refine tab ⟨a%15,Nat.mod_lt _ (by decide)⟩ ⟨b%15,Nat.mod_lt _ (by decide)⟩ inv ?_ ?_ ?_ ?_ ?_ ?_
  · have no := h (1*a) ⟨4*b, by rw [prod]; ring⟩
    change (1*(a%15)+1)%15 ≠ 0
    omega
  · have no := h (2*a) ⟨2*b, by rw [prod]; ring⟩
    change (2*(a%15)+1)%15 ≠ 0
    omega
  · have no := h (4*a) ⟨1*b, by rw [prod]; ring⟩
    change (4*(a%15)+1)%15 ≠ 0
    omega
  · have no := h (1*b) ⟨4*a, by rw [prod]; ring⟩
    change (1*(b%15)+1)%15 ≠ 0
    omega
  · have no := h (2*b) ⟨2*a, by rw [prod]; ring⟩
    change (2*(b%15)+1)%15 ≠ 0
    omega
  · have no := h (4*b) ⟨1*a, by rw [prod]; ring⟩
    change (4*(b%15)+1)%15 ≠ 0
    omega


theorem main : H1 → H2 → OMA.R_oeis_a075248_R1_H2_R1_H2_R1.H2 := by
  intro h rem p hlarge prime residue fails
  have use_pair (t b : ℕ) (ht : 0 < t) (hb : 0 < b) (hc : Nat.Coprime (p*t) b)
      (ex : ∃ q k : ℕ, q ∣ p ∧ k ∣ p*t+b ∧ 5*b*t ∣ k+q) :
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5*x*y*z = p*(x*y+y*z+z*x) := by
    obtain ⟨g,y,hg,hy,eqn⟩ := (h p t b prime.pos ht hb hc).mpr ex
    exact ⟨b*g,y,p*t*g,by positivity,hy,by positivity,eqn⟩
  by_cases small : ∃ t k : ℕ, 0 < t ∧ 2*t ≤ p ∧ k ∣ p*t+1 ∧ (5*t ∣ k+1 ∨ 5*t ∣ k+p)
  · obtain ⟨t,k,ht,_,hk,hd⟩ := small
    apply use_pair t 1 ht (by decide) (by simp)
    rcases hd with e | e
    · exact ⟨1,k,one_dvd _,hk,by simpa using e⟩
    · exact ⟨p,k,dvd_refl _,hk,by simpa using e⟩
  have no (t k : ℕ) (ht : 0 < t) (htp : 2*t ≤ p) (hk : k ∣ p*t+1) :
      ¬ (5*t ∣ k+1 ∨ 5*t ∣ k+p) := fun e => small ⟨t,k,ht,htp,hk,e⟩
  have cut (t : ℕ) (ht : 0 < t) (ht' : t ≤ 3) (k) (hk : k ∣ p*t+1) :
      ¬ 5*t ∣ k+1 := fun e => no t k ht (by nlinarith) hk (.inl e)
  obtain ⟨n,rfl⟩ : ∃ n, p = 1260*n+1 := ⟨p/1260,by omega⟩
  obtain ⟨b,t,k,hb,ht,_,hc,hk,hd⟩ := rem n hlarge prime fails
    (sieve1 n (cut 1 (by decide) (by decide))) (sieve2 n (cut 2 (by decide) (by decide)))
    (sieve3 n (cut 3 (by decide) (by decide))) no
  apply use_pair t b ht (by omega) hc
  rcases hd with ⟨_,e⟩ | ⟨_,e⟩
  · exact ⟨1,k,one_dvd _,hk,e⟩
  · exact ⟨_,k,dvd_refl _,hk,e⟩


end OMA.R_oeis_a075248_R1_H2_R1_H2_R1_H2_R1
