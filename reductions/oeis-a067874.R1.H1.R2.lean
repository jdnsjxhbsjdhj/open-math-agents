import OMAReductions.R_oeis_a067874_R1

-- Credit: @kumagi
/-!
# A growing lower bound for the squarefree part of p# − 1
https://oeis.org/A067874, lower neighbor only.

If p# = d y² + 1, every odd prime up to p splits for −d. On odd
integers the Jacobi symbol of −d changes sign on translation by 2d.
We approximate 2d from above by a product t(m−j)(m+j), with m odd
and j even, whose excess is small enough for this to be impossible
when m+j ≤ p. Taking t odd just below √p/10 gives a lower bound
of order p^(5/2) for d. No analytic estimates are used.
-/

namespace OMA.R_oeis_a067874_R1_H1_R2

/-- Prime kernel in the remaining range. -/
def H1 : Prop := ∀ p d y : ℕ, p.Prime → 101 < p → p < y →
    d.Prime → d%4 = 1 → (∀ r : ℕ, r.Prime → r ∣ d → p < r) →
    p.sqrt * p^2 ≤ 108*d →
    (∀ t : ℕ, Odd t → 10*t ≤ p.sqrt → t*(p-2*p.sqrt-2)^2 ≤ 2*d) →
    primorial p ≠ d*y^2+1

/-- Composite squarefree kernel in the remaining range. -/
def H2 : Prop := ∀ p d y : ℕ, p.Prime → 101 < p → p < y →
    Squarefree d → ¬ d.Prime → 1 < d → d%4 = 1 → (∀ r : ℕ, r.Prime → r ∣ d → p < r) →
    p.sqrt * p^2 ≤ 108*d →
    (∀ t : ℕ, Odd t → 10*t ≤ p.sqrt → t*(p-2*p.sqrt-2)^2 ≤ 2*d) →
    primorial p ≠ d*y^2+1

theorem one_mod_four {p d y : ℕ} (hp : 2 ≤ p) (e : primorial p = d*y^2+1) :
    d % 4 = 1 := by
  have h₂ := Nat.prime_two.dvd_primorial_iff.mpr hp
  have h₄ := Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial p) 2 Nat.prime_two
  have m : (d*y^2)%4 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod y] at m
  have hy := Nat.mod_lt y (by decide : 0 < 4)
  interval_cases y%4 <;> norm_num at m <;> omega

theorem symbol_small {p d y : ℕ} (e : primorial p = d*y^2+1) (a : ℕ)
    (ne : a ≠ 0) (ha : a ≤ p) : jacobiSym (-(d:ℤ)) a = 1 := by
  induction a using Nat.recOnMul with
  | zero => contradiction
  | one => exact jacobiSym.one_right _
  | prime r hr =>
    obtain ⟨k,hk⟩ := hr.dvd_primorial_iff.mpr ha
    have he : (-(d:ℤ)) * (y:ℤ)^2 = 1 - (k:ℤ)*r := by
      rw [e] at hk
      have hi : (d:ℤ)*y^2+1 = r*k := by exact_mod_cast hk
      linarith
    have h : jacobiSym ((-(d:ℤ)) * (y:ℤ)^2) r = jacobiSym 1 r := by
      apply jacobiSym.mod_left'
      rw [he, sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right]
    rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.one_left] at h
    rcases jacobiSym.trichotomy (y:ℤ) r with h'|h'|h' <;> norm_num [h'] at h <;> exact h
  | mul a b ia ib =>
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp ne
    rw [jacobiSym.mul_right' _ u v, ia u ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
      (Nat.dvd_mul_right _ _)).trans ha), ib v ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne)
      (Nat.dvd_mul_left _ _)).trans ha), one_mul]

theorem flip {d a b : ℕ} (hd : d%4 = 1) (ha : Odd a) (hb : Odd b)
    (eq : a = b + 2*d) : jacobiSym (-(d:ℤ)) a = -jacobiSym (-(d:ℤ)) b := by
  have h : jacobiSym (a:ℤ) d = jacobiSym (b:ℤ) d := by
    apply jacobiSym.mod_left'
    rw [eq, Nat.cast_add, Nat.cast_mul, Int.add_mul_emod_self_right]
  rw [jacobiSym.neg _ ha, jacobiSym.neg _ hb,
      jacobiSym.quadratic_reciprocity_one_mod_four hd ha,
      jacobiSym.quadratic_reciprocity_one_mod_four hd hb, h]
  have hh := Nat.odd_iff.mp hb
  rw [ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> omega

/-- Least odd m with t m² > 2d. -/
theorem first_square {p d t : ℕ} (ht : 0 < t) (s : ℕ)
    (bad : 2*d < t*(p-2*s-2)^2) :
    ∃ m : ℕ, Odd m ∧ m+2*s+1 ≤ p ∧ 2*d < t*m^2 ∧ t*m^2 < 2*d + t*(4*m) := by
  have room : 0 < p-2*s-2 := by
    by_contra! e
    rw [show p-2*s-2 = 0 by omega] at bad
    simp at bad
  let b := (p-2*s-2)/2
  have test : 2*d < t*(2*b+1)^2 := by
    apply lt_of_lt_of_le bad
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold b; omega) _)
  have ex : ∃ k : ℕ, 2*d < t*(2*k+1)^2 := ⟨b,test⟩
  let k := Nat.find ex
  have le : k ≤ b := Nat.find_min' ex test
  refine ⟨2*k+1, ⟨k,rfl⟩, by unfold b at le; omega, Nat.find_spec ex, ?_⟩
  by_cases hk : k = 0
  · rw [hk]
    nlinarith
  have prev : t*(2*(k-1)+1)^2 ≤ 2*d := le_of_not_gt (Nat.find_min ex
    (show k-1 < k by omega))
  have e : k = k-1+1 := by omega
  rw [e]
  nlinarith

/-- Largest even j for which t(m²−j²) still exceeds 2d. -/
theorem last_square {m t d : ℕ} (hi : 2*d < t*m^2) :
    ∃ j : ℕ, Even j ∧ 2*d + t*j^2 < t*m^2 ∧ t*m^2 ≤ 2*d + t*(j+2)^2 := by
  have ex : ∃ k : ℕ, t*m^2 ≤ 2*d + t*(2*k)^2 :=
    ⟨m, by have := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (show m ≤ 2*m by omega) 2)
           omega⟩
  let k := Nat.find ex
  have h : t*m^2 ≤ 2*d + t*(2*k)^2 := Nat.find_spec ex
  have hk : k ≠ 0 := by intro e; rw [e] at h; simp at h; omega
  refine ⟨2*(k-1), even_two_mul _, ?_, by rw [show 2*(k-1)+2=2*k by omega]; exact h⟩
  exact lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))

theorem approximate {p d t : ℕ} (ht : 0 < t) (st : 10*t ≤ p.sqrt)
    (bad : 2*d < t*(p-2*p.sqrt-2)^2) :
    ∃ a b r : ℕ, Odd a ∧ Odd b ∧ a ≤ p ∧ b ≤ p ∧ 0 < r ∧ r ≤ p ∧
      t*a*b = r + 2*d := by
  obtain ⟨m,mo,room,hi,step⟩ := first_square ht _ bad
  obtain ⟨j,je,above,below⟩ := last_square hi
  have jm : j < m := by
    by_contra! ge
    have := Nat.mul_le_mul_left t (Nat.pow_le_pow_left ge 2)
    omega
  have sj : j^2 < 4*m := by
    by_contra! ge
    have := Nat.mul_le_mul_left t ge
    omega
  have size : j ≤ 2*p.sqrt+1 := by
    have top := Nat.lt_succ_sqrt p
    rw [Nat.succ_eq_add_one] at top
    by_contra! ge
    nlinarith [Nat.pow_le_pow_left (show 2*p.sqrt+2 ≤ j by omega) 2]
  have length : t*(4*j+4) ≤ p := by
    have := Nat.mul_le_mul_left t (show 4*j+4 ≤ 10*p.sqrt by omega)
    have sq : p.sqrt*p.sqrt ≤ p := Nat.le_sqrt.mp le_rfl
    nlinarith [Nat.mul_le_mul_right p.sqrt st]
  have diff : t*(m-j)*(m+j) + t*j^2 = t*m^2 := by
    have e : (m-j)*(m+j) + j^2 = m^2 := by
      nlinarith [congrArg (fun a => a*(m+j)) (Nat.sub_add_cancel jm.le)]
    rw [mul_assoc t (m-j), ← mul_add, e]
  rw [Nat.odd_iff] at mo
  rw [even_iff_two_dvd] at je
  refine ⟨m-j,m+j,t*(m-j)*(m+j)-2*d,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    by omega,by omega,by omega,?_,by omega⟩
  have : t*(j+2)^2 = t*j^2+t*(4*j+4) := by ring
  omega

theorem kernel_bound {p d y : ℕ} (hp : 101 < p) (e : primorial p = d*y^2+1)
    (t : ℕ) (ot : Odd t) (st : 10*t ≤ p.sqrt) :
    t*(p-2*p.sqrt-2)^2 ≤ 2*d := by
  have nz {k : ℕ} (h : Odd k) : k ≠ 0 := by rw [Nat.odd_iff] at h; omega
  have ht : 0 < t := Nat.pos_of_ne_zero (nz ot)
  have tp : t ≤ p := by have := Nat.sqrt_le_self p; omega
  by_contra! bad
  obtain ⟨a,b,r,oa,ob,ap,bp,hr,rp,eq⟩ := approximate ht st bad
  have ha := (ot.mul oa).mul ob
  have oddr : Odd r := by
    rw [Nat.odd_iff, eq] at ha
    exact Nat.odd_iff.mpr (by omega)
  have h := flip (one_mod_four (by omega) e) ha oddr eq
  rw [jacobiSym.mul_right' _ (nz (ot.mul oa)) (nz ob),
    jacobiSym.mul_right' _ (nz ot) (nz oa), symbol_small e t (nz ot) tp,
    symbol_small e a (nz oa) ap, symbol_small e b (nz ob) bp,
    symbol_small e r hr.ne' rp] at h
  norm_num at h

/-- Uniform version with the floor of the square root. -/
theorem growth {p d y : ℕ} (hp : 101 < p) (e : primorial p = d*y^2+1) :
    p.sqrt * p^2 ≤ 108*d := by
  let t := 2*((p.sqrt-10)/20)+1
  let a := p-2*p.sqrt-2
  have hs : 10 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have ht : 10*t ≤ p.sqrt := by unfold t; omega
  have low : p.sqrt ≤ 30*t := by unfold t; omega
  have sq : p.sqrt*p.sqrt ≤ p := Nat.le_sqrt.mp le_rfl
  have h : 3*p ≤ 4*a := by
    have : 8*p.sqrt+8 ≤ p := by nlinarith
    unfold a
    omega
  have bound : t*a^2 ≤ 2*d :=
    kernel_bound hp e t ⟨_,rfl⟩ ht
  have p2 : 9*p^2 ≤ 16*a^2 := by nlinarith [Nat.pow_le_pow_left h 2]
  nlinarith only [Nat.mul_le_mul low p2, bound, Nat.zero_le d]

theorem extract {N q : ℕ} (hN : 0 < N) (hq : q*q ∣ N) (pos : 0 < q) :
    ∃ d y : ℕ, q ≤ y ∧ N = d*y^2 ∧ Squarefree d := by
  have ex : ∃ d : ℕ, ∃ y : ℕ, q ≤ y ∧ N = d*y^2 := by
    obtain ⟨k,hk⟩ := hq
    exact ⟨k,q,le_rfl,by rw [pow_two, mul_comm k, hk]⟩
  classical
  let d := Nat.find ex
  obtain ⟨y,le,eq⟩ := Nat.find_spec ex
  change N = d*y^2 at eq
  refine ⟨d,y,le,eq,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro r pr dv
  obtain ⟨k,e⟩ := dv
  have rk := pr.two_le
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at e
    rw [e,zero_mul] at eq
    omega
  have lt : k < d := by rw [e]; nlinarith [Nat.mul_le_mul_right k (show 4 ≤ r*r by nlinarith)]
  apply Nat.find_min ex lt
  refine ⟨r*y,by nlinarith,?_⟩
  rw [eq,e]
  ring

theorem rough {p d y : ℕ} (e : primorial p = d*y^2+1) (r : ℕ) (pr : r.Prime)
    (h : r ∣ d*y^2) : p < r := by
  by_contra! le
  have dvd := pr.dvd_primorial_iff.mpr le
  rw [e] at dvd
  exact pr.not_dvd_one (by simpa using Nat.dvd_sub dvd h)

theorem main : H1 → H2 → OMA.R_oeis_a067874_R1.H1 := by
  intro primeKernel compositeKernel p q hp gt hq lt div
  have large : 2 ≤ primorial p := by
    simpa using (primorial_mono (show 2 ≤ p by omega))
  obtain ⟨d,y,le,eq,sf⟩ := extract (by omega : 0 < primorial p-1) div hq.pos
  have e : primorial p = d*y^2+1 := by omega
  have hd := one_mod_four (by omega) e
  have factors (r : ℕ) (pr : r.Prime) (h : r ∣ d) : p < r :=
    rough e r pr (dvd_mul_of_dvd_left h _)
  have g := growth gt e
  have ten : 10 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have lo := Nat.mul_le_mul ten (Nat.pow_le_pow_left (show 102 ≤ p by omega) 2)
  have one : 1 < d := by omega
  by_cases pr : d.Prime
  · exact primeKernel p d y hp gt (lt_of_lt_of_le lt le) pr hd factors g (kernel_bound gt e) e
  exact compositeKernel p d y hp gt (lt_of_lt_of_le lt le) sf pr one hd factors g (kernel_bound gt e) e

theorem necessary (h : OMA.R_oeis_a067874_R1.H1) : H1 ∧ H2 := by
  have all (p d y : ℕ) (hp : p.Prime) (gt : 101 < p) (lt : p < y)
      (e : primorial p = d*y^2+1) : False := by
    have pr := Nat.minFac_prime (by omega : y ≠ 1)
    have dvd := Nat.minFac_dvd y
    have pq := rough e _ pr (dvd_mul_of_dvd_right (dvd_pow dvd (by decide : 2 ≠ 0)) _)
    apply h p _ hp gt pr pq
    rw [e, Nat.add_sub_cancel, pow_two]
    exact dvd_mul_of_dvd_right (mul_dvd_mul dvd dvd) _
  exact ⟨fun p d y hp gt lt _ _ _ _ _ => all p d y hp gt lt,
    fun p d y hp gt lt _ _ _ _ _ _ _ => all p d y hp gt lt⟩


end OMA.R_oeis_a067874_R1_H1_R2
