import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1
-- Credit: @KOTATOYADA
section
open Polynomial
variable {K : Type} [Field K] [CharZero K]

theorem F382eu {R : Type} [CommRing R] (f : R[X]) (i : ℕ) :
    (X*f.derivative).coeff i = (i : R)*f.coeff i := by
  cases i <;> simp [coeff_derivative, mul_comm]

-- the top outer coefficient of an Euler-type identity
theorem F382top {R : Type} [CommRing R] (P Q : R[X]) (a b z : R)
    (h : Q + (C a * X + C b)*P.derivative = C z*P) :
    Q.coeff P.natDegree + a*(P.natDegree*P.leadingCoeff) = z*P.leadingCoeff := by
  simpa [add_mul,mul_assoc,F382eu,coeff_derivative,coeff_eq_zero_of_natDegree_lt]
    using congrArg (coeff · P.natDegree) h

theorem F382low (f g : K[X]) (n : ℕ) (h : ∀ i < n, g.coeff i = 0) :
    (f*g).coeff n = f.coeff 0 * g.coeff n := by
  obtain ⟨k,rfl⟩ := X_pow_dvd_iff.mpr h
  simp [mul_left_comm f, coeff_X_pow_mul']

theorem F382w (P w a : K[X]) (z : K) (n : ℕ)
    (eq : w*P.derivative + a*(n*P) = C z*P) (hn : 0 < P.natTrailingDegree) :
    w.coeff 0 = 0 ∧ w.coeff 1 * P.natTrailingDegree + a.coeff 0 * n = z := by
  have hP : P ≠ 0 := by rintro rfl; simp at hn
  set N := P.natTrailingDegree
  have nz : P.coeff N ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hP
  have small (i) (hi : i < N) : P.coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree hi
  have e : w*P.derivative = (C z - a*n)*P := by linear_combination eq
  have eq1 := congrArg (coeff · (N-1)) e
  rw [F382low _ _ _ (fun i hi => by rw [coeff_derivative,small _ (by omega),zero_mul]),
    F382low _ _ _ (fun i hi => small i (by omega)),small _ (by omega),mul_zero,
    coeff_derivative,← Nat.cast_add_one,Nat.sub_add_cancel hn] at eq1
  have hw : w.coeff 0 = 0 := by simpa [nz, hn.ne'] using eq1
  refine ⟨hw,?_⟩
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr hw
  rw [mul_comm X,mul_assoc] at e
  have eq2 := congrArg (coeff · N) e
  rw [F382low _ _ _ (fun i hi => by rw [F382eu,small _ hi,mul_zero]),F382eu,F382low _ _ _ small,
    coeff_sub,coeff_C_zero,← map_natCast (C : K →+* K[X]) n,coeff_mul_C] at eq2
  rw [coeff_X_mul]
  apply mul_right_cancel₀ nz
  linear_combination eq2

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R3_H2_R1_H3_R1_H4_R1.H1 := by
  intro K _ _ _ δ _ p q d r s t T _ _ _ _ _ _ _ _ _ _ _ _ hr hs _ hp hq hpT _ _ _ _ _ _ _ _ _ _ _ _ _ _ htT
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c _ _ h _ _ he _ hdeg _ _ hd hj
  have dxc (f : K[X][X]) (i : ℕ) : (δ f).coeff i = (f.coeff i).derivative := rfl
  have cm (f : K[X][X]) : δ f.derivative = (δ f).derivative := by
    ext i : 1
    simp [dxc, coeff_derivative]
  have pn : 0 < p.natDegree := hp ▸ Nat.mul_pos (by omega) (by omega)
  have qn : 0 < q.natDegree := hq ▸ Nat.mul_pos (by omega) (by omega)
  -- the sharp degree bound makes the horizontal Euler component independent of the outer variable
  obtain ⟨w,wdef⟩ : ∃ w : K[X], r*p*q.derivative - s*q*p.derivative = C w := by
    set W := r*p*q.derivative - s*q*p.derivative
    have eq : W*q^(r-1) = p*h.derivative - s*p.derivative*h := by
      simp only [W,h,map_sub,derivative_mul,derivative_C,derivative_pow,map_natCast]
      rw [← mul_pow_sub_one (by omega : r ≠ 0) q,← mul_pow_sub_one (by omega : s ≠ 0) p]
      ring
    refine ⟨W.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
    by_cases hw : W = 0
    · simp [hw]
    have := natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (le_refl p.natDegree) (natDegree_derivative_le h))
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast s).le
        (natDegree_derivative_le p)) (le_refl h.natDegree))
    rw [← eq,natDegree_mul hw (pow_ne_zero _ (ne_zero_of_natDegree_gt qn)),natDegree_pow] at this
    omega
  -- the vertical component is linear in the outer variable
  obtain ⟨a,b,div,vdef⟩ : ∃ a b : K[X], w.derivative + a = C ((r+s)*d) ∧
      s*q*δ p - r*p*δ q = (C a * X + C b : K[X][X]) := by
    have dc : δ (C w) = C w.derivative := by
      ext (_|i) : 1 <;> simp [dxc]
    have hh := congrArg (δ ·) wdef
    simp [dc,cm] at hh
    refine ⟨C ((r+s)*d) - w.derivative,_,by ring,sub_eq_iff_eq_add'.mp (eq_C_of_derivative_eq_zero ?_)⟩
    simp only [map_sub,derivative_mul,derivative_X,derivative_C,derivative_natCast,map_add,
      map_mul,map_natCast]
    linear_combination ((r : K[X][X])+s)*hj - hh
  obtain ⟨ep,eq⟩ : C w * δ p + (C a * X + C b)*p.derivative = C (C (r*d))*p ∧
      C w * δ q + (C a * X + C b)*q.derivative = C (C (s*d))*q := by
    simp only [← wdef,← vdef,map_mul,map_natCast]
    exact ⟨by linear_combination (r : K[X][X])*p*hj, by linear_combination (s : K[X][X])*q*hj⟩
  have tp := F382top _ _ _ _ _ ep
  rw [coeff_C_mul,dxc,coeff_natDegree] at tp
  obtain ⟨w0,weight⟩ := F382w _ _ _ _ _ tp (hpT ▸ Nat.mul_pos (by omega) (by omega))
  push_cast [hpT,hp] at weight
  have du := congrArg (coeff · 0) div
  simp [coeff_derivative] at du
  have imp (z n : ℕ) (hz : z+2 ≤ r+s) (hn : 0 < n) (e : a.coeff 0 * n = z * d) : False := by
    have : (r+s)*T*n + z*t = n+z*T := by
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd)
        (by linear_combination -(T*n*r : K)*du + (n : K)*weight + ((T : K)-t)*r*e :
          ((r+s : K)*T*n + z*t)*(r*d) = (n+z*T)*(r*d))
    linarith only [this, hn, Nat.mul_le_mul_right (T*n) hz, Nat.mul_le_mul_left (z*T) hn,
      Nat.le_mul_of_pos_left n (show 0 < T by omega), Nat.zero_le (z*t)]
  -- at the lowest inner degree each of p and q is constant in the outer variable
  have sp (f : K[X][X]) (z : ℕ) (hz : z+2 ≤ r+s)
      (h : C w * δ f + (C a * X + C b)*f.derivative = C (C (z*d))*f) :
      f.derivative.map constantCoeff = 0 := by
    have he := congrArg (map constantCoeff) h
    simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_X,← derivative_map] at he
    rw [← derivative_map, derivative_eq_zero]
    refine Nat.eq_zero_of_not_pos fun hn => ?_
    have e := F382top _ _ _ _ _ he
    simp [w0] at e
    exact imp z _ hz hn (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt hn)) (by linear_combination e))
  apply hd
  simpa [sp p r (by omega) ep, sp q s (by omega) eq] using (congrArg (map constantCoeff) hj).symm

end
