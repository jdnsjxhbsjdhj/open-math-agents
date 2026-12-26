import OMAReductions.R_oeis_a282463_R1_H1_R1

-- Reduction oeis-a282463.R1.H1.R1.H2.R1 of step oeis-a282463.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A282463, fourth-power descent and a count of distinct obstructing primes

For a row n = c u⁴ + d m with m ≡ 1 mod 4, a failed two-square
test needs at least two distinct primes 3 mod 4 of odd valuation.
If they are larger than every odd parameter under consideration and
prime to c, none can obstruct two rows. H1 is this general lower bound.

For H2 first remove fourth powers and the three families of coefficients
2, 10 and 50. For each remaining n seek one coefficient c = t⁴ + y²
and a set of rows for which the available primes fall short of that bound.
Only the odd parts of the remainders enter the test. The set U can be any
subset of the odd parameters passing the small-prime restrictions.
-/

namespace OMA.R_oeis_a282463_R1_H1_R1_H2_R1

/-- A counting inequality for an arbitrary finite family of quartic rows. -/
def H1 : Prop :=
  ∀ (n c B : ℕ) (U P : Finset ℕ) (m d : ℕ → ℕ),
    (∀ u ∈ U, u < B ∧ u % 2 = 1 ∧ n = c*u^4 + d u*m u ∧ m u % 4 = 1) →
    (∀ p ∈ P, ¬ p ∣ c) →
    (∀ u ∈ U, ∀ p ∈ (m u).primeFactors, p % 4 = 3 →
      ¬ Even (padicValNat p (m u)) → B ≤ p ∧ p ∈ P) →
    (∀ u ∈ U, ¬ ∃ z w : ℕ, m u = z^2 + w^2) →
    2*U.card ≤ P.card

/-- The remaining upper bound at the fourth-root cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, (n % 4 = 3 ∨ n % 32 = 28) →
    (∀ k : ℕ, 2 ≤ k → ¬ k^4 ∣ n) →
    (∀ u z w : ℕ, 0 < u → n ≠ 2*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 10*u^4 + z^2 + w^2) →
    (∀ u z w : ℕ, 0 < u → n ≠ 50*u^4 + z^2 + w^2) →
    ∃ (t r s y B : ℕ) (U P : Finset ℕ) (m k : ℕ → ℕ),
      0 < t ∧ r ≤ s ∧ r*s = 60*t^4 ∧ 2*(r+s) = 31*t^2 + y ∧
      (B-1)^4 ≤ n ∧ n < B^4 ∧
      (∀ u ∈ U, u < B ∧ u % 2 = 1 ∧
        n = (t^4 + y^2)*u^4 + 2^(k u)*m u ∧ m u % 4 = 1) ∧
      (∀ p ∈ P, ¬ p ∣ t^4 + y^2) ∧
      (∀ u ∈ U, ∀ p ∈ (m u).primeFactors, p % 4 = 3 →
        ¬ Even (padicValNat p (m u)) → B ≤ p ∧ p ∈ P) ∧
      P.card < 2*U.card

lemma timesTwoPower (j m : ℕ) (h : ∃ a b : ℕ, m = a^2 + b^2) :
    ∃ z w : ℕ, 2^j*m = z^2 + w^2 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    obtain ⟨a,b,e⟩ := ih
    rw [pow_succ',mul_assoc,e]
    rcases le_total a b with hle|hle
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      exact ⟨a+(a+d),d,by ring⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      exact ⟨b+d+b,d,by ring⟩

lemma dilate {n t r s y u z w : ℕ}
    (pt : 0 < t) (le : r ≤ s) (prod : r*s = 60*t^4)
    (slope : 2*(r+s) = 31*t^2 + y) (pu : 0 < u)
    (e : n = (t^4 + y^2)*u^4 + z^2 + w^2) :
    ∃ T R S Y a b : ℕ, 0 < T ∧ R ≤ S ∧ R*S = 60*T^4 ∧
      2*(R+S) = 31*T^2 + Y ∧ n = T^4 + Y^2 + a^2 + b^2 := by
  refine ⟨t*u,r*u^2,s*u^2,y*u^2,z,w,mul_pos pt pu,
    Nat.mul_le_mul_right _ le,?_,?_,?_⟩
  · rw [show r*u^2*(s*u^2) = r*s*u^4 by ring,prod]
    ring
  · rw [show 2*(r*u^2+s*u^2) = 2*(r+s)*u^2 by ring,slope]
    ring
  rw [e]
  ring

lemma classes_div_fourth {k n : ℕ} (h : (k^4*n % 4 = 3 ∨ k^4*n % 32 = 28)) : n % 4 = 3 ∨ n % 32 = 28 := by
  have ko : k%2 = 1 := by
    by_contra h0
    obtain ⟨v,rfl⟩ : 2 ∣ k := by omega
    rw [mul_pow, mul_assoc] at h
    norm_num at h
    omega
  have k8 : k^4%8 = 1 := by
    rw [Nat.pow_mod]
    rcases (show k%8 = 1 ∨ k%8 = 3 ∨ k%8 = 5 ∨ k%8 = 7 by omega)
      with h|h|h|h <;> rw [h]
  have e : k^4*n = n+8*(k^4/8*n) := by
    calc
      k^4*n = (1+8*(k^4/8))*n := congrArg (fun v : ℕ => v*n) (by omega)
      _ = _ := by ring
  rcases h with h|h
  · left; omega
  · right
    obtain ⟨v,ev⟩ : 4 ∣ n := by omega
    rw [ev] at e h ⊢
    rw [show 8*(k^4/8*(4*v)) = 32*(k^4/8*v) by ring] at e
    omega

lemma representation (lower : H1) (upper : H2) (n : ℕ)
    (hn : n % 4 = 3 ∨ n % 32 = 28) :
    ∃ t r s y a b : ℕ, 0 < t ∧ r ≤ s ∧ r*s = 60*t^4 ∧
      2*(r+s) = 31*t^2 + y ∧ n = t^4 + y^2 + a^2 + b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases free : ∀ k : ℕ, 2 ≤ k → ¬ k^4 ∣ n
    · by_cases two : ∀ u z w : ℕ, 0 < u → n ≠ 2*u^4 + z^2 + w^2
      · by_cases ten : ∀ u z w : ℕ, 0 < u → n ≠ 10*u^4 + z^2 + w^2
        · by_cases fifty : ∀ u z w : ℕ, 0 < u → n ≠ 50*u^4 + z^2 + w^2
          · obtain ⟨t,r,s,y,B,U,P,m,k,pt,le,prod,slope,_,_,shape,coef,pool,lt⟩ :=
              upper n hn free two ten fifty
            have existsRow : ∃ u ∈ U, ∃ z w : ℕ, m u = z^2 + w^2 := by
              by_contra h
              apply lt.not_ge
              exact lower n (t^4+y^2) B U P m (fun u => 2^(k u)) shape coef pool
                (fun u hu no => h ⟨u,hu,no⟩)
            obtain ⟨u,hu,good⟩ := existsRow
            obtain ⟨z,w,eq⟩ := timesTwoPower (k u) (m u) good
            obtain ⟨_,odd,eu,_⟩ := shape u hu
            exact dilate pt le prod slope (u := u) (z := z) (w := w) (by omega) (by omega)
          · push Not at fifty
            obtain ⟨u,z,w,pu,e⟩ := fifty
            exact dilate (t := 1) (r := 4) (s := 15) (y := 7)
              (by decide) (by decide) (by decide) (by decide) pu (z := z) (w := w) e
        · push Not at ten
          obtain ⟨u,z,w,pu,e⟩ := ten
          exact dilate (t := 1) (r := 5) (s := 12) (y := 3)
            (by decide) (by decide) (by decide) (by decide) pu (z := z) (w := w) e
      · push Not at two
        obtain ⟨u,z,w,pu,e⟩ := two
        exact dilate (t := 1) (r := 6) (s := 10) (y := 1)
          (by decide) (by decide) (by decide) (by decide) pu (z := z) (w := w) e
    · push Not at free
      obtain ⟨k,hk,m,rfl⟩ := free
      have hm := classes_div_fourth hn
      have pm : 0 < m := by omega
      have lt : m < k^4*m := by
        have h4 := Nat.pow_le_pow_left hk 4
        nlinarith
      obtain ⟨t,r,s,y,z,w,pt,le,prod,slope,e⟩ := ih m lt hm
      apply dilate pt le prod slope (u := k) (z := k^2*z) (w := k^2*w) (by omega)
      rw [e]
      ring

theorem main : H1 → H2 → OMA.R_oeis_a282463_R1_H1_R1.H2 := by
  intro lower upper n hn _ _ _
  obtain ⟨t,r,s,y,z,w,pt,le,prod,slope,e⟩ := representation lower upper n hn
  exact ⟨t,r,s,y,pt,le,prod,slope,by omega,Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩

end OMA.R_oeis_a282463_R1_H1_R1_H2_R1
