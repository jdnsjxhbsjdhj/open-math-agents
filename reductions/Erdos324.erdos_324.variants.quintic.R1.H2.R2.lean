import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R2

-- Integral parametrization of the kernel of (a,-b).
def H1 : Prop :=
  ∀ a b A B : ℤ, Int.gcd a b = 1 → a*A = b*B →
    ∃ t : ℤ, A = b*t ∧ B = a*t

lemma kernel : H1 := by
  intro a b A B cop e
  have bez := Int.gcd_eq_gcd_ab a b
  rw [cop, Nat.cast_one] at bez
  refine ⟨Int.gcdA a b * B + Int.gcdB a b * A, ?_, ?_⟩
  · linear_combination A * bez + Int.gcdA a b * e
  · linear_combination B * bez - Int.gcdB a b * e

-- For fixed reduced gaps, test the same positive index t in two sequences.
-- The outer square root w must itself give a square after doubling and shifting.
def H2 : Prop :=
  ∀ a b g t : ℤ, 0 < b → b < a → 0 < g → 0 < t → Int.gcd a b = 1 →
    (¬ ∃ r : ℤ, r^2 = a*b) → ((a*g : ℤ) : ZMod 5) = ↑(b*g) →
    ∀ u v : ℤ, a*g ≤ u → u + (a+b)*g < v →
    (∃ w : ℤ, 5*w^2 = (a*g)^4 + 4*b*t ∧ 2*w - (a*g)^2 = u^2) →
    ¬ ∃ w : ℤ, 5*w^2 = (b*g)^4 + 4*a*t ∧ 2*w - (b*g)^2 = v^2

lemma shape (x h : ℤ) :
    5*((x+h)^2+x^2)^2 = h^4 + 4*(5*x^4 + 10*x^3*h + 10*x^2*h^2 + 5*x*h^3 + h^4) := by ring

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1.H2 := by
  intro ker sieve h k U V hk lt mod5 ns witnesses eqn
  obtain ⟨x,y,hx,hxy,rfl,rfl⟩ := witnesses
  have gp : 0 < Int.gcd h k := by
    by_contra! bad
    have dv := Int.gcd_dvd_right h k
    rw [show Int.gcd h k = 0 by omega, Nat.cast_zero, zero_dvd_iff] at dv
    omega
  obtain ⟨n,a,b,hn,cop,ha,hb⟩ := Int.exists_gcd_one' gp
  subst h k
  have ng : (0 : ℤ) < n := by exact_mod_cast hn
  have bp : 0 < b := by
    apply (mul_lt_mul_iff_left₀ ng).mp
    simpa using hk
  have ba : b < a := (mul_lt_mul_iff_left₀ ng).mp lt
  have ap : 0 < a := by omega
  have E : a * (5*x^4 + 10*x^3*(a*n) + 10*x^2*(a*n)^2 + 5*x*(a*n)^3 + (a*n)^4) = b * (5*y^4 + 10*y^3*(b*n) + 10*y^2*(b*n)^2 + 5*y*(b*n)^3 + (b*n)^4) := by
    apply mul_left_cancel₀ (show (4:ℤ)*n ≠ 0 by positivity)
    linear_combination eqn
  obtain ⟨t,ta,tb⟩ := ker a b _ _ cop E
  have tp : 0 < t := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    rw [mul_zero, ← ta]
    positivity
  apply sieve a b n t bp ba ng tp cop _ mod5 (2*x+a*n) (2*y+b*n)
  · omega
  · rw [add_mul]; omega
  · exact ⟨(x+a*n)^2+x^2, by rw [shape, ta]; ring, by ring⟩
  · exact ⟨(y+b*n)^2+y^2, by rw [shape, tb]; ring, by ring⟩
  · rintro ⟨r,hr⟩
    exact ns ⟨r*n, by rw [mul_pow,hr]; ring⟩

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H2_R2
