import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3

namespace OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R2

/-- Removing the common root factor costs at most the square root of the error. -/
def H1 : Prop :=
  ∀ X Y s D : ℕ, 0 < X → X^2 ≠ Y^2*s → X^2 ≤ Y^2*s + D →
    Y^2*s ≤ X^2 + D → ∃ g x y : ℕ, 0 < g ∧ g^2 ≤ D ∧ X = g*x ∧ Y = g*y ∧
      Nat.Coprime x y ∧ x^2 ≠ y^2*s ∧ x^2 ≤ y^2*s + D ∧ y^2*s ≤ x^2 + D

/-- A primitive two-term abc-type estimate. The factor g allows primes lost
from the second root during normalization. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L : ℕ, ∀ x y s g D : ℕ, 2 ≤ D → 0 < g → g^2 ≤ D →
    0 < x → 0 < y → Nat.Coprime x y → Squarefree s → s ∣ g*y →
    x^2 ≠ y^2*s → x^2 ≤ y^2*s + D → y^2*s ≤ x^2 + D →
    s^k ≤ x^2 * D^L

/-- Polynomial height for simultaneous Pell inequalities, without any
powerfulness or divisibility assumptions on the roots. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ x y z s t D : ℕ, 2 ≤ D → Squarefree s → Squarefree t →
    s ≠ 1 → t ≠ 1 → s ≠ t →
    x^2 ≤ y^2*s + D → y^2*s ≤ x^2 + D →
    x^2 ≤ z^2*t + D → z^2*t ≤ x^2 + D →
    x^2 ≤ (max s t)^k * D^k

theorem normalization : H1 := by
  intro X Y s D hX hn ha hb
  let g := Nat.gcd X Y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Y hX
  obtain ⟨x,hx⟩ := Nat.gcd_dvd_left X Y
  obtain ⟨y,hy⟩ := Nat.gcd_dvd_right X Y
  change X = g*x at hx
  change Y = g*y at hy
  have hp : Nat.Coprime x y := by
    change Nat.gcd x y = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left, ← hx, ← hy, mul_one]
  rw [hx, hy, mul_pow, mul_pow, mul_assoc] at hn ha hb
  have hne : x^2 ≠ y^2*s := fun h => hn (congrArg (g^2 * ·) h)
  have hd : g^2 ≤ D := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_left (g^2) (show x^2 + 1 ≤ y^2*s from h)
      rw [mul_add, mul_one] at this
      omega
    · have := Nat.mul_le_mul_left (g^2) (show y^2*s + 1 ≤ x^2 from h)
      rw [mul_add, mul_one] at this
      omega
  have hD : D ≤ g^2 * D := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨g,x,y,hg,hd,hx,hy,hp,hne,?_,?_⟩
  all_goals
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g^2 by positivity)
    rw [mul_add]
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos364_erdos_364_variants_strong_R3.H1 := by
  rintro h1 h2 ⟨k,h3⟩
  obtain ⟨L,hL⟩ := h2 (k*2)
  let M := L + k*2 + 1
  have hM : (0 : ℝ) < M := by unfold M; positivity
  refine ⟨1 / (M : ℝ), by positivity, 1, ?_⟩
  intro a b c s t u x y z ha hab hbc _ _ _ _ hs ht hu hst hsu htu hx hy hz ds dt du hsq
  let D := c - a
  have hd : 2 ≤ D := by unfold D; omega
  have core : ∀ X Y Z p q : ℕ, a ≤ X^2 → 0 < Y^2*p → 0 < Z^2*q →
      Squarefree p → Squarefree q → p ≠ 1 → q ≠ 1 → p ≠ q → p ∣ Y → q ∣ Z →
      X^2 ≠ Y^2*p → X^2 ≠ Z^2*q →
      X^2 ≤ Y^2*p + D → Y^2*p ≤ X^2 + D →
      X^2 ≤ Z^2*q + D → Z^2*q ≤ X^2 + D → a < D^M := by
    intro X Y Z p q hX hY hZ hp hq hp1 hq1 hpq dp dq np nq ap bp aq bq
    have pos : 0 < X := Nat.pos_of_ne_zero (by intro h; simp [h] at hX; omega)
    have pair : ∀ W r : ℕ, 0 < W^2*r → Squarefree r → r ∣ W →
        X^2 ≠ W^2*r → X^2 ≤ W^2*r + D → W^2*r ≤ X^2 + D →
        r^(k*2) ≤ X^2 * D^L := by
      intro W r hw hr dr ne lo hi
      obtain ⟨g,i,j,hg,gd,ei,ej,co,n,l,h⟩ := h1 X W r D pos ne lo hi
      have ip : 0 < i := Nat.pos_of_ne_zero (by intro e; simp [e] at ei; omega)
      have jp : 0 < j := Nat.pos_of_ne_zero (by intro e; simp [ej,e] at hw)
      have ix : i ≤ X := ei ▸ Nat.le_mul_of_pos_left i hg
      rw [ej] at dr
      exact (hL i j r g D hd hg gd ip jp co hr dr n l h).trans (by gcongr)
    have hm : (max p q)^(k*2) ≤ X^2 * D^L := by
      rcases le_total p q with h | h
      · rw [max_eq_right h]; exact pair Z q hZ hq dq nq aq bq
      · rw [max_eq_left h]; exact pair Y p hY hp dp np ap bp
    have bound := h3 X Y Z p q D hd hp hq hp1 hq1 hpq ap bp aq bq
    have cancel : X^2 ≤ D^(L+k*2) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < X^2 by positivity)
      calc
        X^2 * X^2 = (X^2)^2 := (pow_two _).symm
        _ ≤ ((max p q)^k * D^k)^2 := by gcongr
        _ = (max p q)^(k*2) * D^(k*2) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ X^2 * D^L * D^(k*2) := Nat.mul_le_mul_right _ hm
        _ = X^2 * D^(L+k*2) := by rw [pow_add, mul_assoc]
    exact lt_of_le_of_lt (hX.trans cancel) (pow_lt_pow_right₀ (by omega : 1 < D) (Nat.lt_succ_self _))
  have gap : a < D^M := by
    unfold D at *
    rcases hsq with rfl | rfl | rfl
    · rw [mul_one] at hx
      apply core x y z t u <;> first | assumption | omega
    · rw [mul_one] at hy
      apply core y x z s u <;> first | assumption | omega
    · rw [mul_one] at hz
      apply core z x y s t <;> first | assumption | omega
  have gr : (a : ℝ) < (D : ℝ)^M := by exact_mod_cast gap
  have h := Real.rpow_lt_rpow (Nat.cast_nonneg a) gr (by positivity : (0 : ℝ) < 1 / M)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D), mul_one_div,
    div_self hM.ne', Real.rpow_one] at h
  simpa only [D, Nat.cast_sub (by omega : a ≤ c)] using h

end OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R2
