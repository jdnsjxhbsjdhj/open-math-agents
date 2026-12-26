import OMAReductions.R_similar_2x2_implies_sse_R1

-- Credit: @longvvy

/-!
We extend the nonnegative conjugator descent of the R1 reduction by
@circular-reference-101. If a lower shear would produce a negative
diagonal entry, that entry must be -1. The remaining conjugator then
starts with an upper shear. The product of the two shears can be
realized by three elementary strong shift equivalences through size 3.
The construction works for the full bound det ≥ -2 tr.
-/

open OMA.S_similar_2x2_implies_sse
open OMA.R_similar_2x2_implies_sse_R1

namespace DoubleShear

/-- Conjugation by the product of the lower and upper unit shears.
The intervening signed matrix would be [[x+y+z+3,z+1],[y+1,-1]]. -/
private theorem bridge (x y z : ℕ) :
    SSE (m2 (x+y+2) (z+1) (x+2*y+4) z)
        (m2 (x+z+2) (x+2*z+4) (y+1) y) := by
  have left : SSE (m2 (x+y+2) (z+1) (x+2*y+4) z)
      (![![0,2,1], ![y+2,y+2,y+2], ![x,x+2*z,x+z]] : Mat 3 3) := by
    refine sse_of (![![1,1,1], ![0,2,1]] : Mat 2 3)
      (![![0,1], ![y+2,0], ![x,z]] : Mat 3 2) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega
  have middle : SSE (![![0,2,1], ![y+2,y+2,y+2], ![x,x+2*z,x+z]] : Mat 3 3)
      (![![2,2,1], ![2*y+2,y,y+1], ![2*x+2*z,x+2*z,x+z]] : Mat 3 3) := by
    refine sse_of (![![1,0,0], ![1,1,0], ![0,0,1]] : Mat 3 3)
      (![![0,2,1], ![y+2,y,y+1], ![x,x+2*z,x+z]] : Mat 3 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> omega
  have right : SSE (![![2,2,1], ![2*y+2,y,y+1], ![2*x+2*z,x+2*z,x+z]] : Mat 3 3)
      (m2 (x+z+2) (x+2*z+4) (y+1) y) := by
    refine sse_of (![![1,2], ![y+1,y], ![x+z,x+2*z]] : Mat 3 2)
      (![![2,0,1], ![0,1,0]] : Mat 2 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega
  exact sse_trans left (sse_trans middle right)

/-- At the exceptional intermediate matrix, the first row of the
remaining conjugator dominates its second row. -/
private theorem nextRow (p q u v e f g h k : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (ht : k ≤ e+h)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hn : e*h < f*g)
    (hd : p*v - q*u = 1 ∨ p*v - q*u = -1)
    (F : k*p - u = u*e + v*g) (G : k*q - v = u*f + v*h) :
    u ≤ p ∧ v ≤ q := by
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hz
    rw [hz.1, hz.2] at hd
    simp at hd
  have hnot : p ≤ u → q ≤ v → False := by
    intro hpu hqv
    obtain ⟨_, _, hfg⟩ := key u v e f g h (e+h) hu hv huv hf hg
      (by linarith [mul_le_mul ht hpu hp (by linarith : 0 ≤ e+h)])
      (by linarith [mul_le_mul ht hqv hq (by linarith : 0 ≤ e+h)])
    linarith
  constructor
  · by_contra! hpu
    have hvq : v < q := lt_of_not_ge (hnot hpu.le)
    have hp' : 0 < p := by
      by_contra! hp'
      have hz : p = 0 := by omega
      rw [hz] at F
      linarith [mul_nonneg hu he, mul_nonneg hv hg.le]
    have w := mul_le_mul (show p+1 ≤ u by omega) (show v+1 ≤ q by omega)
      (by omega : 0 ≤ v+1) hu
    rcases hd with hd | hd <;> linarith
  · by_contra! hqv
    have hup : u < p := lt_of_not_ge (fun hpu => hnot hpu hqv.le)
    have hq' : 0 < q := by
      by_contra! hq'
      have hz : q = 0 := by omega
      rw [hz] at G
      linarith [mul_nonneg hu hf.le, mul_nonneg hv hh]
    have w := mul_le_mul (show u+1 ≤ p by omega) (show q+1 ≤ v by omega)
      (by omega : 0 ≤ q+1) hp
    rcases hd with hd | hd <;> linarith

private def Smaller (N : ℕ) : Prop :=
  ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a+d) → SSE (m2 a b c d) (m2 e f g h)

/-- Remove two shears together, so that both ends of the step are
nonnegative. The residual rows are (p-u,q-v) and (u,v). -/
private theorem twoSteps (N : ℕ) (ih : Smaller N)
    (x y z e f g h p q u v : ℕ) (hN : p+q+(p+u)+(q+v) = N)
    (hf : 0 < f) (hg : 0 < g)
    (hdet : (p:ℤ)*(q+v) - q*(p+u) = 1 ∨ (p:ℤ)*(q+v) - q*(p+u) = -1)
    (E1 : (x+y+2)*p + (z+1)*(p+u) = p*e + q*g)
    (E2 : (x+y+2)*q + (z+1)*(q+v) = p*f + q*h)
    (E3 : (x+2*y+4)*p + z*(p+u) = (p+u)*e + (q+v)*g)
    (E4 : (x+2*y+4)*q + z*(q+v) = (p+u)*f + (q+v)*h)
    (hreg : (z+1)*(x+2*y+4) ≤ (x+y+2)*z + 2*(x+y+2+z)) :
    SSE (m2 (x+y+2) (z+1) (x+2*y+4) z) (m2 e f g h) := by
  zify at E1 E2 E3 E4 hreg
  obtain ⟨ht, hn⟩ := trdet (x+y+2) (z+1) (x+2*y+4) z e f g h
    p q (p+u) (q+v) hdet E1 E2 E3 E4
  have hd : (p:ℤ)*v - q*u = 1 ∨ (p:ℤ)*v - q*u = -1 := by
    rcases hdet with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  have w : (e:ℤ)*h < f*g := by
    have wx : (0:ℤ) ≤ x := by positivity
    have wy : (0:ℤ) ≤ y := by positivity
    have wz : (0:ℤ) ≤ (y:ℤ)*z := by positivity
    have ws : (0:ℤ) ≤ z := by positivity
    linarith
  obtain ⟨hup, hvq⟩ := nextRow p q u v e f g h (y+1)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hf) (by exact_mod_cast hg) (by positivity) (by omega)
    (by positivity) (by positivity) w hd (by linear_combination E3 - E1)
    (by linear_combination E4 - E2)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ p by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ q by omega)
  push_cast at E1 E2 E3 E4 hd
  have hpos : 0 < u + v := by
    by_contra! hz
    rw [show u = 0 by omega, show v = 0 by omega] at hd
    simp at hd
  refine sse_trans (bridge x y z) (ih (x+z+2) (x+2*z+4) (y+1) y e f g h i j u v
    (by omega) (by omega) (by omega) hf hg ?_ ?_ ?_ ?_ ?_ ?_)
  · rcases hd with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · zify; linear_combination 2*E1 - E3
  · zify; linear_combination 2*E2 - E4
  · zify; linear_combination E3 - E1
  · zify; linear_combination E4 - E2
  · zify; linarith only [hreg]

/-- The determinant bound gives d-b ≥ -1. In the equality case it
also guarantees x ≥ 0 in the parametrization used by the bridge. -/
private theorem alternatives (a b c d : ℕ)
    (hc : a+b < c+d) (hreg : b*c ≤ a*d + 2*(a+d)) :
    b ≤ d ∨ ∃ x y : ℕ, a = x+y+2 ∧ b = d+1 ∧ c = x+2*y+4 := by
  rcases le_or_gt b d with h | h
  · exact Or.inl h
  right
  have he : b = d+1 := by
    by_contra hh
    have h1 := Nat.mul_le_mul (show d+2 ≤ b by omega) (show a+3 ≤ c by omega)
    nlinarith
  subst b
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show a+2 ≤ c by omega)
  rw [hy] at hreg
  have ha : y+2 ≤ a := by nlinarith [Nat.zero_le (d*y)]
  exact ⟨a-(y+2), y, by omega, rfl, by omega⟩

private theorem lower (N : ℕ) (ih : Smaller N)
    (a b c d e f g h p q r s : ℕ) (hN : p+q+r+s = N) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hg : 0 < g) (hdet : (p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h)
    (hreg : b*c ≤ a*d + 2*(a+d)) (hpr : p ≤ r) (hqs : q ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
  have hpq : 0 < p + q := by
    by_contra hh
    have h1 : p = 0 := by omega
    have h2 : q = 0 := by omega
    subst h1; subst h2; simp at hdet
  have huv : (u:ℤ) ≠ 0 ∨ (v:ℤ) ≠ 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨h1, h2⟩ := hh
    push_cast at hdet
    rw [h1, h2] at hdet
    rcases hdet with h | h <;> ring_nf at h <;> omega
  zify at E1 E2 E3 E4 hreg hb hc hf hg
  obtain ⟨htr, hdt⟩ := trdet a b c d e f g h p q (p+u) (q+v) (by exact_mod_cast hdet) E1 E2 E3 E4
  have F3 : ((c:ℤ)+d-a-b)*p + (d-b)*u = u*e + v*g := by linear_combination E3 - E1
  have F4 : ((c:ℤ)+d-a-b)*q + (d-b)*v = u*f + v*h := by linear_combination E4 - E2
  have hp0 : (0:ℤ) ≤ p := by positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hc' : (0:ℤ) < (c:ℤ)+d-a-b := by
    by_contra hh
    push Not at hh
    obtain ⟨k1, k2, k3⟩ := key u v e f g h (d-b) (by positivity) (by positivity) huv hf hg
      (by have w := mul_nonneg (neg_nonneg.2 hh) hp0; linarith) (by have w := mul_nonneg (neg_nonneg.2 hh) hq0; linarith)
    have k4 : ((d:ℤ)-b-e)*(d-b-h) ≤ (d-e)*(d-h) := by
      have w1 := mul_nonneg hb.le (sub_nonneg.2 k1)
      have w2 := mul_nonneg hb.le (show (0:ℤ) ≤ d - h by linarith)
      linarith
    have k5 : (b:ℤ)*c = f*g - (d-e)*(d-h) := by
      have : (a:ℤ) = e + h - d := by linarith
      rw [this] at hdt
      linear_combination -hdt
    have k6 := mul_pos hb hc
    linarith
  rcases alternatives a b c d (by omega) (by exact_mod_cast hreg) with hd | ⟨x,y,ha,hb1,hc1⟩
  · have hd' : (0:ℤ) ≤ (d:ℤ) - b := by omega
    obtain ⟨c', hc1⟩ := Int.eq_ofNat_of_zero_le hc'.le
    obtain ⟨d', hd1⟩ := Int.eq_ofNat_of_zero_le hd'
    rw [hc1] at F3 F4 hc'; rw [hd1] at F3 F4
    have s1 : SSE (m2 a b c d) (m2 (a+b) b c' d') :=
      step_low a b c d (a+b) c' d' (by exact_mod_cast hc) (by exact_mod_cast hc') rfl
        (by zify; linarith) (by zify; linarith)
    refine sse_trans s1 (ih (a+b) b c' d' e f g h p q u v (by omega) (by exact_mod_cast hb)
      (by exact_mod_cast hc') (by exact_mod_cast hf) (by exact_mod_cast hg) ?_ ?_ ?_ ?_ ?_ ?_)
    · push_cast at hdet
      rcases hdet with h | h
      · left; linear_combination h
      · right; linear_combination h
    · zify; linear_combination E1
    · zify; linear_combination E2
    · exact_mod_cast F3
    · exact_mod_cast F4
    · zify
      have e1 : (d:ℤ) = d' + b := by linarith
      have e2 : (c:ℤ) = c' + a + b - d := by linarith
      rw [e2, e1] at hreg
      linarith
  · subst a; subst b; subst c
    push_cast at hdet E1 E2 E3 E4 hreg
    exact twoSteps N ih x y d e f g h p q u v hN (by exact_mod_cast hf) (by exact_mod_cast hg)
      hdet (by exact_mod_cast E1) (by exact_mod_cast E2)
      (by exact_mod_cast E3) (by exact_mod_cast E4) (by exact_mod_cast hreg)

private theorem descend : ∀ N : ℕ, ∀ a b c d e f g h p q r s : ℕ, p+q+r+s = N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a+d) → SSE (m2 a b c d) (m2 e f g h) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg
  have ih' : Smaller N :=
    fun a b c d e f g h p q r s hlt => ih _ hlt a b c d e f g h p q r s rfl
  rcases le_or_gt p r with hpr | hpr <;> rcases le_or_gt q s with hqs | hqs
  · exact lower N ih' a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg hpr hqs
  · rcases hpr.lt_or_eq with hpr' | hpr'
    · -- p < r, s < q : the swap
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpr'
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqs
      have hz : p = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
        push_cast at hdet
        have h1 : (0:ℤ) ≤ p := by positivity
        have h2 : (0:ℤ) ≤ s := by positivity
        have h3 : (0:ℤ) ≤ u := by positivity
        have h4 : (0:ℤ) ≤ v := by positivity
        have : (p:ℤ) + s + u + v ≤ 0 := by
          rcases hdet with h | h <;>
          linarith [mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h3 h4]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      have e1 : a = h := by simpa using E2
      have e2 : b = g := by simpa using E1
      have e3 : c = f := by simpa using E4
      have e4 : d = e := by simpa using E3
      subst e1; subst e2; subst e3; subst e4
      exact sse_swap _ _ _ _
    · refine sse_trans (sse_swap a b c d) (lower N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr'.ge hqs.le)
      · rcases hdet with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith
  · rcases hqs.lt_or_eq with hqs' | hqs'
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpr
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqs'
      have hz : r = 0 ∧ q = 0 ∧ u = 0 ∧ v = 0 := by
        push_cast at hdet
        have h1 : (0:ℤ) ≤ r := by positivity
        have h2 : (0:ℤ) ≤ q := by positivity
        have h3 : (0:ℤ) ≤ u := by positivity
        have h4 : (0:ℤ) ≤ v := by positivity
        have : (r:ℤ) + q + u + v ≤ 0 := by
          rcases hdet with h | h <;>
          linarith [mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h3 h4]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      have e1 : a = e := by simpa using E1
      have e2 : b = f := by simpa using E2
      have e3 : c = g := by simpa using E3
      have e4 : d = h := by simpa using E4
      subst e1; subst e2; subst e3; subst e4
      exact SSE.refl _
    · refine sse_trans (sse_swap a b c d) (lower N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs'.ge)
      · rcases hdet with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith
  · refine sse_trans (sse_swap a b c d) (lower N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs.le)
    · rcases hdet with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith

/-- a nonnegative unimodular `P` with `P A = B P` -/
private theorem positiveCase (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : f*g ≤ e*h + 2*(e+h))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  lift p to ℕ using hp
  lift q to ℕ using hq
  lift r to ℕ using hr
  lift s to ℕ using hs
  exact sse_symm (descend _ e f g h a b c d p q r s rfl hf hg hb hc hdet
    (by exact_mod_cast E1.symm) (by exact_mod_cast E2.symm)
    (by exact_mod_cast E3.symm) (by exact_mod_cast E4.symm) hreg)

/-- a unimodular `P` with `P A = B P` whose adjugate is nonnegative -/
private theorem adjugateCase (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + 2*(a+d))
    (hp : 0 ≤ p) (hq : q ≤ 0) (hr : r ≤ 0) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hq)
  obtain ⟨r', hr'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hr)
  have e1 : q = -(q':ℤ) := by linarith
  have e2 : r = -(r':ℤ) := by linarith
  subst e1; subst e2
  -- entries of `A * adj P = adj P * B`, i.e. of `(det P) * (A Q - Q B) = 0`
  have key1 : ∀ x y : ℤ, ((p:ℤ)*s - -(q':ℤ) * -(r':ℤ)) * x = ((p:ℤ)*s - -(q':ℤ) * -(r':ℤ)) * y → x = y := by
    intro x y hxy
    rcases hdet with h | h <;> rw [h] at hxy <;> linarith
  refine descend _ a b c d e f g h s q' r' p rfl hb hc hf hg ?_ ?_ ?_ ?_ ?_ hreg
  · rcases hdet with h | h
    · left; linear_combination h
    · right; linear_combination h
  · zify; apply key1; linear_combination (s:ℤ)*(s:ℤ)*E1 + (s:ℤ)*(r':ℤ)*E2 + (q':ℤ)*(s:ℤ)*E3 + (q':ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (s:ℤ)*(q':ℤ)*E1 + (s:ℤ)*(p:ℤ)*E2 + (q':ℤ)*(q':ℤ)*E3 + (q':ℤ)*(p:ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(s:ℤ)*E1 + (r':ℤ)*(r':ℤ)*E2 + (p:ℤ)*(s:ℤ)*E3 + (p:ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(q':ℤ)*E1 + (r':ℤ)*(p:ℤ)*E2 + (p:ℤ)*(q':ℤ)*E3 + (p:ℤ)*(p:ℤ)*E4

/-- Sign cases for a conjugator with nonnegative first entry. -/
private theorem signCases (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + 2*(a+d)) (hp : 0 ≤ p) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨t1, t2⟩ := trdet (e:ℤ) f g h a b c d p q r s hdet E1.symm E2.symm E3.symm E4.symm
  have hreg' : f*g ≤ e*h + 2*(e+h) := by zify at hreg ⊢; linarith
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  have hf' : (0:ℤ) < f := by exact_mod_cast hf
  have hg' : (0:ℤ) < g := by exact_mod_cast hg
  have hdetn : (-p)*(-s) - (-q)*(-r) = 1 ∨ (-p)*(-s) - (-q)*(-r) = -1 := by
    simpa only [neg_mul_neg] using hdet
  have N1 : (-p)*a + (-q)*c = e*(-p) + f*(-r) := by linear_combination -E1
  have N2 : (-p)*b + (-q)*d = e*(-q) + f*(-s) := by linear_combination -E2
  have N3 : (-r)*a + (-s)*c = g*(-p) + h*(-r) := by linear_combination -E3
  have N4 : (-r)*b + (-s)*d = g*(-q) + h*(-s) := by linear_combination -E4
  have P1 := positiveCase a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg'
  have P2 := positiveCase a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg'
  have Q1 := adjugateCase a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg
  have Q2 := adjugateCase a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg
  have R1 := no_rows a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E3 E4
  have R2 := no_rows a b c d e f g h (-p) (-q) (-r) (-s) hb' hc' hf' hg' hdetn t1.symm t2.symm N3 N4
  have C1 := no_cols a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E2 E4
  have C2 := no_cols a b c d e f g h (-p) (-q) (-r) (-s) hb' hc' hf' hg' hdetn t1.symm t2.symm N2 N4
  have small : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y = 1 → x = 0 ∨ y = 0 := by
    intro x y _ _ _; omega
  rcases le_total 0 q with hq | hq <;> rcases le_total 0 r with hr | hr <;>
    rcases le_total 0 s with hs | hs
  · exact P1 hp hq hr hs
  · have h1 := mul_nonneg hp (neg_nonneg.2 hs)
    have h2 := mul_nonneg hq hr
    rcases small (p * -s) (q*r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact Q2 (by omega) (by omega) (by omega) (by omega)
    · exact P1 hp hq hr (by omega)
    · exact (C1 hp hr (by omega) hs).elim
    · exact (R1 hp hq (by omega) hs).elim
  · have h1 := mul_nonneg hp hs
    have h2 := mul_nonneg hq (neg_nonneg.2 hr)
    rcases small (p * s) (q * -r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact (C2 (by omega) (by omega) (by omega) (by omega)).elim
    · exact (R1 hp hq hr (by omega)).elim
    · exact Q1 hp (by omega) hr hs
    · exact P1 hp hq (by omega) hs
  · exact (R1 hp hq hr hs).elim
  · have h1 := mul_nonneg hp hs
    have h2 := mul_nonneg (neg_nonneg.2 hq) hr
    rcases small (p * s) (-q * r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact (R2 (by omega) (by omega) (by omega) (by omega)).elim
    · exact (C1 hp hr hq (by omega)).elim
    · exact P1 hp (by omega) hr hs
    · exact Q1 hp hq (by omega) hs
  · exact (C1 hp hr hq hs).elim
  · exact Q1 hp hq hr hs
  · have h1 := mul_nonneg hp (neg_nonneg.2 hs)
    have h2 := mul_nonneg (neg_nonneg.2 hq) (neg_nonneg.2 hr)
    rcases small (p * -s) (-q * -r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact P2 (by omega) (by omega) (by omega) (by omega)
    · exact Q1 hp hq hr (by omega)
    · exact (R1 hp (by omega) hr hs).elim
    · exact (C1 hp (by omega) hq hs).elim

/-- Similarity implies strong shift equivalence when det ≥ -2 tr. -/
private theorem connected (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + 2*(a+d)) :
    SSE (m2 a b c d) (m2 e f g h) := by
  rcases le_total 0 p with hp | hp
  · exact signCases a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg hp
  · exact signCases a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg
      (by simpa only [neg_mul_neg] using hdet)
      (by linear_combination -E1) (by linear_combination -E2)
      (by linear_combination -E3) (by linear_combination -E4) hreg (by omega)

end DoubleShear

theorem OMA.solution : OMA.R_similar_2x2_implies_sse_R1.H1 := by
  intro a b c d e f g h hA hB _ hreg _ hP
  obtain ⟨p,q,r,s,hdet,E1,E2,E3,E4⟩ := hP
  exact DoubleShear.connected a b c d e f g h p q r s hA.1 hA.2.1 hB.1 hB.2.1
    hdet E1 E2 E3 E4 hreg
