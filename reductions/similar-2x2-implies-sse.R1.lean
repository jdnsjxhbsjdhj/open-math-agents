import OMAStatements.S_similar_2x2_implies_sse
import Mathlib

/-!
Reduction similar-2x2-implies-sse.R1 of: Similar 2x2 matrices over the integers: always strong shift equivalent?
Credit: @circular-reference-101

Proved here: the whole range `det A ≥ -tr A - 1` (Baker's theorem is `det A ≥ -tr A`).
Left open: H1, the range of the 1997 result ([CS97]), and H2, the range where nothing is known.

Proof of the proved range. If `A P = P B` with `P ≥ 0` unimodular, one row of `P` dominates the other, so
`P = E P'`; the bound on the determinant makes `E⁻¹ A E` nonnegative with positive off-diagonal entries, and
we descend on the entries of `P`. The step from `A` to `E⁻¹ A E` is one move, or the chain `long_step` through
3x3 matrices of rank 2. Any unimodular `P` between such matrices is, up to sign, nonnegative or has a
nonnegative inverse.
-/

namespace OMA.R_similar_2x2_implies_sse_R1
open OMA.S_similar_2x2_implies_sse

/-- The range of [CS97]: `-2 tr A ≤ det A < -tr A - 1` and `|det A|` is not prime
(here `|det A| = b c - a d`). -/
def H1 : Prop := ∀ a b c d a' b' c' d' : Nat, Prim a b c d → Prim a' b' c' d' →
    a*d + a + d + 1 < b*c → b*c ≤ a*d + 2*(a + d) → ¬ Nat.Prime (b*c - a*d) →
    (∃ p q r s : Int, (p*s - q*r = 1 ∨ p*s - q*r = -1) ∧
       p*a + q*c = a'*p + b'*r ∧ p*b + q*d = a'*q + b'*s ∧
       r*a + s*c = c'*p + d'*r ∧ r*b + s*d = c'*q + d'*s) →
    SSE (m2 a b c d) (m2 a' b' c' d')

/-- The remaining, open range: `det A < -tr A - 1`, and `det A < -2 tr A` or `|det A|` is prime. -/
def H2 : Prop := ∀ a b c d a' b' c' d' : Nat, Prim a b c d → Prim a' b' c' d' →
    a*d + a + d + 1 < b*c → (a*d + 2*(a + d) < b*c ∨ Nat.Prime (b*c - a*d)) →
    (∃ p q r s : Int, (p*s - q*r = 1 ∨ p*s - q*r = -1) ∧
       p*a + q*c = a'*p + b'*r ∧ p*b + q*d = a'*q + b'*s ∧
       r*a + s*c = c'*p + d'*r ∧ r*b + s*d = c'*q + d'*s) →
    SSE (m2 a b c d) (m2 a' b' c' d')


theorem sse_trans {m n p : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat p p}
    (h : SSE A B) : SSE B C → SSE A C := by
  intro h2
  induction h with
  | refl A => exact h2
  | step R S C' _ ih => exact SSE.step R S _ (ih h2)

theorem sse_one {m n : ℕ} (R : Mat m n) (S : Mat n m) : SSE (mul R S) (mul S R) :=
  SSE.step R S _ (SSE.refl _)

theorem sse_symm {m n : ℕ} {A : Mat m m} {B : Mat n n} (h : SSE A B) : SSE B A := by
  induction h with
  | refl A => exact SSE.refl A
  | step R S C' _ ih => exact sse_trans ih (sse_one S R)

theorem sse_of {m n : ℕ} (R : Mat m n) (S : Mat n m) {A : Mat m m} {B : Mat n n}
    (hA : A = mul R S) (hB : B = mul S R) : SSE A B := by
  subst hA; subst hB; exact sse_one R S

/-- the 3x3 matrices of the chain -/
theorem chain_step (s b c₀ t₀ y z : ℕ) :
    SSE (![![s+1,0,1], ![s+1+y*t₀, s+t₀+1, t₀+1+(z+1)], ![(s+1)*c₀+y*b, b, c₀+b]] : Mat 3 3)
        (![![s+1,0,1], ![s+1+(y+1)*t₀, s+t₀+1, t₀+1+z], ![(s+1)*c₀+(y+1)*b, b, c₀+b]] : Mat 3 3) := by
  refine sse_of (![![1,0,0],![1,1,0],![0,0,1]] : Mat 3 3)
    (![![s+1,0,1], ![y*t₀, s+t₀+1, t₀+(z+1)], ![(s+1)*c₀+y*b, b, c₀+b]] : Mat 3 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> ring

theorem chain (s b c₀ t₀ : ℕ) : ∀ y : ℕ, y ≤ s →
    SSE (![![s+1,0,1], ![s+1+1*t₀, s+t₀+1, t₀+1+s], ![(s+1)*c₀+1*b, b, c₀+b]] : Mat 3 3)
        (![![s+1,0,1], ![s+1+(y+1)*t₀, s+t₀+1, t₀+1+(s-y)], ![(s+1)*c₀+(y+1)*b, b, c₀+b]] : Mat 3 3) := by
  intro y
  induction y with
  | zero => intro _; exact SSE.refl _
  | succ y ih =>
    intro hy
    have h1 := ih (by omega)
    have h2 := chain_step s b c₀ t₀ (y+1) (s-(y+1))
    have e : s - (y+1) + 1 = s - y := by omega
    rw [e] at h2
    exact sse_trans h1 h2

/-- the conjugation by `[[1,0],[1,1]]` that is not a single move -/
theorem long_step (s b c₀ t₀ : ℕ) :
    SSE (m2 (c₀+1+s) b (c₀+1) (b+s+(t₀+1))) (m2 (b+(c₀+1)+s) b (t₀+1) (s+(t₀+1))) := by
  have h0 : SSE (m2 (c₀+1+s) b (c₀+1) (b+s+(t₀+1)))
      (![![s,0,1],![0,s+t₀+1,s+t₀+1],![s*(c₀+1),b,c₀+1+b]] : Mat 3 3) := by
    refine sse_of (![![s,0,1],![0,1,1]] : Mat 2 3) (![![1,0],![0,s+t₀+1],![c₀+1,b]] : Mat 3 2) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> ring
  have h1 : SSE (![![s,0,1],![0,s+t₀+1,s+t₀+1],![s*(c₀+1),b,c₀+1+b]] : Mat 3 3)
      (![![s+1,0,1], ![s+1+1*t₀, s+t₀+1, t₀+1+s], ![(s+1)*c₀+1*b, b, c₀+b]] : Mat 3 3) := by
    refine sse_of (![![1,0,0],![0,1,0],![1,0,1]] : Mat 3 3)
      (![![s,0,1],![0,s+t₀+1,s+t₀+1],![s*c₀,b,c₀+b]] : Mat 3 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> ring
  have h2 := chain s b c₀ t₀ s le_rfl
  have h3 : SSE (![![s+1,0,1], ![s+1+(s+1)*t₀, s+t₀+1, t₀+1+(s-s)], ![(s+1)*c₀+(s+1)*b, b, c₀+b]] : Mat 3 3)
      (m2 (b+(c₀+1)+s) b (t₀+1) (s+(t₀+1))) := by
    refine sse_of (![![1,0],![t₀+1,s+t₀+1],![c₀+b,b]] : Mat 3 2) (![![s+1,0,1],![0,1,0]] : Mat 2 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> ring
  exact sse_trans h0 (sse_trans h1 (sse_trans h2 h3))

/-- one conjugation by `[[1,0],[1,1]]` between nonnegative matrices -/
theorem step_low (a b c d a' c' d' : ℕ) (hc : 0 < c) (hc' : 0 < c')
    (h1 : a' = a + b) (h2 : c' + (a + b) = c + d) (h3 : d' + b = d) :
    SSE (m2 a b c d) (m2 a' b c' d') := by
  subst h1
  rcases le_total a c with h | h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    refine sse_of (![![1,0],![1,1]] : Mat 2 2) (![![a,b],![u,d']] : Mat 2 2) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨c₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc'.ne'
    have e1 : d = b + s + (t₀+1) := by simp only [Nat.succ_eq_add_one] at h2; omega
    have e2 : d' = s + (t₀+1) := by omega
    subst e2; subst e1
    have := long_step s b c₀ t₀
    have e3 : c₀.succ + s + b = b + (c₀+1) + s := by simp only [Nat.succ_eq_add_one]; omega
    rw [e3]; exact this

theorem sse_swap (a b c d : ℕ) : SSE (m2 a b c d) (m2 d c b a) := by
  refine sse_of (![![0,1],![1,0]] : Mat 2 2) (![![c,d],![a,b]] : Mat 2 2) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ]

theorem key (x y e f g h m : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ 0 ∨ y ≠ 0)
    (hf : 0 < f) (hg : 0 < g) (h1 : x * e + y * g ≤ m * x) (h2 : x * f + y * h ≤ m * y) :
    e ≤ m ∧ h ≤ m ∧ f * g ≤ (m - e) * (m - h) := by
  have hx' : 0 < x := by
    rcases hx.lt_or_eq with h | h
    · exact h
    · subst h
      have : 0 < y := lt_of_le_of_ne hy (by rcases hxy with h | h; exact absurd rfl h; exact h.symm)
      nlinarith [mul_pos this hg]
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with h | h
    · exact h
    · subst h
      nlinarith [mul_pos hx' hf]
  have a1 : y * g ≤ (m - e) * x := by linarith
  have a2 : x * f ≤ (m - h) * y := by linarith
  have b1 : 0 < m - e := by
    by_contra hc
    nlinarith [mul_pos hy' hg]
  have b2 : 0 < m - h := by
    by_contra hc
    nlinarith [mul_pos hx' hf]
  refine ⟨by linarith, by linarith, ?_⟩
  have : (y * g) * (x * f) ≤ ((m - e) * x) * ((m - h) * y) :=
    mul_le_mul a1 a2 (by positivity) (by positivity)
  have hp : 0 < x * y := mul_pos hx' hy'
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc hp]

/-- trace and determinant are preserved: `A P = P B` -/
theorem trdet (a b c d e f g h p q r s : ℤ) (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h) :
    a + d = e + h ∧ a*d - b*c = e*h - f*g := by
  have t : (p*s - q*r) * (a + d) = (p*s - q*r) * (e + h) := by
    linear_combination s*E1 - q*E3 - r*E2 + p*E4
  have u : (p*s - q*r) * (a*d - b*c) = (p*s - q*r) * (e*h - f*g) := by
    linear_combination (c*q+d*s)*E1 + (p*e+q*g)*E4 - (c*p+d*r)*E2 - (p*f+q*h)*E3
  rcases hdet with h | h <;> rw [h] at t u <;> constructor <;> linarith


theorem core (N : ℕ)
    (ih : ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + a + d + 1 → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h p q r s : ℕ) (hN : p+q+r+s = N) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hg : 0 < g) (hdet : (p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h)
    (hreg : b*c ≤ a*d + a + d + 1) (hpr : p ≤ r) (hqs : q ≤ s) :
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
  have hd' : (0:ℤ) ≤ (d:ℤ) - b := by
    by_contra hh
    push Not at hh
    have h1 : (b:ℤ)*(c+d-a-b) ≤ (a+b+1)*(d-b+1) := by linarith
    have h2 := mul_pos hb hc'
    have h3 : (0:ℤ) ≤ a := by positivity
    have h4 := mul_nonneg (show (0:ℤ) ≤ a+b+1 by linarith) (show (0:ℤ) ≤ -((d:ℤ)-b+1) by linarith)
    linarith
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

theorem descent : ∀ N : ℕ, ∀ a b c d e f g h p q r s : ℕ, p+q+r+s = N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + a + d + 1 → SSE (m2 a b c d) (m2 e f g h) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg
  have ih' : ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + a + d + 1 → SSE (m2 a b c d) (m2 e f g h) :=
    fun a b c d e f g h p q r s hlt => ih _ hlt a b c d e f g h p q r s rfl
  rcases le_or_gt p r with hpr | hpr <;> rcases le_or_gt q s with hqs | hqs
  · exact core N ih' a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg hpr hqs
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
    · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr'.ge hqs.le)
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
    · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs'.ge)
      · rcases hdet with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith
  · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs.le)
    · rcases hdet with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith

/-- `P A = B P` with `P` unimodular: the rows of `P` cannot have opposite signs -/
theorem no_rows (a b c d e f g h p q r s : ℤ) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (htr : a + d = e + h) (hdt : a*d - b*c = e*h - f*g)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ≤ 0) (hs : s ≤ 0) : False := by
  have hrs : -r ≠ 0 ∨ -s ≠ 0 := by
    by_contra hh
    push Not at hh
    have h1 : r = 0 := by linarith [hh.1]
    have h2 : s = 0 := by linarith [hh.2]
    subst h1; subst h2; simp at hdet
  have w1 := mul_nonneg hg.le hp
  have w2 := mul_nonneg hg.le hq
  obtain ⟨_, _, k3⟩ := key (-r) (-s) a b c d h (by linarith) (by linarith) hrs hb hc
    (by linarith) (by linarith)
  have he : e = a + d - h := by linarith
  subst he
  have w3 := mul_pos hf hg
  linarith

theorem no_cols (a b c d e f g h p q r s : ℤ) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (htr : a + d = e + h) (hdt : a*d - b*c = e*h - f*g)
    (E2 : p*b + q*d = e*q + f*s) (E4 : r*b + s*d = g*q + h*s)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : q ≤ 0) (hs : s ≤ 0) : False := by
  have hqs : -q ≠ 0 ∨ -s ≠ 0 := by
    by_contra hh
    push Not at hh
    have h1 : q = 0 := by linarith [hh.1]
    have h2 : s = 0 := by linarith [hh.2]
    subst h1; subst h2; simp at hdet
  have w1 := mul_nonneg hb.le hp
  have w2 := mul_nonneg hb.le hr
  obtain ⟨_, _, k3⟩ := key (-q) (-s) e g f h d (by linarith) (by linarith) hqs hg hf
    (by linarith) (by linarith)
  have ha : a = e + h - d := by linarith
  subst ha
  have w3 := mul_pos hb hc
  linarith

/-- a nonnegative unimodular `P` with `P A = B P` -/
theorem nonneg_case (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : f*g ≤ e*h + e + h + 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  lift p to ℕ using hp
  lift q to ℕ using hq
  lift r to ℕ using hr
  lift s to ℕ using hs
  exact sse_symm (descent _ e f g h a b c d p q r s rfl hf hg hb hc hdet
    (by exact_mod_cast E1.symm) (by exact_mod_cast E2.symm)
    (by exact_mod_cast E3.symm) (by exact_mod_cast E4.symm) hreg)

/-- a unimodular `P` with `P A = B P` whose adjugate is nonnegative -/
theorem adj_case (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + a + d + 1)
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
  refine descent _ a b c d e f g h s q' r' p rfl hb hc hf hg ?_ ?_ ?_ ?_ ?_ hreg
  · rcases hdet with h | h
    · left; linear_combination h
    · right; linear_combination h
  · zify; apply key1; linear_combination (s:ℤ)*(s:ℤ)*E1 + (s:ℤ)*(r':ℤ)*E2 + (q':ℤ)*(s:ℤ)*E3 + (q':ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (s:ℤ)*(q':ℤ)*E1 + (s:ℤ)*(p:ℤ)*E2 + (q':ℤ)*(q':ℤ)*E3 + (q':ℤ)*(p:ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(s:ℤ)*E1 + (r':ℤ)*(r':ℤ)*E2 + (p:ℤ)*(s:ℤ)*E3 + (p:ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(q':ℤ)*E1 + (r':ℤ)*(p:ℤ)*E2 + (p:ℤ)*(q':ℤ)*E3 + (p:ℤ)*(p:ℤ)*E4

/-- Similar nonnegative matrices with positive off-diagonal entries and `det ≥ -tr - 1` are joined;
here the first entry of the conjugator is nonnegative. -/
theorem region_aux (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + a + d + 1) (hp : 0 ≤ p) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨t1, t2⟩ := trdet (e:ℤ) f g h a b c d p q r s hdet E1.symm E2.symm E3.symm E4.symm
  have hreg' : f*g ≤ e*h + e + h + 1 := by zify at hreg ⊢; linarith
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
  have P1 := nonneg_case a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg'
  have P2 := nonneg_case a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg'
  have Q1 := adj_case a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg
  have Q2 := adj_case a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg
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

/-- Baker's theorem, in the slightly larger range `det ≥ -tr - 1`. -/
theorem region (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + a + d + 1) :
    SSE (m2 a b c d) (m2 e f g h) := by
  rcases le_total 0 p with hp | hp
  · exact region_aux a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg hp
  · exact region_aux a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg
      (by simpa only [neg_mul_neg] using hdet)
      (by linear_combination -E1) (by linear_combination -E2)
      (by linear_combination -E3) (by linear_combination -E4) hreg (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_similar_2x2_implies_sse.main := by
  intro h1 h2 a b c d a' b' c' d' hA hB hP
  rcases le_or_gt (b*c) (a*d + a + d + 1) with hreg | hreg
  · obtain ⟨p, q, r, s, hdet, E1, E2, E3, E4⟩ := hP
    exact region a b c d a' b' c' d' p q r s hA.1 hA.2.1 hB.1 hB.2.1 hdet E1 E2 E3 E4 hreg
  · by_cases hx : b*c ≤ a*d + 2*(a + d) ∧ ¬ Nat.Prime (b*c - a*d)
    · exact h1 a b c d a' b' c' d' hA hB hreg hx.1 hx.2 hP
    · refine h2 a b c d a' b' c' d' hA hB hreg ?_ hP
      by_cases hy : Nat.Prime (b*c - a*d)
      · exact Or.inr hy
      · left
        by_contra hz
        exact hx ⟨Nat.le_of_not_lt hz, hy⟩

end OMA.R_similar_2x2_implies_sse_R1
