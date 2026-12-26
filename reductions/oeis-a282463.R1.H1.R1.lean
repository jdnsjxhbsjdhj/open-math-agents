import OMAReductions.R_oeis_a282463_R1

-- Reduction oeis-a282463.R1.H1.R1 of step oeis-a282463.R1.H1
-- Credit: @MonMothma1ABY

/-!
# A282463, positivity in Sun's Conjecture 4.7(iv)

Source: https://oeis.org/A282463 and https://arxiv.org/abs/1701.05868

Strip factors of 16. The ordinary residues need only three squares, one even.
For the other residues, first remove three explicit families. The remaining
search uses a factor pair of 60 t⁴ and the arithmetic test for two squares.
It avoids searching over z and w or testing the original quadratic form.

For x = t² and A = 31x + y, the auxiliary form Q satisfies A² - Q = 960 t⁴.
When Q = h² and x,y have the same parity, A and h are even. The integers
(A-h)/2 and (A+h)/2 have even sum and even product, hence are both even.
Thus r = (A-h)/4 and s = (A+h)/4 give the factor pair used below.
-/

namespace OMA.R_oeis_a282463_R1_H1_R1

open OMA.S_oeis_a282463

/-- Restricted Gauss–Legendre theorem. The excluded forms 4ᵏ(8b+7) with
k = 0, k = 1 or k ≥ 2 violate the three residue conditions below.
A reusable proof of the general theorem is in the LTS Wiki, declaration 3197601. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n % 4 ≠ 3 → n % 32 ≠ 28 →
    ∃ u v w : ℕ, n = u^2 + v^2 + w^2

/-- The remaining factor-pair problem. The inequality prevents truncated
subtraction. A zero remainder is allowed, with both final coordinates zero. -/
def H2 : Prop :=
  ∀ n : ℕ, (n % 4 = 3 ∨ n % 32 = 28) →
    (∀ b c : ℕ, n ≠ 2 + b^2 + c^2) →
    (∀ b c : ℕ, n ≠ 10 + b^2 + c^2) →
    (∀ b c : ℕ, n ≠ 50 + b^2 + c^2) →
    ∃ t r s y : ℕ, 0 < t ∧ r ≤ s ∧ r * s = 60 * t^4 ∧
      2 * (r + s) = 31 * t^2 + y ∧ t^4 + y^2 ≤ n ∧
      ∀ q ∈ (n - (t^4 + y^2)).primeFactors, q % 4 = 3 →
        Even (padicValNat q (n - (t^4 + y^2)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26deebcc0038f035ba0376359450fa83436b683e/reductions/oeis-a282463.R2.lean#L14-L25 (via LTS Wiki)
lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

lemma of_tuple {n x y z w : ℕ} (h : P n x y z w) : 0 < a n :=
  (Set.ncard_pos (finite_reps n)).2 ⟨(x,y,z,w), h⟩

/-- Sort only the last two coordinates. -/
lemma build {n x y z w : ℕ} (hp : x % 2 = y % 2) (hx : IsSquare x)
    (hq : IsSquare (x^2 + 62*x*y + y^2)) (he : n = x^2 + y^2 + z^2 + w^2) :
    0 < a n := by
  rcases le_total z w with h | h
  · exact of_tuple (x := x) (y := y) (z := z) (w := w) ⟨hp,h,hx,hq,he.symm⟩
  · exact of_tuple (x := x) (y := y) (z := w) (w := z) ⟨hp,h,hx,hq,by omega⟩

-- Adapted scaling argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/26deebcc0038f035ba0376359450fa83436b683e/reductions/oeis-a282463.R2.lean#L57-L74 (via LTS Wiki)
lemma scale {n : ℕ} (h : 0 < a n) : 0 < a (16*n) := by
  obtain ⟨⟨x,y,z,w⟩, hp⟩ := (Set.ncard_pos (finite_reps n)).1 h
  change P n x y z w at hp
  obtain ⟨_,le,⟨b,hb⟩,⟨c,hc⟩,he⟩ := hp
  apply of_tuple (x := 4*x) (y := 4*y) (z := 4*z) (w := 4*w)
  refine ⟨by omega, by omega, ⟨2*b, by rw [hb]; ring⟩, ⟨4*c, ?_⟩, ?_⟩
  · rw [show (4*x)^2+62*(4*x)*(4*y)+(4*y)^2 = 16*(x^2+62*x*y+y^2) by ring, hc]
    ring
  · rw [← he]
    ring

lemma of_three {n u v w : ℕ} (h : n = u^2 + v^2 + w^2) (r : n % 4 ≠ 3) :
    0 < a n := by
  have aux (y z b : ℕ) (hy : y % 2 = 0) (he : n = y^2 + z^2 + b^2) : 0 < a n :=
    build (x := 0) (y := y) (z := z) (w := b) hy.symm
      ⟨0,rfl⟩ ⟨y, by simp [sq]⟩ (by simpa using he)
  by_cases hu : u % 2 = 0
  · exact aux u v w hu h
  by_cases hv : v % 2 = 0
  · exact aux v u w hv (by omega)
  have oddSq (d : ℕ) (hd : d % 2 ≠ 0) : d^2 % 4 = 1 := by
    have e : d = 2*(d/2)+1 := by omega
    have : d^2 = 4*((d/2)^2 + d/2)+1 := by
      conv => lhs; rw [e]
      ring
    omega
  apply aux w u v _ (by omega)
  by_contra hw
  have := oddSq u hu
  have := oddSq v hv
  have := oddSq w hw
  omega

lemma residual {n : ℕ} (h : H2) (hn : n % 4 = 3 ∨ n % 32 = 28) : 0 < a n := by
  by_cases h2 : ∃ b c : ℕ, n = 2 + b^2 + c^2
  · obtain ⟨b,c,e⟩ := h2
    exact build (x := 1) (y := 1) (z := b) (w := c) rfl ⟨1,rfl⟩ ⟨8,rfl⟩ e
  by_cases h10 : ∃ b c : ℕ, n = 10 + b^2 + c^2
  · obtain ⟨b,c,e⟩ := h10
    exact build (x := 1) (y := 3) (z := b) (w := c) rfl ⟨1,rfl⟩ ⟨14,rfl⟩ e
  by_cases h50 : ∃ b c : ℕ, n = 50 + b^2 + c^2
  · obtain ⟨b,c,e⟩ := h50
    exact build (x := 1) (y := 7) (z := b) (w := c) rfl ⟨1,rfl⟩ ⟨22,rfl⟩ e
  push Not at h2 h10 h50
  obtain ⟨t,r,s,y,_,hrs,prod,sum,le,factors⟩ := h n hn h2 h10 h50
  obtain ⟨z,w,zw⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine build (x := t^2) (y := y) (z := z) (w := w) (by omega)
    ⟨t, sq t⟩ ⟨2*d, ?_⟩ ?_
  · have e : (2 * (r + (r + d)))^2 = (31*t^2 + y)^2 := by rw [sum]
    nlinarith only [e, prod]
  · rw [← pow_mul, show 2*2 = 4 by rfl]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a282463_R1.H1 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact of_tuple (x := 0) (y := 0) (z := 0) (w := 0)
        ⟨rfl, le_rfl, ⟨0,rfl⟩, ⟨0,rfl⟩, rfl⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact scale (ih m (by omega))
    by_cases hr : n % 4 = 3 ∨ n % 32 = 28
    · exact residual h2 hr
    obtain ⟨u,v,w,e⟩ := h1 n hd (by omega) (by omega)
    exact of_three e (by omega)

end OMA.R_oeis_a282463_R1_H1_R1
