import Mathlib

namespace OMA.S_mo_20465

section Pillar1_LocalGlobal

/-- The subring `ℤ_(p) = {q ∈ ℚ | ¬ p ∣ q.den}` of `p`-local rationals inside `ℚ`. -/
def zLoc (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := by
    intro h
    have hdvd : p ∣ a.den * b.den := dvd_trans h (Rat.mul_den_dvd a b)
    rcases (Fact.out : Nat.Prime p).dvd_mul.mp hdvd with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := by
    change ¬ p ∣ (1 : ℚ).den
    rw [Rat.den_ofNat]
    exact (Fact.out : Nat.Prime p).not_dvd_one
  add_mem' {a b} ha hb := by
    intro h
    have hdvd : p ∣ a.den * b.den := dvd_trans h (Rat.add_den_dvd a b)
    rcases (Fact.out : Nat.Prime p).dvd_mul.mp hdvd with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    rw [Rat.den_ofNat]
    exact (Fact.out : Nat.Prime p).not_dvd_one
  neg_mem' {a} ha := by
    change ¬ p ∣ (-a).den
    rw [Rat.neg_den]
    exact ha

end Pillar1_LocalGlobal

section Pillar2_Polarizations

/-- A matrix `H ∈ M_n(ℚ)` is symmetric positive-definite (modeling a polarization form). -/
def IsSymmPosDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  H.transpose = H ∧ ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)

end Pillar2_Polarizations

section Pillar4_DefQuat

/-- The definite rational quaternion algebra `B(a, b) = (-a, -b / ℚ)` with `i² = -a`, `j² = -b`,
`ij = -ji = k`, `k² = -ab`. -/
structure DefQuat (a b : ℚ) where
  re : ℚ
  imI : ℚ
  imJ : ℚ
  imK : ℚ

namespace DefQuat

/-- Embed a rational number into `DefQuat a b`. -/
def ofRat {a b : ℚ} (q : ℚ) : DefQuat a b := ⟨q, 0, 0, 0⟩

/-- Reduced norm `x₀² + a x₁² + b x₂² + a b x₃²` on `DefQuat a b`. -/
def normSq (a b : ℚ) (x : DefQuat a b) : ℚ :=
  x.re ^ 2 + a * x.imI ^ 2 + b * x.imJ ^ 2 + a * b * x.imK ^ 2

/-- Integrality (Lipschitz order `ℤ[i, j, k]`) inside `DefQuat a b`. -/
def IsIntegral {a b : ℚ} (x : DefQuat a b) : Prop :=
  (∃ z : ℤ, x.re = z) ∧ (∃ z : ℤ, x.imI = z) ∧ (∃ z : ℤ, x.imJ = z) ∧ (∃ z : ℤ, x.imK = z)

/-- `p`-local integrality inside `DefQuat a b`. -/
def IsPLocal (p : ℕ) [Fact p.Prime] {a b : ℚ} (x : DefQuat a b) : Prop :=
  x.re ∈ zLoc p ∧ x.imI ∈ zLoc p ∧ x.imJ ∈ zLoc p ∧ x.imK ∈ zLoc p

def zero {a b : ℚ} : DefQuat a b := ⟨0, 0, 0, 0⟩
def one {a b : ℚ} : DefQuat a b := ⟨1, 0, 0, 0⟩
def add {a b : ℚ} (x y : DefQuat a b) : DefQuat a b :=
  ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ, x.imK + y.imK⟩
def neg {a b : ℚ} (x : DefQuat a b) : DefQuat a b :=
  ⟨-x.re, -x.imI, -x.imJ, -x.imK⟩
def sub {a b : ℚ} (x y : DefQuat a b) : DefQuat a b :=
  ⟨x.re - y.re, x.imI - y.imI, x.imJ - y.imJ, x.imK - y.imK⟩
def mul {a b : ℚ} (x y : DefQuat a b) : DefQuat a b :=
  ⟨x.re * y.re - a * x.imI * y.imI - b * x.imJ * y.imJ - a * b * x.imK * y.imK,
   x.re * y.imI + x.imI * y.re + b * x.imJ * y.imK - b * x.imK * y.imJ,
   x.re * y.imJ - a * x.imI * y.imK + x.imJ * y.re + a * x.imK * y.imI,
   x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re⟩
def conj {a b : ℚ} (x : DefQuat a b) : DefQuat a b :=
  ⟨x.re, -x.imI, -x.imJ, -x.imK⟩

instance (a b : ℚ) : Zero (DefQuat a b) := ⟨DefQuat.zero⟩
instance (a b : ℚ) : One (DefQuat a b) := ⟨DefQuat.one⟩
instance (a b : ℚ) : Add (DefQuat a b) := ⟨DefQuat.add⟩
instance (a b : ℚ) : Neg (DefQuat a b) := ⟨DefQuat.neg⟩
instance (a b : ℚ) : Sub (DefQuat a b) := ⟨DefQuat.sub⟩
instance (a b : ℚ) : Mul (DefQuat a b) := ⟨DefQuat.mul⟩
instance (a b : ℚ) : Star (DefQuat a b) := ⟨DefQuat.conj⟩

instance (a b : ℚ) : Ring (DefQuat a b) where
  add_assoc x y z := by
    change DefQuat.add (DefQuat.add x y) z = DefQuat.add x (DefQuat.add y z)
    cases x; cases y; cases z
    simp only [DefQuat.add]
    congr 1 <;> ring
  zero_add x := by
    change DefQuat.add DefQuat.zero x = x
    cases x
    simp only [DefQuat.add, DefQuat.zero]
    congr 1 <;> ring
  add_zero x := by
    change DefQuat.add x DefQuat.zero = x
    cases x
    simp only [DefQuat.add, DefQuat.zero]
    congr 1 <;> ring
  add_comm x y := by
    change DefQuat.add x y = DefQuat.add y x
    cases x; cases y
    simp only [DefQuat.add]
    congr 1 <;> ring
  neg_add_cancel x := by
    change DefQuat.add (DefQuat.neg x) x = DefQuat.zero
    cases x
    simp only [DefQuat.add, DefQuat.neg, DefQuat.zero]
    congr 1 <;> ring
  sub_eq_add_neg x y := by
    change DefQuat.sub x y = DefQuat.add x (DefQuat.neg y)
    cases x; cases y
    simp only [DefQuat.sub, DefQuat.add, DefQuat.neg]
    congr 1 <;> ring
  mul_assoc x y z := by
    change DefQuat.mul (DefQuat.mul x y) z = DefQuat.mul x (DefQuat.mul y z)
    cases x; cases y; cases z
    simp only [DefQuat.mul]
    congr 1 <;> ring
  one_mul x := by
    change DefQuat.mul DefQuat.one x = x
    cases x
    simp only [DefQuat.mul, DefQuat.one]
    congr 1 <;> ring
  mul_one x := by
    change DefQuat.mul x DefQuat.one = x
    cases x
    simp only [DefQuat.mul, DefQuat.one]
    congr 1 <;> ring
  left_distrib x y z := by
    change DefQuat.mul x (DefQuat.add y z) = DefQuat.add (DefQuat.mul x y) (DefQuat.mul x z)
    cases x; cases y; cases z
    simp only [DefQuat.mul, DefQuat.add]
    congr 1 <;> ring
  right_distrib x y z := by
    change DefQuat.mul (DefQuat.add x y) z = DefQuat.add (DefQuat.mul x z) (DefQuat.mul y z)
    cases x; cases y; cases z
    simp only [DefQuat.mul, DefQuat.add]
    congr 1 <;> ring
  zero_mul x := by
    change DefQuat.mul DefQuat.zero x = DefQuat.zero
    cases x
    simp only [DefQuat.mul, DefQuat.zero]
    congr 1 <;> ring
  mul_zero x := by
    change DefQuat.mul x DefQuat.zero = DefQuat.zero
    cases x
    simp only [DefQuat.mul, DefQuat.zero]
    congr 1 <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (a b : ℚ) : StarRing (DefQuat a b) where
  star_involutive x := by
    change DefQuat.conj (DefQuat.conj x) = x
    cases x
    simp only [DefQuat.conj]
    congr 1 <;> ring
  star_mul x y := by
    change DefQuat.conj (DefQuat.mul x y) = DefQuat.mul (DefQuat.conj y) (DefQuat.conj x)
    cases x; cases y
    simp only [DefQuat.conj, DefQuat.mul]
    congr 1 <;> ring
  star_add x y := by
    change DefQuat.conj (DefQuat.add x y) = DefQuat.add (DefQuat.conj x) (DefQuat.conj y)
    cases x; cases y
    simp only [DefQuat.conj, DefQuat.add]
    congr 1 <;> ring

end DefQuat

end Pillar4_DefQuat

theorem main :
    -- Pillar 1: Exact p-local-global pullback (ℤ_(p) = ℚ ∩ ℤ_p, ℤ_(p)ˣ = ℚˣ ∩ ℤ_pˣ,
    -- and GL_n(ℤ_(p)) = GL_n(ℚ) ∩ GL_n(ℤ_p)) — answers Question 1 affirmatively
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ q : ℚ, q ∈ zLoc p ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = (q : ℚ_[p])) ∧
      (∀ q : ℚ,
        (∃ u : (zLoc p)ˣ, ((u : zLoc p) : ℚ) = q) ↔
        (∃ u : ℤ_[p]ˣ, ((u : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]))) ∧
      (∀ (n : ℕ) (M : Matrix.GeneralLinearGroup (Fin n) ℚ),
        (∃ M₀ : Matrix.GeneralLinearGroup (Fin n) (zLoc p),
          M₀.val.map (zLoc p).subtype = M.val) ↔
        (∃ Mp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
          Mp.val.map (algebraMap ℤ_[p] ℚ_[p]) = M.val.map (Rat.castHom ℚ_[p])))) ∧
    -- Pillar 2: Polarized quasi-isogenies f^T H' f = c H with p-adically unimodular H, H', f
    -- automatically lift to prime-to-p isomorphisms with c ∈ ℤ_(p),>0ˣ — answers Question 2
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
      (H H' : Matrix (Fin n) (Fin n) ℚ)
      (f : Matrix.GeneralLinearGroup (Fin n) ℚ) (c : ℚ),
      IsSymmPosDef H →
      IsSymmPosDef H' →
      f.val.transpose * H' * f.val = c • H →
      0 < c ∧
      ((∃ Hp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
          Hp.val.map (algebraMap ℤ_[p] ℚ_[p]) = H.map (Rat.castHom ℚ_[p])) →
       (∃ Hp' : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
          Hp'.val.map (algebraMap ℤ_[p] ℚ_[p]) = H'.map (Rat.castHom ℚ_[p])) →
       (∃ fp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
          fp.val.map (algebraMap ℤ_[p] ℚ_[p]) = f.val.map (Rat.castHom ℚ_[p])) →
       ∃ (f₀ : Matrix.GeneralLinearGroup (Fin n) (zLoc p))
         (H₀ H'₀ : Matrix (Fin n) (Fin n) (zLoc p))
         (c₀ : (zLoc p)ˣ),
         f₀.val.map (zLoc p).subtype = f.val ∧
         H₀.map (zLoc p).subtype = H ∧
         H'₀.map (zLoc p).subtype = H' ∧
         ((c₀ : zLoc p) : ℚ) = c ∧
         f₀.val.transpose * H'₀ * f₀.val = (c₀ : zLoc p) • H₀)) ∧
    -- Pillar 3: Non-rational p-adic unit obstruction via Hensel's lemma for every prime p
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ u : ℤ_[p]ˣ, ∀ q : ℚ, (q : ℚ_[p]) ≠ ((u : ℤ_[p]) : ℚ_[p])) ∧
    -- Pillar 4: Superspecial endomorphism algebra M_g(B(a, b)), Rosati positivity,
    -- non-abelian U_g(B) for g > 1, and prime-to-2 non-strict homogeneous isomorphisms
    ((∀ (a b : ℚ), 0 < a → 0 < b →
      (∀ x : DefQuat a b,
        x * star x = DefQuat.ofRat (DefQuat.normSq a b x) ∧
        0 ≤ DefQuat.normSq a b x ∧
        (DefQuat.normSq a b x = 0 ↔ x = 0)) ∧
      (∀ (g : ℕ) (X : Matrix (Fin g) (Fin g) (DefQuat a b)),
        (∑ i : Fin g, ((X.conjTranspose * X) i i).re) =
          ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X i j) ∧
        0 ≤ (∑ i : Fin g, ((X.conjTranspose * X) i i).re) ∧
        ((∑ i : Fin g, ((X.conjTranspose * X) i i).re) = 0 ↔ X = 0)) ∧
      (∀ (g : ℕ), 1 ≤ g →
        ∀ (X : Matrix (Fin g) (Fin g) (DefQuat a b)) (c : ℚ),
          X ≠ 0 →
          X.conjTranspose * X =
            (DefQuat.ofRat c : DefQuat a b) • (1 : Matrix (Fin g) (Fin g) (DefQuat a b)) →
          0 < c) ∧
      (∀ (g : ℕ), 2 ≤ g →
        ∃ U V : Matrix (Fin g) (Fin g) (DefQuat a b),
          U.conjTranspose * U = 1 ∧ V.conjTranspose * V = 1 ∧ U * V ≠ V * U)) ∧
     (∀ (g : ℕ), 1 ≤ g → ∀ (m : ℕ), Odd m →
      ∃ X : Matrix (Fin g) (Fin g) (DefQuat 1 1),
        (∀ i j, DefQuat.IsIntegral (X i j)) ∧
        X.conjTranspose * X =
          (DefQuat.ofRat (m : ℚ) : DefQuat 1 1) • (1 : Matrix (Fin g) (Fin g) (DefQuat 1 1)) ∧
        (∃ Y : Matrix (Fin g) (Fin g) (DefQuat 1 1),
          (∀ i j, DefQuat.IsPLocal 2 (Y i j)) ∧ X * Y = 1 ∧ Y * X = 1) ∧
        (1 < m →
          X.conjTranspose * X ≠ 1 ∧
          ¬ ∃ Y : Matrix (Fin g) (Fin g) (DefQuat 1 1),
            (∀ i j, DefQuat.IsIntegral (Y i j)) ∧ X * Y = 1))) := by
  sorry

end OMA.S_mo_20465
